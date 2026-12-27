import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s26145 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244397) (lf 90117) (lf 90117)) (node (lf 417827) (lf 783712103512260636) (lf 417827) (lf 417827)) (node (lf 1062970471896088716) (lf 14496292912) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 111225898279995991730552880) (lf 14093533264) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10403029131) (lf 954848888547205148) (lf 10403029131) (lf 10403029131)) (node (lf 855780147877691534) (lf 9150404811357684154414) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330785989) (lf 76974940848136) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775325369) (lf 972886383511781432) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 87970662154376) (lf 138551552344160) (lf 87970662154376) (lf 87970662154376)) (node (lf 3825655833) (lf 963886874932985940) (lf 3825655833) (lf 3825655833)) (node (lf 12839492374438441861204) (lf 134149814779916) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105591) (lf 1098993765584797778) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569883) (lf 1134986279256850448) (lf 51131384569883) (lf 51131384569883)) (node (lf 1441184869865881632) (lf 1004410478975811604) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1108016365720617126) (lf 1098959680724336660) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359031))) (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 8486322021408760414342) (lf 954848889352650780) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436465169) (lf 118760075100216) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 134155183489116) (lf 16577880275) (lf 16577880275))) (node (node (lf 1206980094371930116) (lf 927837191689322542) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1466419) (lf 9298122879135705120814) (lf 1466419) (lf 1466419)) (node (lf 8117540287063797563540) (lf 14496628744) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980599027) (lf 8117459208518689669180) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946361877) (lf 6198808649475800924176) (lf 1946361877) (lf 1946361877)) (node (lf 136901614297257) (lf 1117012562409160794) (lf 136901614297257) (lf 136901614297257)) (node (lf 778331) (lf 115458653700116) (lf 778331) (lf 778331)) (lf 8658067553)) (node (node (lf 121508719763613) (lf 92365419511832) (lf 121508719763613) (lf 121508719763613)) (node (lf 1630279) (lf 12819251250) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 13288128560) (lf 16846250155) (lf 16846250155)) (lf 3227973))) (node (node (node (lf 4765048839) (lf 927831143100301328) (lf 4765048839) (lf 4765048839)) (node (lf 12349415590) (lf 9150368779262130241576) (lf 12349415590) (lf 12349415590)) (node (lf 102158438020456222074355730) (lf 1062957271447494724) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028053) (lf 990895278289027120) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1140973579) (lf 1135014320695902262) (lf 1140973579) (lf 1140973579)) (node (lf 4094058517) (lf 963870382258569270) (lf 4094058517) (lf 4094058517)) (node (lf 9076798002144061571222) (lf 7305757404690416893960) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658288700) (lf 107759119499332) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838675991) (lf 6715398548333900709904) (lf 5838675991) (lf 5838675991)) (node (lf 103916399583387) (lf 1004403881100640264) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990885) (lf 1098959680723877908) (lf 1990885) (lf 1990885)) (lf 3293443)) (node (node (lf 778263) (lf 954865381221548056) (lf 778263) (lf 778263)) (node (lf 7047094341) (lf 778320) (lf 7047094341) (lf 7047094341)) (node (lf 139104396091621) (lf 11946229810) (lf 139104396091621) (lf 139104396091621)) (lf 3162451))) (node (node (node (lf 2751602697) (lf 113262784528408) (lf 2751602697) (lf 2751602697)) (node (lf 15906349227) (lf 9298113868637915480104) (lf 15906349227) (lf 15906349227)) (node (lf 1744981) (lf 122609640030288) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 120952453726256) (lf 16712130775) (lf 16712130775))) (node (node (lf 26939175837705) (lf 116559172075604) (lf 26939175837705) (lf 26939175837705)) (node (lf 11437233557518980268054) (lf 9298239979323086733370) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 9224371956933029675210) (lf 74773770665992) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345131228) (lf 990900776652734534) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269787) (lf 8043708236831480463376) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 12818939916) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 945837291111841812) (lf 7047258181) (lf 7047258181)) (lf 3391773)) (node (node (lf 8191210140627507527822) (lf 136347495694360) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14698504331) (lf 15839518828) (lf 14698504331) (lf 14698504331)) (node (lf 16175194287) (lf 120958896275516) (lf 16175194287) (lf 16175194287)) (lf 3375457)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 6863008536317934354460) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465358) (lf 129749620613168) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175186156) (lf 15838576720) (lf 16175186156) (lf 16175186156))) (node (node (lf 13624270987) (lf 1116999920441557020) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 9297996778346138517550) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 666607514862911496) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956054201) (lf 101162049732664) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10134659219) (lf 1135039060579942512) (lf 10134659219) (lf 10134659219)) (node (lf 8120639543) (lf 8855419056655101018196) (lf 8120639543) (lf 8120639543)) (node (lf 139103053766869) (lf 846753701128798220) (lf 139103053766869) (lf 139103053766869)) (lf 2056439)) (node (node (lf 51131384569869) (lf 783712100156669976) (lf 51131384569869) (lf 51131384569869)) (node (lf 565315) (lf 122605479264276) (lf 565315) (lf 565315)) (node (lf 8121032745) (lf 107763280150566) (lf 8121032745) (lf 8121032745)) (lf 3391803))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 981870487116922908) (lf 26940786663433) (lf 26940786663433)) (node (lf 7584096337) (lf 1062952873400983612) (lf 7584096337) (lf 7584096337)) (node (lf 16309182643) (lf 91264834207782) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537246859) (lf 95668451147822) (lf 10537246859) (lf 10537246859)) (node (lf 102816619585683) (lf 1080959575597514798) (lf 102816619585683) (lf 102816619585683)) (node (lf 9003002018649834291348) (lf 882780298319101960) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16846315739) (lf 118759872921660) (lf 16846315739) (lf 16846315739))) (node (node (lf 5704458261) (lf 8043483056850111528976) (lf 5704458261) (lf 5704458261)) (node (lf 16644513960) (lf 1135039055815114848) (lf 16644513960) (lf 16644513960)) (node (lf 1827031) (lf 129752305074196) (lf 1827031) (lf 1827031)) (lf 1056889)) (node (node (lf 6936696433977169445004) (lf 819750793317302296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127007486173319) (lf 12819333180) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727060930661) (lf 1769520) (lf 68727060930661) (lf 68727060930661)) (lf 3457353))) (node (node (node (lf 13355786375) (lf 107212048171024) (lf 13355786375) (lf 13355786375)) (node (lf 12349415560) (lf 8855256902879259574312) (lf 12349415560) (lf 12349415560)) (node (lf 133605361361107) (lf 945864779774967878) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982863588) (lf 107757508788272) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301985295) (lf 102265520914490) (lf 5301985295) (lf 5301985295)) (node (lf 7852236857) (lf 1116992771199860790) (lf 7852236857) (lf 7852236857)) (node (lf 14564376788) (lf 7305793433487435923464) (lf 14564376788) (lf 14564376788)) (node (lf 139105067245805) (lf 118760409989188) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429642899) (lf 7895990169053459496976) (lf 14429642899) (lf 14429642899)) (node (lf 138001260044443) (lf 909801897895477256) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 7748461254658811691028) (lf 1990887) (lf 1990887)) (lf 3244301)) (node (node (lf 1319055) (lf 1080977167783411736) (lf 1319055) (lf 1319055)) (node (lf 1477237857080344584) (lf 14966997074) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 1974509) (lf 107764488110136) (lf 1974509) (lf 1974509)) (lf 3539285))) (node (node (node (lf 756683911430455428) (lf 10939531288) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15839232170) (lf 981877084186689576) (lf 15839232170) (lf 15839232170)) (node (lf 64327135158341) (lf 118761349439570) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781975) (lf 1098993765584617520) (lf 16577781975) (lf 16577781975))) (node (node (lf 82209907356971112272592904) (lf 117658683703382) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135802102669491) (lf 9298113889528636407886) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 118756383457288) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872510601273245884) (lf 990907372917112912) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3959644179) (lf 9298086833846011674640) (lf 3959644179) (lf 3959644179)) (node (lf 8389107741) (lf 846753702135431180) (lf 8389107741) (lf 8389107741)) (node (lf 16443613413) (lf 1062930883168305172) (lf 16443613413) (lf 16443613413)) (lf 3440927)) (node (node (lf 270365) (lf 6420223628153316507676) (lf 270365) (lf 270365)) (node (lf 15906463941) (lf 1004410480183771174) (lf 15906463941) (lf 15906463941)) (node (lf 16040911023) (lf 13153992772) (lf 16040911023) (lf 16040911023)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (node (lf 96218610196615) (lf 837755299040804892) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405532684431) (lf 1004410480989077554) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 129756465823826) (lf 1990771) (lf 1990771))) (node (node (lf 7453250302387237781643) (lf 92369916264488) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719377) (lf 9298086850338686091310) (lf 3288719377) (lf 3288719377)) (node (lf 121510599237781) (lf 9127198728) (lf 121510599237781) (lf 121510599237781)) (node (lf 1153058410315055288) (lf 1062950674377801784) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12013723795) (lf 783705503086870544) (lf 12013723795) (lf 12013723795)) (node (lf 466969) (lf 1135023662652194900) (lf 466969) (lf 466969)) (node (lf 139103053766813) (lf 9932505108) (lf 139103053766813) (lf 139103053766813)) (lf 2023663)) (node (node (lf 85837127663781805736230924) (lf 85768349646872) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 122610043224084) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 103365502009386) (lf 7181262891) (lf 7181262891)) (lf 3375425))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 1134992876326617116) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396716473473078771728) (lf 1004413780731969604) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8389599349) (lf 945849385739747370) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731940485) (lf 1135002774548742190) (lf 9731940485) (lf 9731940485)) (node (lf 837769598262853778) (lf 9298239972726016966702) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311441748167) (lf 118756382998536) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 118759873118268) (lf 16846119099) (lf 16846119099))) (node (node (lf 85771907383428) (lf 9297861653864642740240) (lf 85771907383428) (lf 85771907383428)) (node (lf 67623924949035) (lf 630578720997998600) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471084095471648) (lf 846758097833033748) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 17249050873)) (node (node (lf 8117414157133615890572) (lf 95663954444312) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1035945575395639430) (lf 14966882372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1639378441399517284) (lf 16375513136) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293515))) (node (node (node (lf 13355901063) (lf 1134996725959720976) (lf 13355901063) (lf 13355901063)) (node (lf 12550791339) (lf 8043708250025619996712) (lf 12550791339) (lf 12550791339)) (node (lf 120410953375891) (lf 990900776048754758) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982748884) (lf 107759119401008) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 13892722831) (lf 113260637192270) (lf 13892722831) (lf 13892722831)) (node (lf 1387172460931514418) (lf 927843784262795322) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 1794139) (lf 891787498379329544) (lf 1794139) (lf 1794139)) (node (lf 139105067049149) (lf 1098986069003403332) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 963870385950048390) (lf 9150368766067990708240) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150619963546) (lf 1004418174752014344) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 846758099175309332) (lf 1925315) (lf 1925315)) (lf 3490065)) (node (node (lf 1269903) (lf 1117009263874179096) (lf 1269903) (lf 1269903)) (node (lf 12175256455500754599946) (lf 14765514844) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2072813) (lf 14497022008) (lf 2072813) (lf 2072813)) (lf 3490135))) (node (node (node (lf 92368641532038) (lf 136352529055768) (lf 92368641532038) (lf 92368641532038)) (node (lf 1433647) (lf 1116985074618466344) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 1062964968028889170) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077753) (lf 1062970465587003440) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 82209907429036952849055752) (lf 119859854442586) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135801968418983) (lf 9150566958536455831630) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 81373255860236) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 134154915053648) (lf 1056863) (lf 1056863))) (node (node (lf 12550643867) (lf 8855391997673941401616) (lf 12550643867) (lf 12550643867)) (node (lf 16980091037) (lf 945832893937762316) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 945837292588253204) (lf 7047274567) (lf 7047274567)) (lf 3424553)) (node (node (lf 6509830169) (lf 8043537106642709839900) (lf 6509830169) (lf 6509830169)) (node (lf 15906463885) (lf 93465468461098) (lf 15906463885) (lf 15906463885)) (node (lf 62129722695761) (lf 13154189380) (lf 62129722695761) (lf 62129722695761)) (lf 3228003)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 8043708243428550230044) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998018190) (lf 882806688410271800) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577896691) (lf 15839461484) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887580933094851559428) (lf 1116985077504344104) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583703081) (lf 8855392014166615818286) (lf 7583703081) (lf 7583703081)) (node (lf 134705007206597) (lf 107761266884616) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615723) (lf 8117450201319434911804) (lf 8389615723) (lf 8389615723))) (node (node (lf 1220629) (lf 79171279847440) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 1080981565830070358) (lf 3825541145) (lf 3825541145)) (node (lf 16980353181) (lf 107762072190996) (lf 16980353181) (lf 16980353181)) (lf 1958079)) (node (node (lf 121508719730843) (lf 819747494782369816) (lf 121508719730843) (lf 121508719730843)) (node (lf 11953940565910645915652) (lf 12819152934) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 11945787440) (lf 15906726059) (lf 15906726059)) (lf 3506497))) (node (node (node (lf 10000375941) (lf 756694357259911184) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999369) (lf 7822203205952626606120) (lf 57728185999369) (lf 57728185999369)) (node (lf 63228026216531) (lf 118760409915460) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028083) (lf 101160438923312) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537246853) (lf 100066497658934) (lf 10537246853) (lf 10537246853)) (node (lf 8929061901273685835922) (lf 927841585239539766) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 7305739390291907379208) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084797) (lf 891820483728162884) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 954848892909928580) (lf 756683908678221840) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104750433446215706) (lf 14966390792) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 942187) (lf 118757188304916) (lf 942187) (lf 942187)) (lf 3162371)) (node (node (lf 221207) (lf 954863182198259736) (lf 221207) (lf 221207)) (node (lf 4765294601) (lf 13557555274) (lf 4765294601) (lf 4765294601)) (node (lf 16175177963) (lf 108863597101106) (lf 16175177963) (lf 16175177963)) (lf 3457359))) (node (node (node (lf 1140924423) (lf 95668450738200) (lf 1140924423) (lf 1140924423)) (node (lf 15772115115) (lf 8043735271623384268840) (lf 15772115115) (lf 15772115115)) (node (lf 8043744303020015894674) (lf 118760812568650) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986896951) (lf 990900775847247920) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706439) (lf 1135020366734786638) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 963872581281824826) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 8707754990291166740488) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224653533) (lf 1062958370958999622) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10330428900450345598996) (lf 8855256889685120040976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4094124061) (lf 74773770788872) (lf 4094124061) (lf 4094124061)) (node (lf 8929278100447367282850) (lf 972885281584218132) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424537)) (node (node (lf 1564823) (lf 119853210615832) (lf 1564823) (lf 1564823)) (node (lf 14698537163) (lf 852063) (lf 14698537163) (lf 14698537163)) (node (lf 7449731119) (lf 134152767569976) (lf 7449731119) (lf 7449731119)) (lf 3195229))) (node (node (node (lf 2885787659) (lf 878301993364799516) (lf 2885787659) (lf 2885787659)) (node (lf 11142328842871013425166) (lf 9298275998224501112872) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 121510599237843) (lf 14967046248) (lf 121510599237843) (lf 121510599237843)) (node (lf 13872528070710259417144) (lf 7748515317645549535288) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 720655664502898824) (lf 131954482479200) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651826838) (lf 1135020364117311566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057749) (lf 101164465455116) (lf 68725987057749) (lf 68725987057749)) (node (lf 974959) (lf 134148204068944) (lf 974959) (lf 974959))) (node (node (lf 12550627467) (lf 981863890047156240) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 76972794044428) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 1098997066267262996) (lf 16040911015) (lf 16040911015)) (lf 3326251)) (node (node (lf 10805813393) (lf 7600842270470639566876) (lf 10805813393) (lf 10805813393)) (node (lf 129757137682628) (lf 122608834625584) (lf 129757137682628) (lf 129757137682628)) (node (lf 70926083956785) (lf 13288407110) (lf 70926083956785) (lf 70926083956785)) (lf 3228009))))) (node (node (node (node (node (lf 155653) (lf 3260781) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 8855220867485170778140) (lf 1368227) (lf 1368227)) (node (lf 129757137633420) (lf 120959097602096) (lf 129757137633420) (lf 129757137633420)) (node (lf 111225898279994892218925104) (lf 1769552) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 11476770955) (lf 963877533110681628) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 837765194645454894) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206611) (lf 972854494452875272) (lf 134705007206611) (lf 134705007206611)) (node (lf 141303956283609) (lf 891813888269008952) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1204243) (lf 1117024659922944112) (lf 1204243) (lf 1204243)) (node (lf 8120639543) (lf 8855401042256591503444) (lf 8120639543) (lf 8120639543)) (node (lf 12839366271999406669852) (lf 846753699786522636) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105583) (lf 120960775422044) (lf 2105583) (lf 2105583))) (node (node (lf 33537050976269) (lf 9150666003643397701648) (lf 33537050976269) (lf 33537050976269)) (node (lf 1441222253529727008) (lf 891794096455729172) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7584161895) (lf 11140464678) (lf 7584161895) (lf 7584161895)) (lf 3424567))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 8855392004271011168284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192783) (lf 122610043519032) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880243) (lf 15838576744) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720907) (lf 963865988708352046) (lf 86321394720907) (lf 86321394720907)) (node (lf 3959873587) (lf 981880382721572910) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406036) (lf 120955406614536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980599019) (lf 891816087292264508) (lf 16980599019) (lf 16980599019))) (node (node (lf 46731190542357) (lf 6420169578360718196752) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416630952) (lf 1135026961187078234) (lf 12416630952) (lf 12416630952)) (node (lf 778327) (lf 14496727060) (lf 778327) (lf 778327)) (lf 1056893)) (node (node (lf 103914386137229) (lf 1080956277062172696) (lf 103914386137229) (lf 103914386137229)) (node (lf 5839118407) (lf 14966734898) (lf 5839118407) (lf 5839118407)) (node (lf 15772246187) (lf 13556596784) (lf 15772246187) (lf 15772246187)) (lf 3260741))) (node (node (node (lf 9597689991) (lf 963859940119330832) (lf 9597689991) (lf 9597689991)) (node (lf 11342758024) (lf 9297942731852075089960) (lf 11342758024) (lf 11342758024)) (node (lf 120410953392339) (lf 1099000917779185732) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205973) (lf 103361072824368) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1140973575) (lf 927843788759089210) (lf 1140973575) (lf 1140973575)) (node (lf 7852236851) (lf 8855401025763917086774) (lf 7852236851) (lf 7852236851)) (node (lf 9076798002144061472918) (lf 846751502105542664) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672121417788) (lf 8117513256112264724548) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691175955) (lf 6862972500923845558288) (lf 3691175955) (lf 3691175955)) (node (lf 138001394393259) (lf 1004406080123928584) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876163) (lf 6936804515414115024916) (lf 1876163) (lf 1876163)) (lf 3318163)) (node (node (lf 10551960966120767406094) (lf 102261024309272) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 5436383241) (lf 1826896) (lf 5436383241) (lf 5436383241)) (node (lf 16175177957) (lf 129754318340146) (lf 16175177957) (lf 16175177957)) (lf 3227987))) (node (node (node (lf 2751668233) (lf 116561319460888) (lf 2751668233) (lf 2751668233)) (node (lf 15906201741) (lf 963862685677174824) (lf 15906201741) (lf 15906201741)) (node (lf 51132995625029) (lf 14967046224) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 6979977264) (lf 16712130743) (lf 16712130743))) (node (node (lf 44531361882121) (lf 116554675683395) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512781245968695318) (lf 8043735292514105196622) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8191345281055680184474) (lf 1062924286098538504) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131196) (lf 1062958370959196230) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1946378259) (lf 927820694518611984) (lf 1946378259) (lf 1946378259)) (node (lf 499741) (lf 14966423564) (lf 499741) (lf 499741)) (node (lf 7852630117) (lf 118757188567060) (lf 7852630117) (lf 7852630117)) (lf 3490077)) (node (node (lf 1318945) (lf 138546787385368) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 16376127604) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 12617318460) (lf 16040943823) (lf 16040943823)) (lf 3408225)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 819740900531290140) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929432590) (lf 129757338239024) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541484) (lf 16375513168) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476885643) (lf 1134996726765027356) (lf 11476885643) (lf 11476885643)) (node (lf 3288719401) (lf 7822347324439237607470) (lf 3288719401) (lf 3288719401)) (node (lf 134704470319253) (lf 6936642379230459625480) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153058410315284696) (lf 1062950674377605176) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10403094675) (lf 1135043458626453624) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 9298140914424935563348) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733455517) (lf 118756651696140) (lf 121510733455517) (lf 121510733455517)) (lf 2056431)) (node (node (lf 85835946946058649289785356) (lf 927827290380009496) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 614467) (lf 945837291984273428) (lf 614467) (lf 614467)) (node (lf 108807751488355205487820840) (lf 11140726822) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3440955))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 57727649128487) (lf 8855419025868775440412) (lf 57727649128487) (lf 57727649128487)) (node (lf 6510223377) (lf 891820484734795844) (lf 6510223377) (lf 6510223377)) (node (lf 9224480056519836713138) (lf 118758396264486) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155211) (lf 95663954616366) (lf 1155211) (lf 1155211)) (node (lf 133603213631667) (lf 1116988373153349678) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 891787497708060680) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 990895278289190972) (lf 16846315707) (lf 16846315707))) (node (node (lf 5704491029) (lf 702640713149677584) (lf 5704491029) (lf 5704491029)) (node (lf 1531963) (lf 105013293342740) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 134150351650836) (lf 1827023) (lf 1827023)) (lf 8657969249)) (node (node (lf 8117288054694580748428) (lf 927837185984806936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035945575865442498) (lf 14966816828) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314408036) (lf 14764703792) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162443))) (node (node (node (lf 11208351879) (lf 1080953530431176720) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 9150404808059149271080) (lf 1400875) (lf 1400875)) (node (lf 120410819158163) (lf 1004418178912763974) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135043461982863572) (lf 945863679390810160) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 9731956875) (lf 1080966176089964602) (lf 9731956875) (lf 9731956875)) (node (lf 7852204053) (lf 1135007169977778230) (lf 7852204053) (lf 7852204053)) (node (lf 136354006221012) (lf 882780299124572168) (lf 136354006221012) (lf 136354006221012)) (node (lf 139105067245789) (lf 1062968272469459012) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12282159239) (lf 8043564121643404345360) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 1004413776705437704) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 9002839851673342902292) (lf 1892547) (lf 1892547)) (lf 3293453)) (node (node (lf 1564833) (lf 981901273039798296) (lf 1564833) (lf 1564833)) (node (lf 1477237857751449608) (lf 1769663) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16980484325) (lf 111063023042616) (lf 16980484325) (lf 16980484325)) (lf 3359063))) (node (node (node (lf 79174032212100) (lf 13087014936) (lf 79174032212100) (lf 79174032212100)) (node (lf 15839084684) (lf 8855419032465845207080) (lf 15839084684) (lf 15839084684)) (node (lf 46734814781461) (lf 122610043732050) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 120960775323696) (lf 16577781943) (lf 16577781943))) (node (node (lf 82209907429028706310520840) (lf 117660831187030) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 101717107859607) (lf 963883576398102606) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 990866691792273416) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 1098993765584617552) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 7896161305839299887120) (lf 6107389979) (lf 6107389979)) (node (lf 12685107357) (lf 882782499154460684) (lf 12685107357) (lf 12685107357)) (node (lf 15906676933) (lf 1098959680724140052) (lf 15906676933) (lf 15906676933)) (lf 3490079)) (node (node (lf 6509830173) (lf 6862945485923151052828) (lf 6509830173) (lf 6509830173)) (node (lf 13624713357) (lf 882798991828877354) (lf 13624713357) (lf 13624713357)) (node (lf 16040714415) (lf 115461874925636) (lf 16040714415) (lf 16040714415)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 8855274910680699322396) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071978770998051014) (lf 118759201955890) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679251) (lf 134154512400466) (lf 7852679251) (lf 7852679251))) (node (node (lf 1155085) (lf 1080956280485314600) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 7896161322331974303790) (lf 7583703087) (lf 7583703087)) (node (lf 134704738771141) (lf 97865662087176) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153058410180837560) (lf 1098979471933636664) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12013756563) (lf 819734300642705424) (lf 12013756563) (lf 12013756563)) (node (lf 991289) (lf 9150666041026793046100) (lf 991289) (lf 991289)) (node (lf 16980353237) (lf 97866467393556) (lf 16980353237) (lf 16980353237)) (lf 2023647)) (node (node (lf 86322065875085) (lf 1080949679992307736) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 81370840555540) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 111062083518506) (lf 16040960235) (lf 16040960235)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061833) (lf 9150666010240467468316) (lf 31339370061833) (lf 31339370061833)) (node (lf 1728595) (lf 122608700489796) (lf 1728595) (lf 1728595)) (node (lf 8121131093) (lf 97861903990832) (lf 8121131093) (lf 8121131093))) (node (node (lf 10537279629) (lf 927841589735833654) (lf 10537279629) (lf 10537279629)) (node (lf 1089973376620322978) (lf 9298276001523035996206) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 119311441748119) (lf 990866690986606600) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298289549712696230074) (lf 990895279094595644) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 954848892909928580) (lf 6420223621556246741008) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11584825526706189451290) (lf 666607518017028104) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12987084341976450596896) (lf 882786895388868628) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 17249050865)) (node (node (lf 270359) (lf 1080959575597105176) (lf 270359) (lf 270359)) (node (lf 8486466157489704943750) (lf 13289119814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441600868452) (lf 101167015591986) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3342667))) (node (node (node (lf 13356032135) (lf 107212852920344) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 927833888658145320) (lf 11745452171) (lf 11745452171)) (node (lf 133605092909203) (lf 108858631249990) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 1098986069003108400) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 113262784675918) (lf 11745222795) (lf 11745222795)) (node (lf 11363716799950966112276) (lf 954865382027067450) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 51133398278219) (lf 972886380290555912) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719085) (lf 118760544010310) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31337759285257) (lf 9297942718657935556624) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 118756383383560) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 846758100785922068) (lf 1925283) (lf 1925283)) (lf 3522833)) (node (node (lf 1564827) (lf 1135023662652096536) (lf 1564827) (lf 1564827)) (node (lf 12175328513094792527882) (lf 14764728412) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 120958627840056) (lf 1957999) (lf 1957999)) (lf 3539287))) (node (node (node (lf 92368641532036) (lf 138549404860440) (lf 92368641532036) (lf 92368641532036)) (node (lf 26941189349415) (lf 1134999473396383784) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045589) (lf 120960775348316) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445950943288) (lf 7231970454783723536440) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 79724190736521) (lf 1117012567442522202) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 9298140911126400680014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605909) (lf 666609713886167052) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007735) (lf 120953259130960) (lf 1007735) (lf 1007735))) (node (node (lf 14698127515) (lf 9298113855443775946768) (lf 14698127515) (lf 14698127515)) (node (lf 138551150198940) (lf 1004418175020449804) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274535) (lf 9002956945263654748180) (lf 7047274535) (lf 7047274535)) (lf 3162411)) (node (node (lf 270353) (lf 756690505747988508) (lf 270353) (lf 270353)) (node (lf 15906611397) (lf 105015708942384) (lf 15906611397) (lf 15906611397)) (node (lf 62129722695729) (lf 134153572876356) (lf 62129722695729) (lf 62129722695729)) (lf 3260771)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 927827291588378652) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092016033906830) (lf 1004410481391730744) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 16376332404) (lf 16846332147) (lf 16846332147))) (node (node (lf 1206973497100812292) (lf 1116985074618228776) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 62125695639569) (lf 9150539919346505515054) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510330671253) (lf 108860778528776) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615707) (lf 882808888037507132) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677893651) (lf 1080943082922508304) (lf 1677893651) (lf 1677893651)) (node (lf 8120639529) (lf 1117010363385905238) (lf 8120639529) (lf 8120639529)) (node (lf 1135028616763703452) (lf 108861583835156) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9445859000902036996286)) (node (node (lf 88521223348365) (lf 927833887449874456) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369674949) (lf 14966636582) (lf 15369674949) (lf 15369674949)) (node (lf 16040943819) (lf 12348489776) (lf 16040943819) (lf 16040943819)) (lf 3522881))) (node (node (node (lf 13221601413) (lf 783715955024183312) (lf 13221601413) (lf 13221601413)) (node (lf 10920724719606218145800) (lf 7895990182247599030312) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 102158438020456222141603906) (lf 122610043617348) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905641320661) (lf 101162049536048) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1155205) (lf 107214598307894) (lf 1155205) (lf 1155205)) (node (lf 4094107699) (lf 8855364996966898057270) (lf 4094107699) (lf 4094107699)) (node (lf 118211661586583) (lf 828737103596027912) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 972886384317087812) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 116558702747780) (lf 8855193839290336739344) (lf 116558702747780) (lf 116558702747780)) (node (lf 103916399648939) (lf 1004396184519131144) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 990873288056373268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3219847)) (node (node (lf 221199) (lf 100062001020952) (lf 221199) (lf 221199)) (node (lf 7047094343) (lf 13556768842) (lf 7047094343) (lf 7047094343)) (node (lf 16980484331) (lf 11946033202) (lf 16980484331) (lf 16980484331)) (lf 3490127))) (node (node (node (lf 13745036271621) (lf 107214061027352) (lf 13745036271621) (lf 13745036271621)) (node (lf 129205167055019) (lf 954855486422417448) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929188018558074372242) (lf 122610043666506) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986667575) (lf 108858631045168) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 1135020368882270286) (lf 13892968591) (lf 13892968591)) (node (lf 30239992635415) (lf 9298140900131284402234) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439131) (lf 9002902895471056437256) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224522429) (lf 1098987168514834502) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10330428896601853558792) (lf 9150404794865009737744) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8389107771) (lf 1062924286098661384) (lf 8389107771) (lf 8389107771)) (node (lf 1876069) (lf 8117450179329202356244) (lf 1876069) (lf 1876069)) (lf 3473689)) (node (node (lf 1826967) (lf 1080983764853276696) (lf 1826967) (lf 1826967)) (node (lf 15772278987) (lf 1826920) (lf 15772278987) (lf 15772278987)) (node (lf 16175194347) (lf 107764756545596) (lf 16175194347) (lf 16175194347)) (lf 3244381))) (node (node (node (lf 5033271307) (lf 837759151358033948) (lf 5033271307) (lf 5033271307)) (node (lf 96218744414351) (lf 7822239238048180518958) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307530437) (lf 120953259155548) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872528070710125199416) (lf 882806689014251576) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 79724123619464) (lf 136350381572192) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653868811560468630) (lf 9150666037728258162766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555767837) (lf 9395896332) (lf 53332555767837) (lf 53332555767837)) (node (lf 974943) (lf 1062968273408983122) (lf 974943) (lf 974943))) (node (node (lf 14698111115) (lf 8855419019271705673744) (lf 14698111115) (lf 14698111115)) (node (lf 4094107697) (lf 12819005460) (lf 4094107697) (lf 4094107697)) (node (lf 16577781959) (lf 990873288862040084) (lf 16577781959) (lf 16577781959)) (lf 3359023)) (node (node (lf 10805805200) (lf 7822203199355556839452) (lf 10805805200) (lf 10805805200)) (node (lf 120959836651660) (lf 122609103093808) (lf 120959836651660) (lf 120959836651660)) (node (lf 111225898279995991999184976) (lf 134153707094086) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3309929))))) (node (node (node (node (node (lf 286725) (lf 3309933) (lf 286725) (lf 286725)) (node (lf 1400995) (lf 9150368772665060474908) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 6980100144) (lf 1695823) (lf 1695823)) (node (lf 140753663541484) (lf 14764703824) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624254603) (lf 981874339434151964) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 8855274920576303972398) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330785941) (lf 8117197971152999383048) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303956283577) (lf 118759604486200) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570207763) (lf 1117024662070427760) (lf 5570207763) (lf 5570207763)) (node (lf 3825655849) (lf 9298122900026426048596) (lf 3825655849) (lf 3825655849)) (node (lf 12839492372788973043740) (lf 118756651433996) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105567) (lf 129756868477032) (lf 2105567) (lf 2105567))) (node (node (lf 51129237020685) (lf 9298239956233342550032) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441222253529661472) (lf 1004411578487455764) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 8121098345) (lf 101166210285606) (lf 8121098345) (lf 8121098345)) (lf 3506487))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 9298113862040845713436) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 105015709335608) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315731) (lf 16375513192) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940491) (lf 981880387217866798) (lf 9731940491) (lf 9731940491)) (node (lf 3959840787) (lf 8855419035764380090414) (lf 3959840787) (lf 3959840787)) (node (lf 9002984002601856041108) (lf 9127657480) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980599003) (lf 909830484191166524) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677893637) (lf 7600761199080276983824) (lf 1677893637) (lf 1677893637)) (node (lf 136351858475176) (lf 9298239996915272777818) (lf 136351858475176) (lf 136351858475176)) (node (lf 778319) (lf 120956211920916) (lf 778319) (lf 778319)) (lf 8658034801)) (node (node (lf 121508719730837) (lf 1116985074618007576) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023109831) (lf 12819300408) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 655408) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293509))) (node (node (node (lf 10134560903) (lf 981874338628845584) (lf 10134560903) (lf 10134560903)) (node (lf 101166412513416) (lf 7600878305864728363048) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092925651) (lf 1004413780866187334) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664461525) (lf 1062952873400696880) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3154255887) (lf 954865386523361338) (lf 3154255887) (lf 3154255887)) (node (lf 7852154901) (lf 981884780768084022) (lf 7852154901) (lf 7852154901)) (node (lf 9076798001593970114710) (lf 972880882732335112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852565098911132447113276) (lf 945863680867319876) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5838921751) (lf 7600842263873569800208) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 882780300131205128) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 7231952420594004721684) (lf 1876131) (lf 1876131)) (lf 3326211)) (node (node (lf 1319067) (lf 1080966172666970136) (lf 1319067) (lf 1319067)) (node (lf 7046995977) (lf 14094426194) (lf 7046995977) (lf 7046995977)) (node (lf 16980517101) (lf 134152364916786) (lf 16980517101) (lf 16980517101)) (lf 3277139))) (node (node (node (lf 92918464454791) (lf 117658683621400) (lf 92918464454791) (lf 92918464454791)) (node (lf 15906349197) (lf 8855401018067335692328) (lf 15906349197) (lf 15906349197)) (node (lf 64327672045651) (lf 129757338239056) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880279) (lf 134148203872304) (lf 16577880279) (lf 16577880279))) (node (node (lf 44533509398541) (lf 116561319559252) (lf 44533509398541) (lf 44533509398541)) (node (lf 11437512781245968597014) (lf 954876377143345230) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9224371956933029675162) (lf 1098953083654373384) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513899808129212) (lf 1098987168515031110) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3959660571) (lf 8855364976076177129488) (lf 3959660571) (lf 3959660571)) (node (lf 1024061) (lf 1004393985764278284) (lf 1024061) (lf 1024061)) (node (lf 7315693637) (lf 990873288056635412) (lf 7315693637) (lf 7315693637)) (lf 3522845)) (node (node (lf 2214830105) (lf 1117024657037197336) (lf 2214830105) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 16375513183) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 134153036005436) (lf 16040943791) (lf 16040943791)) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 8855256896282189807644) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405532717255) (lf 134153237332016) (lf 131405532717255) (lf 131405532717255)) (node (lf 17181843694) (lf 120960372670546) (lf 17181843694) (lf 17181843694))) (node (node (lf 13624369291) (lf 783718705078321192) (lf 13624369291) (lf 13624369291)) (node (lf 26941189333009) (lf 927837187193028654) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510599237829) (lf 666607517010395144) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153058410315284664) (lf 9002956965054864048184) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013707411) (lf 702640708586242064) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 1080980466318442580) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 990868890010124300) (lf 16980353243) (lf 16980353243)) (lf 2056415)) (node (node (lf 85837127663781805736280084) (lf 954848888546885656) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 1004418175557320724) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 14496874534) (lf 7315742795) (lf 7315742795)) (lf 3506491))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174537) (lf 9298140883638609985564) (lf 31338833174537) (lf 31338833174537)) (node (lf 7583965201) (lf 1004411581708681284) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 93463857463338) (lf 2007157) (lf 2007157))) (node (node (lf 86321394720901) (lf 1080959579020197934) (lf 86321394720901) (lf 86321394720901)) (node (lf 133602945163411) (lf 1135002771931267118) (lf 133602945163411) (lf 133602945163411)) (node (lf 12618104422856248672278) (lf 74772159791112) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250203) (lf 103361072988220) (lf 16846250203) (lf 16846250203))) (node (node (lf 117108525670547) (lf 8855139796094808195088) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064487979) (lf 105015709261880) (lf 33539064487979) (lf 33539064487979)) (node (lf 12986944728738600452128) (lf 6936723450620822208532) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 1056881)) (node (node (lf 8117414157133615939724) (lf 954858784151683096) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 963883583311200390) (lf 13154902084) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1639371844329750628) (lf 852016) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3244363))) (node (node (node (lf 13355835527) (lf 1080971122617221136) (lf 13355835527) (lf 13355835527)) (node (lf 10994520702000933650442) (lf 8855274917277769089064) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133604958691475) (lf 118760544133190) (lf 133604958691475) (lf 133604958691475)) (node (lf 1117027414004498644) (lf 118760409694256) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9731956871) (lf 1135009371618508858) (lf 9731956871) (lf 9731956871)) (node (lf 7852236821) (lf 9150666024534118629430) (lf 7852236821) (lf 7852236821)) (node (lf 16644776150) (lf 972885280778911752) (lf 16644776150) (lf 16644776150)) (node (lf 139105067245757) (lf 990899677141106756) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429642887) (lf 783705506442493968) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 122604673957896) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 7231970434992514236436) (lf 1892515) (lf 1892515)) (lf 3326221)) (node (node (lf 1826977) (lf 116554675683352) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 1769567) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 12348686392) (lf 16980484325) (lf 16980484325)) (lf 3424599))) (node (node (node (lf 756683911430455428) (lf 131952334995480) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129754989936780) (lf 9150566937645734903848) (lf 129754989936780) (lf 129754989936780)) (node (lf 64327135158293) (lf 990907373118521426) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577650871) (lf 14496366640) (lf 16577650871) (lf 16577650871))) (node (node (lf 82209907429036952849072140) (lf 1080981571400237142) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802102669479) (lf 8855401038958056620110) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817045) (lf 1062924286098735112) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056887) (lf 14496366672) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 8043735258429244735504) (lf 10537361555) (lf 10537361555)) (node (lf 16980091067) (lf 1004411577950584844) (lf 16980091067) (lf 16980091067)) (node (lf 16443547845) (lf 972892978165727252) (lf 16443547845) (lf 16443547845)) (lf 3162407)) (node (node (lf 2214797329) (lf 7600815248872875294748) (lf 2214797329) (lf 2214797329)) (node (lf 15906611403) (lf 118758665084970) (lf 15906611403) (lf 15906611403)) (node (lf 8855513644349823500462) (lf 14497120324) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 1597573) (lf 1597573)) (node (lf 100616656707719) (lf 9297996768450533867548) (lf 100616656707719) (lf 100616656707719)) (node (lf 999912930287337614) (lf 122610043469874) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679219) (lf 14765719644) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944059559947) (lf 1080971124227833896) (lf 15944059559947) (lf 15944059559947)) (node (lf 62125695688721) (lf 8043735274921919152174) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311307415701) (lf 101164197019656) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056315) (lf 882808886426894396) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 954842291477086224) (lf 14161436819) (lf 14161436819)) (node (lf 3825541145) (lf 9298239993616737894484) (lf 3825541145) (lf 3825541145)) (node (lf 14832803997) (lf 101165002326036) (lf 14832803997) (lf 14832803997)) (lf 2023615)) (node (node (lf 103914386186389) (lf 1134992876326060056) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 1062930883168428052) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 11409162282) (lf 16846266603) (lf 16846266603)) (lf 3440961))) (node (node (node (lf 10000343173) (lf 107212047581200) (lf 10000343173) (lf 10000343173)) (node (lf 57728186064937) (lf 9298239962830412316700) (lf 57728186064937) (lf 57728186064937)) (node (lf 50033618231379) (lf 945863680263340100) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389566549) (lf 882806686598234160) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537279629) (lf 954870335600754742) (lf 10537279629) (lf 10537279629)) (node (lf 1089971177395601554) (lf 837769592691966006) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804250415303) (lf 74773770403848) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 9003002003250161090620) (lf 2072701) (lf 2072701))) (node (node (lf 116558702747794) (lf 6862945479326081286160) (lf 116558702747794) (lf 116558702747794)) (node (lf 11585104750433446281258) (lf 1004384089891045384) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 876645) (lf 81369229557780) (lf 876645) (lf 876645)) (lf 17249018097)) (node (node (lf 270351) (lf 1116988373152940056) (lf 270351) (lf 270351)) (node (lf 5436399685) (lf 13288333382) (lf 5436399685) (lf 5436399685)) (node (lf 139104396091627) (lf 103366038880306) (lf 139104396091627) (lf 139104396091627)) (lf 3359055))) (node (node (node (lf 1122313) (lf 92369915805720) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 8855364989270316662824) (lf 15772016811) (lf 15772016811)) (node (lf 133605361344659) (lf 945866978798223434) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147479) (lf 108857020432432) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 1080977171206242382) (lf 13892706443) (lf 13892706443)) (node (lf 1387172460931514388) (lf 8855392020763685584954) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 104576584825608357357895706) (lf 8117459179931387346952) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719069) (lf 990900775847329862) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 84626873552489231146975240) (lf 7896026197850478526480) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1548349) (lf 122610043125768) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 882786896194338836) (lf 1990851) (lf 1990851)) (lf 3375385)) (node (node (lf 1826971) (lf 117654187327512) (lf 1826971) (lf 1826971)) (node (lf 12175328519691862294538) (lf 14967079004) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 12348883000) (lf 7584211023) (lf 7584211023)) (lf 3490139))) (node (node (node (lf 1138699) (lf 138551552344088) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 9150666016837537234984) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135043605) (lf 122610312216668) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259515448) (lf 7305793459875714990136) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 88520417976457) (lf 1135026963804553306) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651925158) (lf 1080977167783559246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398294557) (lf 666609716033650700) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 1098999263142838352) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 963849491537641488) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 118756651819020) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 990910675210174484) (lf 6912794663) (lf 6912794663)) (lf 3244331)) (node (node (lf 6509830161) (lf 8855193845887406506012) (lf 6509830161) (lf 6509830161)) (node (lf 14832672909) (lf 107764957872176) (lf 14832672909) (lf 14832672909)) (node (lf 62129722499121) (lf 13288210502) (lf 62129722499121) (lf 62129722499121)) (lf 3342691)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 127005338427527) (lf 8855364982673246896156) (lf 127005338427527) (lf 127005338427527)) (node (lf 6510223439) (lf 891813887665029176) (lf 6510223439) (lf 6510223439)) (node (lf 16443662547) (lf 14764802140) (lf 16443662547) (lf 16443662547))) (node (node (lf 1206980094371930122) (lf 819750800632234030) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 7583703057) (lf 9298113871936450363438) (lf 7583703057) (lf 7583703057)) (node (lf 134705007206549) (lf 9127460872) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389615675) (lf 891816085681651772) (lf 8389615675) (lf 8389615675))) (node (node (lf 46730922074131) (lf 1116971880478343184) (lf 46730922074131) (lf 46730922074131)) (node (lf 8120639513) (lf 1135024762163822678) (lf 8120639513) (lf 8120639513)) (node (lf 1826911) (lf 111060607123476) (lf 1826911) (lf 1826911)) (lf 8658067577)) (node (node (lf 103914654638229) (lf 954855485616750616) (lf 103914654638229) (lf 103914654638229)) (node (lf 14295801989) (lf 12819185706) (lf 14295801989) (lf 14295801989)) (node (lf 16040943787) (lf 12616958000) (lf 16040943787) (lf 16040943787)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 819744752043212816) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335497) (lf 783718700582027304) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438002440724053245970) (lf 990899676537126980) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576213) (lf 103359462211632) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286285) (lf 1080963977066709046) (lf 1286285) (lf 1286285)) (node (lf 3825623061) (lf 954863183003811894) (lf 3825623061) (lf 3825623061)) (node (lf 9076798002144061571270) (lf 828737105206640648) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329235005) (lf 891820485338775620) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237015) (lf 9150341744470226436112) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 122604673695752) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 81370840170516) (lf 1892581) (lf 1892581)) (lf 3227907)) (node (node (lf 778267) (lf 1080963973643681816) (lf 778267) (lf 778267)) (node (lf 5436399625) (lf 14966931530) (lf 5436399625) (lf 5436399625)) (node (lf 16980484331) (lf 14496972850) (lf 16980484331) (lf 16980484331)) (lf 3211601))) (node (node (node (lf 22541666230281) (lf 107214597963800) (lf 22541666230281) (lf 22541666230281)) (node (lf 8633913991695749628042) (lf 8855392010868080934952) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206032956583854226) (lf 990902975072010314) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130803) (lf 990902974870536240) (lf 16712130803) (lf 16712130803))) (node (node (lf 7600842263877932630150) (lf 963886881576763476) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 1080966172667281466) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139083) (lf 118756383260680) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664527037) (lf 990910678565617734) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10330428900450345598984) (lf 8855274904083629555728) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094124061) (lf 1062972116733624328) (lf 4094124061) (lf 4094124061)) (node (lf 7315726437) (lf 882786897804951572) (lf 7315726437) (lf 7315726437)) (lf 3490073)) (node (node (lf 1564815) (lf 1135026961187029016) (lf 1564815) (lf 1564815)) (node (lf 13893197963) (lf 15839256684) (lf 13893197963) (lf 13893197963)) (node (lf 16175194343) (lf 12617121852) (lf 16175194343) (lf 16175194343)) (lf 3277149))) (node (node (node (lf 5033517067) (lf 927831143905607708) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971431) (lf 819750796135940142) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704738771155) (lf 1062970465587028060) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775554777) (lf 9002893914660080746552) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 87970662170764) (lf 136352529055840) (lf 87970662170764) (lf 87970662170764)) (node (lf 1515577) (lf 9298239990318203011150) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 9396092940) (lf 68725987057693) (lf 68725987057693)) (node (lf 14093889000144529899614) (lf 990907373722501202) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 14698373275) (lf 9298140877041540218896) (lf 14698373275) (lf 14698373275)) (node (lf 3825606689) (lf 14966489108) (lf 3825606689) (lf 3825606689)) (node (lf 16577781927) (lf 9003001981259928535060) (lf 16577781927) (lf 16577781927)) (lf 3309873)) (node (node (lf 319523) (lf 7895990175650529263644) (lf 319523) (lf 319523)) (node (lf 129755929673868) (lf 12818448432) (lf 129755929673868) (lf 129755929673868)) (node (lf 111225344864161882050265136) (lf 13556645962) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3178861))))) (node (node (node (node (node (lf 548869) (lf 3342701) (lf 548869) (lf 548869)) (node (lf 1466531) (lf 9297942725255005323292) (lf 1466531) (lf 1466531)) (node (lf 44535523139655) (lf 129755190755376) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541484) (lf 852048) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476787339) (lf 89620667432988) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 9150422825756193669166) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 81372987424776) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641107641) (lf 990893079265935416) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5570453523) (lf 1135039058432458864) (lf 5570453523) (lf 5570453523)) (node (lf 3825655833) (lf 981901273442500692) (lf 3825655833) (lf 3825655833)) (node (lf 14832853205) (lf 990868890009862156) (lf 14832853205) (lf 14832853205)) (node (lf 2105535) (lf 1062970465587101788) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569877) (lf 756690501989793816) (lf 51131384569877) (lf 51131384569877)) (node (lf 1441222253261226016) (lf 909808494965243924) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 7584161833) (lf 103365233573926) (lf 7584161833) (lf 7584161833)) (lf 3359035))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061863) (lf 963856088607408156) (lf 31339370061863) (lf 31339370061863)) (node (lf 62127843434513) (lf 101162049855544) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 134156257230956) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940491) (lf 95663954444323) (lf 9731940491) (lf 9731940491)) (node (lf 7718002739) (lf 9298140893534214635566) (lf 7718002739) (lf 7718002739)) (node (lf 9003002017000365523092) (lf 134149546344456) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980598971) (lf 945859281344397372) (lf 16980598971) (lf 16980598971))) (node (node (lf 46730922074117) (lf 7822122127965194256400) (lf 46730922074117) (lf 46730922074117)) (node (lf 16644513974) (lf 1117024657037197408) (lf 16644513974) (lf 16644513974)) (node (lf 1827035) (lf 9932963860) (lf 1827035) (lf 1827035)) (lf 8658034785)) (node (node (lf 121508719730829) (lf 1134999473395925016) (lf 121508719730829) (lf 121508719730829)) (node (lf 118211393151111) (lf 14966784056) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 14093533232) (lf 1941613) (lf 1941613)) (lf 3342661))) (node (node (node (lf 11208302727) (lf 89619862126608) (lf 11208302727) (lf 11208302727)) (node (lf 101166412513416) (lf 819747497601056808) (lf 101166412513416) (lf 101166412513416)) (node (lf 118211795902611) (lf 122608834707526) (lf 118211795902611) (lf 118211795902611)) (node (lf 9298276040563618513108) (lf 891820483057057840) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5301739535) (lf 981886984287633466) (lf 5301739535) (lf 5301739535)) (node (lf 4094107669) (lf 1080963973644025910) (lf 4094107669) (lf 4094107669)) (node (lf 136903762043093) (lf 846751503716155400) (lf 136903762043093) (lf 136903762043093)) (node (lf 114852675792886373586534460) (lf 9002956971651933814852) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159251) (lf 7822203192758487072784) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 891787499385962504) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 828743700665794580) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 1319063) (lf 113256140750872) (lf 1319063) (lf 1319063)) (node (lf 7047094281) (lf 14093639762) (lf 7047094281) (lf 7047094281)) (node (lf 16980517101) (lf 103366441533496) (lf 16980517101) (lf 16980517101)) (lf 3342675))) (node (node (node (lf 92918464454789) (lf 117660831105048) (lf 92918464454789) (lf 92918464454789)) (node (lf 12617859212) (lf 9150548923247225389096) (lf 12617859212) (lf 12617859212)) (node (lf 51132995624981) (lf 134155384815696) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880247) (lf 990907372917112880) (lf 16577880247) (lf 16577880247))) (node (node (lf 44533509398537) (lf 1080980469741125716) (lf 44533509398537) (lf 44533509398537)) (node (lf 101717107957927) (lf 8855392031758801862734) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 990910674404868104) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9335178535360133824700) (lf 945866977925791818) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6107144219) (lf 9150512881256066826256) (lf 6107144219) (lf 6107144219)) (node (lf 8389107741) (lf 765688908842614796) (lf 8389107741) (lf 8389107741)) (node (lf 7852564549) (lf 81370840432660) (lf 7852564549) (lf 7852564549)) (lf 3359007)) (node (node (lf 2214830097) (lf 1135039055815114776) (lf 2214830097) (lf 2214830097)) (node (lf 14832722117) (lf 16376389748) (lf 14832722117) (lf 14832722117)) (node (lf 16040911055) (lf 108864805060676) (lf 16040911055) (lf 16040911055)) (lf 3473761)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 7822257242551085383708) (lf 100617059377319) (lf 100617059377319)) (node (lf 113813078204559) (lf 882803389875388466) (lf 113813078204559) (lf 113813078204559)) (node (lf 17181843692) (lf 14093713490) (lf 17181843692) (lf 17181843692))) (node (node (lf 13624500363) (lf 878297596123529256) (lf 13624500363) (lf 13624500363)) (node (lf 62125695688745) (lf 8855364992568851546158) (lf 62125695688745) (lf 62125695688745)) (node (lf 134705007239381) (lf 91268592222216) (lf 134705007239381) (lf 134705007239381)) (node (lf 1121531563521802424) (lf 118759604682808) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161191059) (lf 756683904919994384) (lf 14161191059) (lf 14161191059)) (node (lf 466985) (lf 1117009263874277460) (lf 466985) (lf 466985)) (node (lf 14832853149) (lf 93468420816916) (lf 14832853149) (lf 14832853149)) (lf 2056383)) (node (node (lf 85837127663781805736280076) (lf 981870486713761816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 118757188689940) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 11140923430) (lf 7315742763) (lf 7315742763)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 1080949679992864796) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192721) (lf 909834883244310596) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727597867093) (lf 990885382684278826) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731940485) (lf 1080971124630487086) (lf 9731940485) (lf 9731940485)) (node (lf 133603213598867) (lf 9150666020136072118318) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104422856248573974) (lf 945830694041813000) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250171) (lf 1062952873400860732) (lf 16846250171) (lf 16846250171))) (node (node (lf 117108525670533) (lf 9150287701274697891856) (lf 117108525670533) (lf 117108525670533)) (node (lf 32439015923739) (lf 12818645087) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695200) (lf 6936741465019331723284) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1056865)) (node (node (lf 8117414155484147122316) (lf 981880382318559256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035941177349128326) (lf 13154115652) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1639378441600868458) (lf 15838576688) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3260747))) (node (node (node (lf 11208417415) (lf 1116982327450206224) (lf 11208417415) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 9150422822457658785832) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605361377491) (lf 122610043633734) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980628) (lf 990899676335603760) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11745239183) (lf 981897979403911246) (lf 11745239183) (lf 11745239183)) (node (lf 1387141674337452052) (lf 9298239977124063477814) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 16644776148) (lf 882780300735184904) (lf 16644776148) (lf 16644776148)) (node (lf 139105067180253) (lf 9003002007648207601732) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429905047) (lf 8855220860888101011472) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 945830694914506760) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 7305757411287486660628) (lf 1990891) (lf 1990891)) (lf 3457297)) (node (node (lf 1269911) (lf 1080980466318344216) (lf 1269911) (lf 1269911)) (node (lf 12175328519692063694914) (lf 1827032) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1941733) (lf 115461069619256) (lf 1941733) (lf 1941733)) (lf 3473751))) (node (node (node (lf 92368171745412) (lf 131954482479128) (lf 92368171745412) (lf 92368171745412)) (node (lf 15839232140) (lf 1080956277062631464) (lf 15839232140) (lf 15839232140)) (node (lf 64327672045637) (lf 115455701016658) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 120953259130928) (lf 2039929) (lf 2039929))) (node (node (lf 82209907429036952849072136) (lf 119857706958938) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 100617327796375) (lf 981897974907617358) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 1098953083654569992) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056879) (lf 129756868477008) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 954842292282884112) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021021) (lf 909804096918732812) (lf 139100906021021) (lf 139100906021021)) (node (lf 134156258156740) (lf 8117513229723985657876) (lf 134156258156740) (lf 134156258156740)) (lf 3227943)) (node (node (lf 270361) (lf 7822176177757792567324) (lf 270361) (lf 270361)) (node (lf 14832722061) (lf 122610043404330) (lf 14832722061) (lf 14832722061)) (node (lf 1974385) (lf 120959433146436) (lf 1974385) (lf 1974385)) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 127005875314855) (lf 7822347314543632957468) (lf 127005875314855) (lf 127005875314855)) (node (lf 1071978770998050958) (lf 97863514972210) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7718199347) (lf 1769576) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559941) (lf 1116985074618007587) (lf 15944059559941) (lf 15944059559941)) (node (lf 3288670225) (lf 954858784957300782) (lf 3288670225) (lf 3288670225)) (node (lf 134704738771093) (lf 103363220307976) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389615731) (lf 972885284268572732) (lf 8389615731) (lf 8389615731))) (node (node (lf 7748434236364146507923) (lf 981863889643962384) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639513) (lf 981902372954128470) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 103364025614356) (lf 139103053717661) (lf 139103053717661)) (lf 1958111)) (node (node (lf 121506572230805) (lf 783718697226534936) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 1099000914557960212) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 11409358890) (lf 15906726091) (lf 15906726091)) (lf 3473729))) (node (node (node (lf 13221568645) (lf 734172510832263184) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128457) (lf 6715398561528040243240) (lf 57727649128457) (lf 57727649128457)) (node (lf 63228026200147) (lf 1004418178778546244) (lf 63228026200147) (lf 63228026200147)) (node (lf 112434676557187077582389332) (lf 891813885987192880) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1187981) (lf 963877534855512118) (lf 1187981) (lf 1187981)) (node (lf 1089973376418857106) (lf 8855274924974350483510) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 119311441649815) (lf 1098953083654111240) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732084829) (lf 1062952873401057340) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 116558232961156) (lf 7822176171160722800656) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104750433446281242) (lf 9127583752) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 942183) (lf 945837291111579668) (lf 942183) (lf 942183)) (lf 141304157634800)) (node (node (lf 778273) (lf 1135002771930857496) (lf 778273) (lf 778273)) (node (lf 7047012421) (lf 14966898758) (lf 7047012421) (lf 7047012421)) (node (lf 16175177963) (lf 107764085456946) (lf 16175177963) (lf 16175177963)) (lf 3440975))) (node (node (node (lf 13745036271623) (lf 107213658325016) (lf 13745036271623) (lf 13745036271623)) (node (lf 12550758539) (lf 9298086847040151207976) (lf 12550758539) (lf 12550758539)) (node (lf 8929206034056162730178) (lf 1004418179181199434) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147447) (lf 118760543928368) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 1080977173353726030) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 9298113878533520130106) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 891787499989942280) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719037) (lf 108858631127110) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10330320810210796666888) (lf 819734303461523472) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 499771) (lf 990866691188293640) (lf 499771) (lf 499771)) (node (lf 1990819) (lf 7748515297854340235284) (lf 1990819) (lf 1990819)) (lf 3408153)) (node (node (lf 1237135) (lf 1080981565829988376) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 1564776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 129754720993336) (lf 7584210991) (lf 7584210991)) (lf 3178845))) (node (node (node (lf 1812045835) (lf 783715955829489692) (lf 1812045835) (lf 1812045835)) (node (lf 11142328842871013457934) (lf 9298239969427482083368) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12544200348022960848916) (lf 14496366687) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13872496543863466164280) (lf 882806687403638840) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 720655664502898824) (lf 131952334995552) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651925142) (lf 1117005965339394126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 9395634188) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 129749620686928) (lf 1007711) (lf 1007711))) (node (node (lf 14698111123) (lf 8855401004873196158992) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 990868890211549196) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 1062968269248233492) (lf 16040911047) (lf 16040911047)) (lf 3309867)) (node (node (lf 794657) (lf 9150341751067296202780) (lf 794657) (lf 794657)) (node (lf 15906414733) (lf 122608700391472) (lf 15906414733) (lf 15906414733)) (node (lf 62129454063665) (lf 14497136710) (lf 62129454063665) (lf 62129454063665)) (lf 3211625)))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 8043735265026314502172) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7583965263) (lf 1004411580903374904) (lf 7583965263) (lf 7583965263)) (node (lf 16443662515) (lf 129757136912476) (lf 16443662515) (lf 16443662515))) (node (node (lf 1206980094170578948) (lf 837765199141748782) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11216124826914795094032) (lf 8855401021365870575662) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134704470204565) (lf 115457848393736) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255135803) (lf 972886383780216892) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946329107) (lf 1134986279256260624) (lf 1946329107) (lf 1946329107)) (node (lf 66524279021593) (lf 1080983764853325914) (lf 66524279021593) (lf 66524279021593)) (node (lf 794719) (lf 9932767252) (lf 794719) (lf 794719)) (lf 8658067569)) (node (node (lf 121506840682645) (lf 981877083783626776) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026937276495052932) (lf 1564720) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250187) (lf 13153894448) (lf 16846250187) (lf 16846250187)) (lf 3178821))) (node (node (node (lf 2617319431) (lf 837759150552727568) (lf 2617319431) (lf 2617319431)) (node (lf 101166412513416) (lf 8855220874082240544808) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438020455122562727954) (lf 107759119622212) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 118759872757808) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171471) (lf 1080971125167358006) (lf 1171471) (lf 1171471)) (node (lf 7852204083) (lf 8855392018564662329398) (lf 7852204083) (lf 7852204083)) (node (lf 8191327264458147414166) (lf 7231970428395444469768) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658419772) (lf 118760409792580) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3691192343) (lf 9297915697060171284496) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393267) (lf 860288693024784392) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 1062930883168043028) (lf 1925349) (lf 1925349)) (lf 3285391)) (node (node (lf 188431) (lf 1116992771199516696) (lf 188431) (lf 188431)) (node (lf 7047012361) (lf 1564752) (lf 7047012361) (lf 7047012361)) (node (lf 1941739) (lf 120958225186866) (lf 1941739) (lf 1941739)) (lf 3293521))) (node (node (node (lf 1677860873) (lf 107214866432024) (lf 1677860873) (lf 1677860873)) (node (lf 12684976269) (lf 9150539916047970631720) (lf 12684976269) (lf 12684976269)) (node (lf 8929206034056095482002) (lf 111057654505546) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 14496170032) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 116554675683363) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 1135009369001033786) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003407855819) (lf 990866690986868744) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664395965) (lf 118760544206918) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10330428900450345582600) (lf 7822347307946563190800) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8389107771) (lf 666609717040283660) (lf 8389107771) (lf 8389107771)) (node (lf 7852597349) (lf 9002893894868871446548) (lf 7852597349) (lf 7852597349)) (lf 3522841)) (node (node (lf 1826959) (lf 131948912312344) (lf 1826959) (lf 1826959)) (node (lf 15772377291) (lf 15838576735) (lf 15772377291) (lf 15772377291)) (node (lf 16175194319) (lf 14497054780) (lf 16175194319) (lf 16175194319)) (lf 3318163))) (node (node (node (lf 9597722763) (lf 954848888546943004) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 8855256906177794457646) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307530389) (lf 129749620686943) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775554745) (lf 891813886658396216) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 87970662170760) (lf 138549404860512) (lf 87970662170760) (lf 87970662170760)) (node (lf 466999) (lf 8043744303011894837332) (lf 466999) (lf 466999)) (node (lf 68725718556701) (lf 129751768203276) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 9003002015344788996178) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 1080943082923098128) (lf 1286173) (lf 1286173)) (node (lf 8657510449) (lf 828743701672427540) (lf 8657510449) (lf 8657510449)) (node (lf 15503777959) (lf 1062930883168501780) (lf 15503777959) (lf 15503777959)) (lf 3424565)) (node (node (lf 352291) (lf 8043564128240474112028) (lf 352291) (lf 352291)) (node (lf 129757137682572) (lf 14965932080) (lf 129757137682572) (lf 129757137682572)) (node (lf 111225898279995991998988336) (lf 134153975529546) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3195245))))))
set_option maxRecDepth 524288 in
private def p26145 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20c43f8474590621d123e5c8310f951ed641887b48f0f20c43c3478190621e023f9c80910291f7640487dc8fb7205c3ed47ad902e1eb23a4c8170e911ef641287bc8ed7208c3b5473990461ce23e0c8230f811bf641986fc8fe320bc37e453b8fe614ea3f7c7f10a751dae3f7853a8ed31fd429d41c38ed6070a3b3c76903851d163b381c280171d14005473d8e7a002a39cc739001512b629184ac895f148c257440b8a4a102a1e8c38b07a10f561c583d4879f0e2c1e7443f871a10fa7e4c51f0a5d14b628f852c9f7b07dc7de4faf86ea3eba1cfc38f073d04d629381349f5b08147d64fa386ea3e8a7d5c3951f553dee2bf8f7a9eff07d47bf4f5f8e5e3d7a7c2c5911f093df63148f7c9e8b0e247a24f43840e3d0a7b3c5271ecd3c8e2888f2285070de4141428986f20a2220dc52b0835138629384e087cb0e4c1f244158a561052209c52b08251066295841885eb0ddc17a42f986ee0be217dc37705f50d4e1ba8352869b0dd41a6434b86ea0d2a110c2030441088e10182228563081c15842b5840e0ad222fc39508bd11661ca845887630e441d844c58a521312261c5290985130629484c085e70ddc17942f786ee0bda15cc20705710ace10382b2856f081c15b425d840a09721d9c39107650ebe1c883ae87570e441d543ad87220eb222ec39508b912f629484bc897f14a425f44e98a4e13a2272c52709c9138e29384e289cf149c2734fc187223f0222bc39508ad3d062948f408363081c0d84f4b86ee3d2a7e3c1591f8b1f943acc81d0eb13f0e2a486488ee320743b847d18fd61f423c1c81d0f0517060b881a88b6b16d42e085589f83014c2bf83b29f7f035c06980269f7b147c397852e9c8334ec72081831a0d3eee39784fb02463b3c7b78fb888b70e5422d4fb983d20d640b2818c9d8711b47614fb788ea11b47624fb5819607827d9c1eb1f631fb40c687658f3a1d927d7c6a706993e867d08deb1a32119c6f745338a3e14ca1cfc037073d176e2ee85db0ab13bfe3f2881b903a206a767c51f03d613ec2974e699afa3b3c2358efe9ca71c0438486e088b718a422d4d419ca635042358e6888b7045422d4fad8726168c2ac434f86ea0d3a3bcc78f0ef13eae087845c9f5314a426544578a4e14a422b457d8afa15e438d4fa784a20d327d2c395021e116a7d1c6a7069d3e867d08d2108c634927d0c47108d638327cfc39508b53e7601a806e9f370be40a5806e84f3031413c435186ea0d427ccc3750d4e0d427cbc17103593e5638e86310d813e4e0fc8f91816603f2143c379050d09360ff807904993e3e14185e58bd217942ac424f83fe01e41274f8d8e121bfc3484f8b8e3e1b027c4c3750c36187c1a94743871616443a18f849f0f00bc78f4f8583fe01f41274f1f8aca0e623d2c7df0f491dee36f8775891e192a3a7c5470a921aca3a0c57f1e3d1966095818c828710bc0fa872b0a3e175c062832b0fc21f9c418880f0ece1dec417874f101a3e0c13c80ed01de17fc300824b0ae600fc03c802b0b1e157412787770eea1f7c40b87410fe21dbc005853b041a050c32c81c30dfa058434a83509f07175c14a80c504ed3e0639183829eff147c395842f0a6104067b687310e3503ee08081c901f503e606880f89efb045422f4f7b85ce3c7a7bcc0271e4a0ab417b4f778a523c9c013816d03c13dd63c88f7390621dea7b8c1cb03ba03e27b7c7e30ec320ac3b04f6d8d461a842ac4f6b8b3617b210fc203043d3c7e1018f1e9ed306ec076428f8bae0a3c30044178a56036c20b4f678d5211242724f65819e03ea7b1c51f03ee3d7c2988f618f321fa63f587e89ebf07dc1c34f5d8d3e05ac19b4f5b8a4e0dd4358871a836318a408a82b4835f06bc0e281b09ea314ec7a885b08d271784305468f8d261c043474f598e661b827abc7cb10621d527aac6bb0b613d4e01580e301353d463fe88230fdd3d3e2f985ac9e9b17c47a4c58d0b591e863d08801902e2002740ce8107763a123b9cf490ee53d2e336814f05ed1eae3d58f4990461e7a7a3c017001e01aa7a2c567006211d41cc4f438c4e1ac415b4f418cda053c2604f3f830a028279ec1410caa3cee0ae85b38cf216be3ae87eb103d04ee2ef860a826b1a9427240738276004409a407180e6003403845358b6614d42d7460f9e7204c2304c6090e06183a79cc10b0212078220bc5eb082d0a161bc82848dd314ac2f5841a8dcf1b9c37f86e89e6f14ac20b4f3590461eaa3fbc3f71c111f1641187728e7f1cfc3e2473b8e761fda799c7ad102e1f0a3a1c3d30e861dda3d8c7ab10461ff2140c37905011d0e3a187b09e631254797476d90461db2797c38f073d04e6087847f02713cb63f38f2b901e1d3a794c1f9015a06aa793c149029a009a792c14b028e009a791c6a502e61392790c0c5052203ba78fc05304413c7629383d9082d19460328067004d192e32885410c95292e18982ff061e292a4dfc31305fe0c444df4e918bee17d47484f1b838e073c0d64f19839207440d64f1585ce0c9a789c2030a920aac1114eb79d6e3c4c78a8de49d6f3adc16482bb1b893c5e6cd82c91b613c5615f8db49e27371c75bcdd9058636ca722c293053a250a721ce450bea17c47214e459c8a17dc75b4f1186220c4c4384f0f8096013c0f04f0d85260a744a84f0b807204e2784c1f70705) (q (ReplayFast.packedGroup 6 0x15b4249839ea0b715b482d5113807a3cba888c56d073d443e30e8faaa21b0ddc191510b8c820dca884c3651f01441e34e87f0a13b07240e8909ca20b0d6c0a2865b05460bfc1718f810f021e427fdc72d03e60a747fd51018a920ebc8805103840a080c141510188a6131287fc7350c0d40fe313903ea1fb1a74361478f804e3efc3c750fb8c7a19142f250f9850a0a1c12a82130ab1410606490409ef313bc34d872103d640dc1b48f78a1ef02d40fc81aca1eb05f435884e4a1e707c402f842b1f8943c606580cd004d3f667ec8386a1df0594876c69d066d3e661b68f98a1d71cbc874c1f5085614ca172c65b028a0b92256c1410caa12b2873c7830f15439672d83b91ca1438e64a8dd5046e366a870c47d0989437e27b84f516212bee2148afa943b10a420e8a1ca19f0c3486750dd861a04fc32b82e4a1b7053c262499589de26527bfc69b1efd43660f8815ca1af195433a50cf827e433a86ac03700dd434e22184bca1a3003c00b806ea19f1c9c80fc1f1203d43360f783650e46432e1888382a1930dd40b881e0a18f05cc1ef84e6a093017c82450c58a2a02e40b68026a187107c57b4afb883a2bea860c5eb01b6106285fc16f1fcb03547f25089828a422285ec19d1e713dd684b8eb68f130ce43c4879284ef3dd413b4fd583ee3f5285dc42b083a259a85cc3710ba202f41374fa382e23e8a7c1c1f31f061cb47b98791070d42de0b384f50cb13da60f387510ec63da2418c72b03ea20c285ac0d704320a1a7f6c1f51fd942ce22184c0a16315a4324403f807e07f2846c5eb211942be14081d705f542b602f815ca15704840f2818ca1531d743c250a7856e3d0c31484e4a14b00d403550a38f721f9a850c0bd06d63e5a84fc515017a05b60b6812d0355427605e81a8a1370a8c7ae509985460cda849c4f903e2424a84bc10d056142560a784c2a1273f247bccf790d813dfe3908f7ea1233efc1435087a10e110c38484e4a11f0e541c984e2a11b036c143508b82ba06fc07750898cb60b8a843c44309c613041f08f26a0cb04fc2159064a10b0f840bd84e6a10700d40359081803204c283fc0d700d541f61ec907aa04f18d40958d7c8f6f409c3db507b8dfe1c0c83cc4e720ef074479b4ff59fea063a7f0c5071fc11e363b1878ca0eb087c17c50739fea1b023c7c2530509135619c878f09a941c63c38745066e04f415082f68f1f1e3c3c6506f83a2139a836c09304d541ae107828305021c440eb82f8a0d315fc02983b0a0cf09447cdc0db1f35058e3a687a6823f047c0b1506586024082831c0b501f1418601a8833004d417e7bc8fc8a0bb1d643ca83869fcf1a947f3505b893e3cba7e8c1f71fa141660868136a0af14fc2a7864ca09f095c82747cd8f9a1f9282ac7630f3120c62ea80c71061414e3858ff6a0a31f2c3f08532a09f0aa40134f7782da05bc32840ad815a3dda819c165206541360b6816f004d40ce1b09032a09702dc1375049827e05727e2c5331f8a057a823c7010e121b92822c74d100d410e332871aa0831764204503f8c461c6a81ec5d904ed40ee024806aa0730d9c3918384a06f13f4390820c85371724137428f8fce202479587e11ee60a6c06285d7051e09e411880eea06b09441344143852a050a819c69d067140c62b68f2ea05f1c8c1c2902d8d8640ae3fa8792a0531ea43f350278f9a12ba812c05f01dd408e0b98fe6a04307d402f901f8a663f140ae40b9817204bc0d5501d879a102280dd0151fa902be03380af01f540661c18fa702b9405e79282f8a02b1e643f48532a02703242055011885e14ca807c6b109d1058e0b1818ca01b099407d500b8b861562804c3a3200f196c802c145095d400e2e48608a00310bc14e8fd09fff031c20583bf0c013ff614880c51ff70e147ec80ec855f1aac0ba82af06a53fe60678ff784a20a127fac76510593fce12e826a9fe3092c1354fef819e3e4a7f6c0ef1e561f9c2994f7f9efe08327b4cf69031d3fae0a0815c9fd305cc2734fe787b2139a7edc0b503f23f6a7f2c3dd01213f8e1ec84169f2303447c84fe187b21bbe0be86b109cd180e091818c8bfb180c37785fc9fbf07a47eec72d07093f6e06880fc9fb31d443cc4fd7819e0a127eac72f07093f4e2e2813a9fa31cbc1c28fcf9ec208327e6c5d50746102a7e5c79b10253e9e3ae879890231fa44084f9b8bd60a127c7c73f0f453dfe3618f798fea1f8a7aacf7f1e5a03ba79fc2311b593c8605a81aa9e3f12440394833808601140f046fd83861bf2418c0ed0bfe1d4c409482f8bbe1062415c5df0c1920a639084fd1f9120962348d3290471784141481d822a18a415b48178fea1b1a40ac09301f5050e1ba8142901f0ddc7bc480d86ee3e6a3f5c3791f1d14be393852e8fbf00b479f47d58ac63d523a1c07d0e851e761bc8fa687130e2478f43d787160f5a298c1f31e41083628f853083fb07f410643d387160f4a1ccc389073110f61c6843c88770e3421d4441871a110226ac52109a9102629284088f371e743cd475f8f3a1d7a3a9c79d0ea5070e3f581c28ec71fac3b147bb8fd61eea3c7c7eb0fa91d463f587508ebb1fac3ae400b8f1e002a3a6c78f0e991efe3ef87be8e971f7c3a54809901e20323dcc80f0f711ea640787a88eff20743bf47cd903a1f323fac82b10511e2641587888fe3) (ReplayFast.packedGroup 6 0x163462d4565849e14e424d846117b615743d5856518ae2fec618838d0be616b47c34565849e14e4248849b08c22f6c61d85650be217cc5ff4b4b8ffa3cd41e94b3597b6157438b8705178618147a68b4b166a1ff479a83d3080e463c5db4b4d92e225ec21a8976969701ec2ae8f4d208a3d4a59ac55d0a522d2c5a88b4d00f616342f88f4d0ffa201479a874b07a60f548858425161a10d458c4af1878a1fce1db83c1188e463c5a647ab890a459a3d3cb9b1f822eda127c24f0a732f6c5c483bb170a463c1e38b3488af14a4293847b08ad093e1278bc90a721eac3f987a7231a1c14389868b0a4e14ac63584d316422bc420e8c628fe714e43f98b5d97b631e45a1d18f189e2cee1dd8c628fe719bc24a8fa88f57316c3d3c49522fd14e65e48bcf176214e45de8bdb0ac21eac1e287a68f5700bc2318c070f560e623d3cbdb23261e9a29ccbcf17622f6c8c98539078a1e9e5a8918f076e312a29ccbb117b614e45d5853917622f6c8c783b7188914e61278be70a722f245e78bb108c600bc5ed856107321e7c3e084d3087e040c2c8858d0f461fcc3d3874d18ea2db431b86bd078a2d0c59d826116b931d603d803518e946763aa87cb095d31d60988c2d82fe027a5f4c425018e3fb22b8c5290a5615cc2b88be91f8230b2608c035047a45b25e4cc111792125463a519b807a1de62b58f2e849f093c3bc87b3179130468bf8c7497df118c8bf8c3a9793024c1fd4bab878a2d2a3d9c56d22251de68bf8b90849f2df424b8c7517b6118424f848b092e2eac5f78c5b0b222f2461b84d3180e1ecc3d787790e7e185c60891990656093a5e4c5910ac200bc1cc879f1e6a301c5e451998c3e465e08682b69757122c24f846117b62ec45ea8bc9177a1584017839909a601ec3cf87a70f821d3430b8ba30c3e043415b833b1756062404f4bd18c3e2f428caceff0cf1464e23f916688b33f1c7e4445788b2115c8c8c0110a823cba8c7c5290a5645928c6c48922cd462e23d839ea313149c5128b0b09e22c428c3c32b06e54616293852b2307023c2d183e4a303187c15b517f8a5213228bec0bd03552e860178ba0931b149c4c64f7d8a52149c7be517b8a52149c29583ab075a151c00b83e4a2f300f424a8136931f263c8bc89d909fa27728bcc4f109ee278a4c6c9cb139a13c44c651778d1a133281ec0c9207909de06485d904ed204640886008e7b1d2439e517595d6107c58c4aed883a2bb28b9c7170e0a18328b8c5c90c0d45be0fb872f0d3613bc1b2910920561b0263ccc7916aa0f1c631516d808e01ba8b5c2e70645459e294852722cd45a630e8456a2cf043c22c4f7d872a3df25b6c5290cde13325b2cb6d1f822d928b2c0490759458e39086c6a2c3289450fc4ef143d1e86358817d06a115962c685650f41457e1ab82c51eb9265610182408a5f147c27c862f0a5e3bfc33a498f931e26544c8515d890e0e7a8adc2e71e260ad2649cc93058a321a8acc539087d455635284e0a2a708dc6d8510b80f6026a7c7c6890e353c2e0b984e897c7133c33084c897a30cec15b43d380f616341e94bc58b1e093a01fc573007d2ea617382b4974b19b486d4ba19f1e0e625bdc72907062d8616c867495b71a1c3bd4617820e185a3d2c6df06e5185e30b843e8b6315a432742d98f36208209cd153175a0b6409c8ba517422ea4161915487132b6c56f84f11429069e3f988028273454c5d68ba105b22e945b0813906ea2f145bd81a7017a0dca0d3c03116c216c41c487a5034d2f16132837506ee068c1b98bc522160c9a5e2c70f0e0e1b8478f870706ee1c5434583268b630b145f14389900a0dd4132825f17ba2e742b2858f017a0dcc35a85b0834f1b741c48bdc827345645e2846106ea04e45e881a706e61b7c5f1847516f6043c785515988d245565e5911d17c50b665b0837505b245548ac915b178a11ac5bd81a306e5456e8ac915506ea04e41b981a717a145668ac8ba0a2ab2e848aa915985762ea28aacba122aa2f1409c8bd10dbe0afc5f1413988e22dec5e5803902714556234846317c61b7c5e84139834604e2540c4d3087d0b665d08b6122aa2dec5cc82d906ea0ddc1bc82bb057e2ea45f181a306e6097c5ce8b9f04e629ec18986411501455615e8ba0a2a745545b08bad06ea0ddc1bc82b1212e0acc00f8b7b0a9e187c12e8be3173a45648ad8373034e09948a98bd10d762f728adcbe3175a2dec35a915384ca2f742c79153100a16c28accbe316f60b345d451578f463d128aad1550ace2eb28aac37506ee448c5f147a1873216b63d085aca2a71e947a25151803e0ac28a7c37506ee425a3eac58f0fa9301e03d84d307a92fd623e869097672fd41fb8c0697332f5c5cc913117660eec5df514d808e42923bbc7770e9644828a5c4a31e5d452613782670b3209728a3c5af02b1451624b8690a287153c32451418c3a043c2458f9ea27f003400c8136a27b0acc15885490032088a89dc08304b944e603c809aa26f151c11151358b46023c12e51338612244a898c37706f244be2bf8053044544b6258912b80920ec2894c07d0b220f52893c07b013d449625884c88573045431482b89fe3024c7f851238c3e0aca890c079013d447e00f8136a2170dd48858072a0b700f482d511d86ee446e34383269f4b12c47d251198916445e0878136a22b))) (q (q (ReplayFast.packedGroup 6 0x488e3958532a443090c107832704913ad627e8eb4a43f0d8c8e14de7878a0efc6f3521d993a37a41e28e06868b0d140f0521b8b0a46de39591b70a654866397901e8acb07bc09083630aca056a90bc11303c1205e40b8792a42b1cac214901ea4271cbc80c5207a40e090a908c4cf08861332907c363237d483639385af82ba16bc33a520b829e0be2796c4910ed5301e01b8c069def467c76cc01900d5338e6718ef7077e3b62074c1f50a663cb40745209856a0d3a903c20f064d0cf6089833ca40b07a41b38f80a4070d8c1c141b3824205520afc67b103e1d740adc15f0366056a81bc1b90319064627e90371ede0642813ca7713ea409c52e5201875e035c14051a9a3d6014c8d451ff82ea19428fecdb3058a34528fdc235044f089c6c751f98e5240628fbc31714e92b365668317060626f2566cacd06022792748ce0b0596347a745ce911d1617cc74451f585fe292280cc1ef203147ce27591be9bf7380c6fb8e169b7337ec68d82c51b7147c602284c4a3df07c47bf51ed8a1a1b828f5c053043d47a6647822b194916ce32b85b32091324e6498ca6a3cf07bc1c182d90cf147968df89de9af318cc0948d789587050409f8ac2a3c7014425b83b0867b0cf415b4eef945e2c348138b289ad307c432b813f0e4e14cc3f287590f06206c8c98159058a19d26b3cd691acd35fe77685f31ddd332e6ae8ccb1b0135a62fb85f51afd359e6b485f31acd0b56094863305a9478638e86310ce9363670b822b1b19477e343856e8edf07dc3b751dd83de1dbe20e876ea3b7011c02282faa3b333ec0708c9ca3af1c9c8eac1f10a65474e70582bf1b75474609f901ea36746cc2fa91d0a36746cc71151d18be6381a8e7c461099d40a68148532a3771c948dd51cd8e4e1d228e5c1ef0edd47267e38532a38f0e8c25751c58372062a8e1c1f70edd47060eb80f6a37f3ef47b08f088edf1cbc80a8f088e93465429940a180021d243b7409d8d0e133a000c0a1000202728dec3c31d593bfe77f8532a377195c2fd86791017206c40551b9819e0a028dbc7e7101217ea8dac313062227928d9c5f71c1146c613e85eca35f07140e880f6a35b07e40d451ab80920eba8d4c5eb1dad469e0fc80f6a2bb08ac6c54c57885a315a3c7d1030f1d43e62f290f89f8b07c47e2480f8aaa203a21cc563087114be38e852e9eff13bc7bf4831884e20c2849c721212541260f690489ffb07cc7fe502789fe409a810c42b20412a062338a80a21f00bc1cc4f4d8aba3d3286fc4f121bd3e0e14e8f828173145405c4fcd883e3f32800c1f520013ae60a58eb890cf19b4433403f846200fa877c56d22b93e961b090ee88ff11fc7d250c78a1e431a81cc1e9207140de0f590369fcf14347f350238a1e408a784c72f1e11122e245910e905f03444174f238a4e3c8a8d2c1c503a203f28d1c3bb0782379a6fbc3bb1bed468687182351949467e01a8136a12b19b484a51858a1646128c9c65705c51e8612887a0a31b0834851840aa30b110c8ac516187ee03ea8acc17309c925864b0842b08422bba4b0c979083a2582880c03700d5436e1658ca6a0db01441d65063839e071c0d54fff803205248804f999f323ffc210842d15e93ffe7cc8963083e25fa7d4c59b07c93e662158429083a259276bc577075d3ae610a82f89a1708cc11c8dac99c33384641cc8301c6039c6824c83990603946584ce19cbe335e66e80e11a15334609b81aa999f07e406681e0999711bc23a8d7a999333246658ce1077e335a665ccc919a2332c1dd8cce999333246708eb919ad33266688cc89d7333841e38eb89d83381c1de8df899af335c7604ce18786338275ec3b7078237d2670c3c507723b5a66bc3c7077a3af2668ccd719c20edc6684cd787820ed466b4f87a07e0ada7b1c52b01a207827a9c1ef02b13d3e10183910afe3db2433d0db029e11f4261486590ca219c2ac45058a0a31d63ed87c29637147c2918b1a85a70a8c1694c578baa031c3cc87970ea21eec4048fff01dd312e2f18558988f1c2c79b4c458e5e3d8a621c7030e161b8261dc7310d1530ce0fc906286130c2418389e0970b1c9c86b44ad8e4e07c482884ac96770b145d147a7970a2cec3d34a81820a2a02603c04700d52fee30f8648970b2e145e48c3307761e9a5fcd1130a712fde8b08a209793124c8bf4bbda1ae1f2c40c4bab95ce2c3421289709737134c8ac8c06971309447cc4b85876e1e9a5b6c46718d51e9e294852b0f4d2d961d6800d1e5d2d46537841d14a92d36294852b07552cf6294852b16c92bce57184f915e52cd602390d495e30b9c15947ab876e30ea3b5c1a500e518de18885ad82b215967d38382886f10dc51a424f9652107457e4005800a1594127457195e230ca2b2c3e917b62bc45d844398d7618da21bcb2509e22ca2127c005230a41b2003c10d0261001612785390aca00bc59a8bdb0e2e1c1430385ad00561eac5f0800516a2463c62583bb18c1001604981df039a001424d80fd167a318a002c55d005e001c00080050a5230c45fb85710b1a17cc7a787fd1e6a1dac1ea8613087210dc621849d16052cf601583bb0be22d340728b3d231e2fe25a6c5290a4e2d322d6c49122fd1596127856517c216b459ac3f3176116b65788bda8acb093c29c8565177a169c3d58b348acb093c29c84910aca) (ReplayFast.packedGroup 6 0x4bdc98392c51dba264c8f2876f09e227244ed91a51fcd4b16394870b0e063c0c97c87950eb2056c92392c7239646fc27592e9258a1b8431e8c4b0aca2872983c0b7260d4bde8f392bd26224bdc76e531180aa47e409e813f159e09ac137837306764c3a94cd1e725314c1e1aa826ea5334b2c39280b7260e3b740fb8585085214cc3f6879b262209bc1aa9298a62307dc95e92f8a60f4b349658725016e0154983826f06aa4c2c963c565258d4c3e17b930d847a0bea985d1cb0bee4a62984c08b1dd94c1e96692cb016e01540af826f06aa4c1a0afc72525da1614318815f02424b1a983c42923954b2e966805525724b5c9659305a3ce4c0e3978564a6031cac2148fc4a053133c6e845ed8bda15e412043cba0520f2a783c5f51e0d4bfe91a83bb1b714bf638882f725f74acc12045538a9a154c2f652f98e520e0a974c39125d117ee2c287250bf54bde4c987d313cd0b8609f82e0a5eb0a4c54b52f38aee0eca757ceaf0be63ab2978c2e704854bbe96b812125954bb61498aac959f2b3c50687d3158d4bae30f82b4a5d30e4c94392e781a2105296ec70b04be0d3c77651e786264b72782c72923cd3b4e22384c099a73b4c78283c70776334a782cce9077a3b7a6bfcd7f0bee17d47824eed8b3a0972769ccdd1dda0efc76952e599ba3afc1e28eeca5c7054c6b152e183f202cc07b52df8aee0eaa8e0c1c723814b7618892d7a5ae2792964c53d25914b6e959824293530a4c4d452d985262a6a0a2c9d7137a05144e452d7852626d2781c1e903de264c14989889dbb277c14989b099cf3b7478183bf19cd3ae675c880ea4c749bc9314a1586ae0d8c1b28a14a52b071c94a52d584d609bc1b5825ca5a705042d652d1840a09aa967c70b0e06142437252cd816e03ea965ca05052628ca963d2c7145d4b2629f85eca58f0a4c5005299a37e3c2427587951886206c94c52c58c8a310a961c1e906c6480c82a818aa5830d8c1ab8a12a50f152c94352bda57a0a4c95fc36306ca281a95ec36306ca28d2959c7190e161c5c38192b2a577470c59352b9964e0a4c5554081810201fc0f052b7809a0eba95ac2a321114ace2be8222a56304ac4c852af83f246940d552ad83a20d4a955c50709c14a663168676a527071c94941e58242079438e863125313e5631887271f29493e28390f48c67050432a83170c6518be3179298a32b493c32a9194a55313ac25350af840a080c10390aea1530d8c85b42e5a1520b92953c06b006e0ff2952c41d074614cc8519012a547006c1d7520383d2480a950c44f0c55495e27c9256a41f0c4c907529f8a92153c2f6529d82420d8c81bc1e5206e0e0a94dc12303de0d9c27f8f81206f1e543cc87590ec640da94cc13f0cae451a94bc31123853ec639783111f61052e17b82f50296087a22cc72108b149f6390812109fa49f294ac1d701fd05b605a851501f603f48d2816d035600d4878529383ae03f2948c70b08862e94270857707b23daa5b0c31d219a18c45b04fb186c63ec2947c44509814a360f884290e5614cc945c7ed25131e6c86652878aa217b232cc16506ba196222cc1f1025213e422c528588920f642705283807204c2940c515035d49fe101820705e949ee1b4927aa4fb07947e487e50fc61d643b09037a06e056293dc4fd0c623e567ca8fc89f8f169c90d4fb183e204847e384fb1d9e06e47d84c4b8bce312a93cc3110b5b07bc2d64633825218cc8a3521f85fe487a939c4c724e549de1078321241516b609083630b5949d61078321048d49ce2229271898212f40a683aea4df0e541c884bca4db081c1ca86290ab148ee91d8c92a4d700cc0375269859a386a6dec2c51b793f1e0f881231f8e3b3a1dccdf9077237c2933c421018e0512932c205040646e2931cf27098519ee30e864c8cef19ec3768676a4c31b7c32551a1a34208cc871525f81ba078292ec50d09cd3e563f287e310361fd433a86f31f291f3e26187cf0979496e7768ebf076e3b4a87ec4e9039e1312205c12913dd05160a2840a866b1a7419a505fa0be43f28ddc81b0fea46ea8e5c31d239546ee31891ba88170e8c32d840aa4b31e0c171525786ca46fa92ac13f24a71c8480f525186ce47e240bc71d219a0d9431888169cef3a2473f83b71ced457623d84c49fd345747034229846e08a46c7452f83e214bc31786f321251cf62888fe8813f1cf404f5147a28e19d20c8c1210321493e3938532a49b1e043c382e104e60cd2925c14f05f506461b48190a2c7417c8b15249a46a36e41df8c92901710a44055247824204a4511524580aa090a921c1f10a661f8c3b0812123923f140dc80e103153ece7d9820ca483083c120523f83e207b449c523d8e4e29d291dc237246948e640f85f7246b349c91a8e24903f382c68f82c51b751d5e318871d0eae1d743fa881f23771afc3798674901716148dd45fb8bf6202c33d52378092105291ac2c51b8148ae1da8df0a43710a490d47b7885248aa205c7b7081548ce09f9212a4630c1c09f9218a45f3af4703522d83f23d8a7abcf5702b91f4e27e8367237d1f3e0a4845c8f7304fc1d1865b095e1f3c3e987b90ebe3f340da815ca45707c490d4cd1803e05bc66852298f36442275ecebd1bd1489e703823719393e7e27384e102ee3e7a8dbc58503ee46da7e7c72f1f9e3c22912c655095d)) (q (ReplayFast.packedGroup 6 0x51680182d5095a051416a85ed032207b435c8553053a33748f383650a5e3e542778cd719ba1c2c1488edd154a4614407419185aa0644256c3710e161c0c28c892e8323051416a89db0d7206442a989110bda1c2c0f8873d0c060d542978f95159e13ac27786b7230a45644058817086617dc256473d8c621ca45b0916f24ae19544bd8971230a1cf235bc2931295180e2f681f10ba63f1c13742d58c0605142f686b905aa0a44501855306c61ca418b924301ca240a301c29d05a916b627f860285ab05142f686b9140a1ca44a489db1ece1adc49687950f320d8c3bf87630b5a0b544b845ad828a1ae42f689db02423c344ae8fb90aa613ac39484f10b5a25ec0a092910e793c361b68f0d12f6154c278920e9ecf05144a48f670bda276c35c85530ba24c2a7b3c36314653c362e892ce929305142f686b912223c3449692bd12913c3651983691293154c18b927c83cb0c340f24133806a042c0994941929225023dac7b512313c1606380c51519064680181909e07092417582429dbb18c438e81f30626442416c90d69d27017c0ad4a05864e2812481c3170e52240a6bcc29d19ad33761488ab099af0a4454c4191828a06442a94c8392e22b3e1498946920b07dc2994191a00606440a285ed120a02f418b87270126240a482c0bd12092a7e2e68558920b05142f681f103221c9c04989db120928161248241008e4aca481c29d0522240c5014949853a2522482c90505261adc4968799024216b41b18763238924be2e886e48ecf485c0134191828a06443b3891c832302f449781450d72177c0498191028a1ae44b3c5c70c11064654f872103e242ec874819100be1f9c5028f2b0a6124be05e8145125e051435c89db0bbe0d8c8ee8966953f0a445594a7f8e4e4652519c2931245278608a845c93b70c44189891c81d30c5c07449d7806601aa4a0c94112b1256e4ad831d2265256e48e830712b51d260fa872708561d224d4c36506c624c24bfc29110b5205e4bf8817101d25fe39e86551e0925de149884a92930a4453f494185262502074c72700be10ac81081bf01d124464a98293130924164a789230e5a240e09085ad03724b0a405c80f0e7b202c4a445538e7a154a407c291101d205e39381f11e7a195407387488e7b0a7439e480f853a2a7a2a9c55312fd202e14989768f6b0a444d84767852226d239ec29115511ae635c8f0d05222aba35ccf0d130517b62f6829d0526244235bd203125917b648d82911365154e149894c8a2f33749718e848813108446843899906335a199c31313c106060d68491035105be385871121f9057e2e18608828b05142e48609028b4b3403285d313b6169c0af818103f202cc0a283331dae4a7c94385531eee4b5c76e872702de26cc4e491e703ee1dbc952835506ca275c0d681a913ce2e9424285111f5505be96b8edd04ea46da0a2c181016607e40af89db0b4e4b3403283331dae4a1c2a989bf1eee4a7c96b870b0ba61c4476e816f0a3e1c9c4d989bd1392195c064841d03ee1dbc0a2853306aa1f943f081ad10361ed43f8867508121ae41e689e70e7a145c26787ce86673f6c0c0c15f13b6169c2e98edd25ae07dc90d91e70302264a13ac429083e271a0c0c7d30ba2279a0b7cedd25ae202c4d4415fa59a276c2c98181016609d40af8995252607e403380650e321c5c38882f70bda03447b190c9242e05bc40782b682bf09d4966815f0302479c05989db25260ccc11e80b303f2169c03380650e223ed417d8267040e0dc41b5881d1fb63b5c94f9287259213143249197056e3ddc26681ab213e35e4275881716290cce11e80b303f2019c032871912062c9c4828f7725263ed47b1826715f60d5495d4275a59a019419392fa8303276c2e892cd02be479c519872913b6019402a85d30e224af40c091f91e064b1c09e81b925f2472c3ca875925d202dc2e7815b234a491c13a8333261a4bf2199d2f90f221e1c8df84eb0e52081c1508c4b05563d9c1b9826704960ccc509927b071109d60908a1c83031ca4567813f030228bc9288b28830304fc32b851f03e2436490687550eb21e043f887e521ba3f2435b8a35156247e413a81810ecd28ce0af92cd14662c9c02a93048f6f13f482f415f93b61744966929913b6057c97792b903f21edc97685850c623a4c2b486491f224a7a3dbc7b713b54ae6059805525721cac21492cb1f8a0dc408c8129035e145c96c52ef82be02cc0fc92cd13b64a644ca85930e323c449498f771ec617b20afd1e702bd4a664ed92cd00ce019417e823d02be07e4059832725de4bdc1b882671f6a073c0a392991e353ed610281f90e321c4417d8fb502e2413c7b19286a5ef1edc9768585251318c433b928910411ede2d385d30f6d4bbe17e815f016607e4966805525721cac90a8429259604f47e283710232099c8d681711f694b2e39581f1085214cc3f6879b25ed057e4ed92cd00aa174c96585a70ba2057c0fb921aa5974ae49779300a42f1c6438b8111242d4a660d48517026d276e96592cd016e276c0fc9299260f02dc94952f78526433455952cb9fb6276a94cc06704d609bc94c8fb4a58b095c0484fb58e321c5c77693091f6947fe0bc91fea5334a1c968871104d6167412b833b0bda08f41938f2505f54796396838293b702dc96892cd00aa1c44965929923ce) (ReplayFast.packedGroup 6 0xe7c3d892c7078e2d223d8c39f0f5e1f741e38b57073e148428f8503030a165e8898b328b23148428f849508f616443e18b2f16e231b462a8b8b258e06143d787dd0a051646290851f0f5a1f6c2c88b7716de2d7c281807d030e2d9c1308b688b231f6c3d685210a3e4b1c62e92bb170d156e01d8f2e87af165c2ac407d8a4a148403e859107ad00a65f280290ab615ac5ef455b97b2156c1dd83c70be231245da8bbb079e16ac3d7873f0c6a2cba2d5c58d079e1ec42d54c49878e0eec9658bb4979b11ec6244bb58a7a2cdc5da8bcd225a2f1a965c50107ce2f4a964c5250a46147c5758b1b0bbe43fa95bc40f256d00a60148be4a58f149429092c698eb148428f92ca965f14842918613087500a62a285430ab614f4290851d0a462ebc1e183c1076a2d645978c7718a646ac8f18049225612c463784690c2610ec39f87a318ea03441cc8f45005200bc5c98b79259e4b2263ac06b00520e62280c5210a46184c232850118ea10ea280c5210a3e1aec2328500a5af021401352cf810203d44eb52cb8d761402964c02701ea3ce203fc07f010a3cda1e7c5250a4216341e752c780f60f4295dc1850a054ae60878026a3cf14648f343d58b1a0f523e6d2230f9a12ba951c4fd06ce400294cc72b04193f3e0fb8fcea52318e431f8c4aa0170ddc331871a8b7316e4805528f80a64a3a787c6610d19379e78782228773379c1dc528f8afe0eba6c6cd8d1b5136de33484c29a3334641628db68c4b40fc15946218c4a188438d4deb88ca37aa706c4691c191e36151878ca50b186c30c871a98471aa49424c21984630840f0420b8bb2082c13c4cdd8e5a07dc2148cdca50f197c32e8558953f0e1c0df87950eb242b22dec5bd153d16d639a85b50cba18e434645ff8baa109c2ff4fd983e63f6293ec661098e1a2a93dc1f300ba0a5c7eccfd901dd49de14e8f90a44b050491250ad83da42b27d3cfa71f2112ee39584baa4a31cc437050118df2180225dc1f52021014625d80510761493633084c28acb0c442b24d79a41628fc148893a990735e464152439b3636b41178d82a437165c1f2520f8af61c6a906c3ff0ef20fea905c29d052624ca7dbd069050e17ac96f4d81a206009c7df8047050d332e6c08fb7199547c649e829d14e90a261018288a3d707cc78651e983e60e1262bc1f30e5a315c1c24ecd9fb203b2762cecd08ce3b12768c5490c99013602684129b0336047684e678a9a4a8a727c549256d392e2388e4a809b0ec40268f369a77393c733846b1a75479e1b891c58ba21b9a39ec7950f221e0c3c3873d05c546f628986e6940b1c942148a04a36f02f40d751b19c8638f28d4c1f719b9465e38586ff0c15465619482f48f4f1e9c5ed51938e6a18324f4c9e9052627d28aec185031234c285bc391216d36866d68da50776368273dc35b146939de58f8b2909ee28ba724ca6914e613dc4f949f189f627c244ace49112939667378e59076e393a2fec5870bf935be73b8d6f1cf60ed474151338526290279fc59d1e7d43f6332928ea1cb198c93b50138bb2404a7ffc6651ffd4376336920aa18f15fc8f54fa38d5a431a1b7c36f1f45421e8479086a1af01248f850c38af246a2406c80d05f200cc94950bb898a133285bc5770ab1417e008801900dd406e7f48da4a02b004c00d806e9f973ac41e08e969a83012476b4cb5996a0f046a08d809f8f05747dacfa707013c062bb840d2355391e0238e789b033c042358d809a8311a423a8d20904b391c4128d409f570a2c14c8a9881ef033c07b4f67827e05045604e4985160a64554422984523922524c9a30526265a51bca370526292273ece7d1f213cfe2bc91b09e1b39f47ee4e8d96a2107c2148a529cfb3f2c7b34d8f99ee34440c28daa93e313b44f84229845247a26a5ca39052629726a4c5671c4935166a28d4b08d23522647c3f50dc108b61168ca5191e08bc64a422d9cfa08e41168d8e9cfb36141188dd49cf315e410f4e63897613a2728ce5108ea11ac7464e519cfa11b473c4e4999223cfc6c14e479a8211b423a8e4a996b37ac68c846d1be532b672b8cb1077e39b2457ca4d06b227d244aca6f052628f2447c88f05320a2c457488f912a0a4c4474ca9995232b473183c51c9132a665a83c1078e32a265accb507863942655ce47196a32ac1db8ca89c8f43941df83c51c8d3a6e20f8a529d2b327470382311b1532fe74a8cc7197e0f046614e959d360f1c1e28e949d3746f474d4e5b881a3daa3b3c2070ecd278631489e09cab39547868e51076a396a72ace491caa0edc7314e75899e45742664d6f9cee0f041dd8e74940b488c2c2881086130c24502831d1375356e6b784691ab53e4639683869ecf1cb42ff4825904a34da786c3bb0782391a77fc1ef02ad3b76563830713bd337680a8f5e99af07dc397901a970b3d847ea4afb87b21052052c253014a09aa56fc1f703de07a44c84a1195be0d6c1b38a1095bf2b7c1ac8a30959f02dc1fe4ac9899e111c2664aa584a205c41b58350940b0c24564497b95f6430c59349498ad22fea3c6c35d1eba1e3485b492f8f221e1c39e924c92071c9c77f8b84902f1c6438b859d04ba4c2404381e0901f464c39ec1b9066d1ade14e8cdc8c071424370452f85b219da256c06b04850b562e492d083fb08141334191903a2e92020c04103f9)))) (q (q (ReplayFast.packedGroup 6 0x49bc2f185e709b615625a3c029168b15b459bcc39078231da598c7110966130420685aa89b71c2c26d81cf07b2398c20a44db8026177c38c871108c2147c26184c1081a3cbc47b842d108e2cc47b184db016e0fea598c55708c200a40e28fe70c9d2cbe2a4854d074a1d9a534c177004d113e33483df87e2113c2ac83df09c1200e62683bd16a5113e227866524e11d9e625841308320f8c0eb8db70ab116ce61c83c316a516ae0e781d7188e13a22c8c1d1081e13a2259c4bf097a075c388841881f307e407c416f861a16ca099d02d0705023682a8382805300a42c88c7681130f6c2ac40298a4a1484291851f0112023458b8aef005212c420992e70bbe25e42168b1e805304cc2c8802917ca1184637846908da12ca058c413082a1c440eb84c4811b05bc04480290a46147c058808d072a16ac3b38b1d11fe200a3b3c16f01121d9c28685968ecf02340998461224916ae291851f1e6e104c0e884b11fce2c72046c0b102de0224014851f0b561aa41c8808d1e6e1e8c0e888ff0d4a13a2046c0890e1613a4785816f016216ac35483a70a1204cc2c8802917ca147c3b3842d0a1a260447f808c8ecf02240b785df0162142428f850d165116ae28485230a3e143458e40b1826618d45f2408d82ee05ec0e2839108c2009c05880f900aa0e7c0468c3e8b2f104c20a870b20dd142627084e30e1641da0b7c5250a3e2f94099816f0b5511260be900e82df04cc2c8802917ca143423085968267022429285230a3e05bc099844915d62b9457c84430a124552224c5230a3e1124099816f011200a428f87b1098e1d9a3d8c8e111ca2c443d186a51896113c28684e08ecf00a4044813302de147c26792110ece3cdc20981d10722138c3d1850911fd1d9e0999211099e022438592aa826702242c885250a42148c28f8b1715de2c1c20b84c713b22c84099876714d23cdc0a28c0482df2f94290851f0f6205bc58384c70c622c823b3c51f0a42149457780d112f2017c59b416f8f622f94292851f02de2b94263863115ed05be01480890f62147c0b78f37082607441c884b10f46138c361c50711c105be04487b10e1605bc22192aa82df177c3858711005202243d886f70de2147c47088e5161a312c216844f12de05bc2708f0b09d218ac06883a709d628840e2817b02fa0a843b38ad31f4a02c41b0878701f2209c1cf86c30b4e0ff2401c44f18951ec6291851f08932c04291851f011214945758521162e00a42248f3701a225d42168b190a0e41ec8b844498a46147c474852515d6148458b88eb0e16312c22492aa8f47104c79b84b1074a07441f884e88d5305bc20943f18d521ab42ac40898a4a148c28f87a307b22bac3d183d9011216440148be518f6165c2c8846108860fc463745978a4a147c2cb8ae48f4702242c88c7b0f620fbc267846107e231bc258847b0a03314c1da8c3e87e316445f28501165e31fc39f83e907e21e8c61f8b790ace443a099c06302651f7606884188f6302241f7859100522f94290851f098e2c1c2cbcc7b08de11cc259cc3f22262e4a1f7c5210a46147c58b40898a42148c28f8089162e1494291851f07b22baa099c31f1661022604483e70b2230fa046c47508d22e2c0998b4e81130fbc3d88597168a022404683e503a2073c1c9802917ca12cc20c84b5074a200c24887dc9007147c29088ef03a61474583880308ea11a40cb8b8a968b1ec41c9802917ca1494290851d0a3e071c0e481cb11de2bbc1f784b3083212d41d28b45160e11d42348b8b033e200a5a2c51f0f6214841e18591098e27645908b37862e2cc637d81b703821bc479d48038a36040426744b38e22103426243ef8b2212c41da8c5281131ec429285210a3e2bbc1f784b10112077438c841881131ec41f78479096612c41c98be50a42147428f81e1011223bc58384750a3a0ed41e18b83168e043c83043ef87de1ec42c88be5100611a463748038922148428f8b0687df2f942b383ef178e11a4597873f0f463d141cc802f16bd1f762c88be518de2e4c2348b2f0e7e455a3ecc3c316b11ec65f285250a3e14341ec850715ca16ae31a8af88b2f0f7c29285210a3e0f6c577459196de16443d88029091a0e7c1e38b368b2316ac5e983c700522f942c8846108e60e7c2cb459197ca16442f886bb18ea1f7440185348f7b00dc81d45ab8f7a1ec45f28591078217c42af8c3d0a021aec61a85ab185e0f1c5988b448f7b1ef43d88be50b220f0401483bb078e30ac6288b470a022f341cf47bd8f620f0401483bb078e30ac5a3848d073d1ec65f2859107821ec461c87bd18e6140463447bd8f6216440148be5078e2d4c634839f07ce118462c8b2f1e660f3a3d8c3c118721ec45ba87bd07ea31ca3decbe50b220f0461c85f10abe1aec2d583eb18b11ec65f28591078230e42f880290a4a147c1e38b53073e11842408c7318ea1f643de87b108612dde01e84891e5d2dc679b80d100d52dbe1e08bae96cf0eec6154591878216445d74b49878e2d12598c5210a46147c258916507b22c5a3edc03520751ec60728c008b2300a45f285210a3e2f7c1fb83f307d216445ba8c7318b24b1c3d7873f0fba0f1c5a9839f08c2140c597818518d212245c7459180521644230839f17ca1ec423983c70b2d1ec61e38b568b2300a45f28591073e1ec41e38b308f63) (q (ReplayFast.packedGroup 6 0x147c01486fb036e070437883a700aa2c8431685b713b101f6014861d00ea1c0c37f83d90826164479b407580521bdc0db851f00ea19cc25984eb00fa150430d861d0c32076405884d91e1611242d5859109823cdc24787b10bbe28845698b0d06c2041c2fb85f1205d0766014807d00ea1bec29086f10a3e0f642cb8b0680fb12cc33980750052147c28483e303b2123c470807d18960f643d1407d8a3e01d401484b303b2123c284856902762c341ec80290ad215b4275862d0dee06f40db851f0a1e14341fe8a211622024c1b4807c83b32d1c339850907c612cc03a851d0a3e1b0c0ec46a9860e40621f1c39507260e4435441d998962cbc3b383f10ab20f8c79b81dd03b21c6a284c4b300ea136601485210a3e2c1c24c848f166d12ce339807500521bec29086f10a3e14244788b0711de136425983a50b2e1ab45a380888d5b00a4339851f0a42142437886fb00ea2c1c31681b70382124c26389d916420e9c02a85b7862e16ba2cbc63d0c762c8c5908b6113b112ce29080750a3e14245838673005218b437d81b703821bc44338ac50b2e18ec30e8b21096627641818493082216ba2cbc6730a12148403a851f160e165c26c88ef11e200a4625841903ae0f6c2ac866921c236da2cbc0290ada140226cc51f0a42142447788f10ce600a42cb84d90162104c30e8c4a89b3142429080750a3e2c1c014862d0df606dc0e086f109b218ec59089d9062e451c2d7812100aa017c5148c3312f1136628485970a3e148447788f1189613622cbc0290ada21a226cc51f0a12148433983a511de23c40148f3701a225e42168b1f09b215642db813a8a1319cc03a80290a3e0f642848597072a187422183a5096223843ec90790d5a0fc459688698ad20fe23ecc0290bc62cb459b46738ce601d428f85231602148428f8523162e0f64290851f0a462c5c014850908fa121c59b46738a46147c03a8b010a42141c58b44b98c3618748ac407d9fea3e2a03ac07d0cde1184014864b0a42147c2918075162e00a428685210a3e148c58b86a508c20f647cf861d0a1111061b983d9089101f603a85230a3e275403a8b1b0a42147c2918b17005201f4513812909722c7479191411656110225cc5230a3e01d40148b1b00fa289c2908b1709720d7c56c85ad8d62408a25cc6b50a46147c03a8029163604a403e8a270a422c5c23084b90c9e186c81144b98052148c28f856d0ad24b2458c84b918822e546149141034a31c42318c7c897317d42f88c048883148c28f88e911d6148458b851d0d4a4a44805871b158219fc1808b7e80fb048c0bf85230a3e23a44758521162e118437b851d037a06dc378807d163a1a94948807306222cac5bf867f0e3501f63168369088101d603a81dd01a201f425c80290a42147428f88f111de25e45908661085a2c7c2ef92850e3618142b485950ab20e9428083e9082512e6290851f00fa01d4068897908c200a42168b1f0bbe12e426cc5690c0912e60ee851d0052148428f80d112f210b458f85df250a19bc7e9864688230f0c1de8c2a874f2cc43ec8c3e85b30e1c16c867283b31c2425c859080fb01f403a81d11fce077428e8029250a11840ec8647099e2d120ecc07d07b2104c1d2839100ea07447f381dd0a3a00a494280d901a2075c23086f7037a06dc378851f0cc23d6c38d86ad165a076426084d907f6275c2d941d988c20e941c88b2d07b218b425885090a1e16b42ac856907fa275c5088373197d01f603a81d708c200a438885e70bc6104426283950c3a2cb4280407583b23c7403a81d915f612c4014807d081a1424286877480fb0764385807508c22bec258840d09d205dc0bd84490a123c2c2ef85e3074e0e4430880290c5a1bdc0de81b70de2147c28685ad004e2d2488a8b2d007a041c03e83c713be491c59945ad91fe21a444385ad11912d261c8802700521a1c28f84db01760ff42b490b70c3e01f47a58edc96630f045a447cf861a16ba220c4ff088116b627f8361088341cc2d641d983b2110479b87cf08292cb62b68f2f002615623e7c5df0bc600a4290851f11de2c7c85b842d0ada15a4567897888830764308807508c200a4598844109621402308c5e7074a1062280c50107822d9a220c46100ea076426780290a42147c34389d9088210641d28b310622136e61383c1183111062f3840d16622e946b783cf86022b120ecc0750052148428e851f0c3e07648e786871e9627645628301165a309c94283bb081a30720ecc0751e6e177c290851f00fa2c7a083c0290c3a187c30881d880fb00a430e861f0c2207642f883c10bee0f1c26d83cf181e01f408343cf8c3a150423091151e5e0fcc5a7803d16ae119c59941078a42148c6178c3516d6041c2208f33258d01f62908523079e0fdc6178c3517d6041c2208f3300f9136e620911516b50f3e1318c0883b314842918c5f182e31bc08384410f861eb41e7807d258e31fc5f8826316f101d601485250a42148c26d81d90e2217ac3e786110c3e187425984c1081a073c62c8c691826041c22087c30f5a01f41e892c717da01d496e8b748f9f1c442f1846100521f3c59b856d1e5e004c85b41d988c200a428e8f37083207641d28b3716630e4c2b68f2f002602221ebc3930ad20f5a26dc4db1e390766942861d0c32076426044db968e00a4598861d0e22) (ReplayFast.packedGroup 6 0x2dae2e785bf0ab12da614b8984868b17942ac859905090c0e27c830285df0bbc1a24b67a48e04ac4c94b37966e268a5afca23161a1f4c58a4b5b8dfe18aa2e6c57f04060e442e685591e9e18aa5acd04d03f2078407e80a31e4916de2db8d2296af135c28d4b5387da12a25a7c5930b323f5a26dc41709b52b867fb826f04aa0dcc5958c3a94272d3c509836715c12d3e1ac8e7a969314fc8a14b47925a0a445014b458cb605047ab9004937b0bfc4de4b37852e246a487c90f053a268a599c14915a12cc63308ed2965f1c443818690965718e431f855896430c6453a4b1ba3e20a6414b898295ef25c414b8a5c95d7390c7574ad9827e07c432d919d02b928ee5328293147526f618889bc876715ec33083b287bf0f7c2f64ad18cc213020b1c16315812b161458297128d2b0601780e5227129a66c4822b1be11f3e2a787ce94230a641458297129d271e6c2822b1ba9258e399860c927f17840a2408384de020c13448f1846a385a470c1411eae4892434c5df25e520b60678286904f031c7e690a3097520660f584f10419204661d880fa52218fc080480382f649f23ecc66d24951dde3bb8bc48f9f09543f547b186be0a8c84d90e72111136e26d8fc08f47120c30e84d708b91e261078286831f05941b0818e832306447a54781801e00cc7f9477585320a7449f47678932498237dc46f221d1bde35a83728de30af461046d586ea0dca2ffc7990f76109c2ea80c7203a031c21387990f2e1d4440480ed0bfe024c2d383fe8d87414480446bf8a52410a356c443249d19e614e84271e1919d60a7866d1e960bec1078328889705dc22584e2836b3ce409b40f1806a4ae2075c0eb036a03c2339c7250f2a1e5c40d88090c23404433c45f5853233722dbce1508e6386a2d9c32905f116be1ac8fdf02ca1e222d5c6f3066d165e1628db08b2314f42a4864e83830d7c0e04523852a175c39584bb085e2042290ce511a8914764f08ba48a1b056c0f7905c84db0814136450987f6486c20145018ac23522144c2050511136e7a0874089b3198c17b44b3a09a06a2227c5db0c0d112600f800f026110fe6bb8ecb08d63bea208c1ef03e624621f7d15d19e6061c68143e381fa3e620ffc1ff00f21ce21efc30112810e9e1e28bda870b1c8c1898f810f2a46ec3c943038e42458a16cc64118750796082846d03b3184c21f41c7934604844fa41c186060a8c32b869d038220648f041c18f021e1c40741bda18e036c94741b789763d8493b417b8c8618ec2ac40b986f217a438d40898bb6183203ec17b14d101d601992d680530224291851f0a4a01d457580290c5a1bec0db81c10de24a3c05c8b3700fa131c4e38af7074e01542d782fd061a437455c407d81722cdc014807d0d06133a03ec075011202e428f8525074e46ac2a48d410a462bac59b84b5096201f42908aef005214740de86470d4a143438d81d3026906f604480750172147c2928b37251e148c57580290d0e437426d89c706022ae205cc07d01723cbc1cf803b01f601d4044807d01723cbc00683af0a923b5c0148f9903b245c205cc51f00ea149403e88d311a2148c575852115de00a4249849908860e741ef90870cd2073c859408980fa149428f807511a623442918aeb0a422bbc0148089166e200c1cf90ef0932113c86940898a3e01d4292852315d600a431686fb036e070437889c701122bdc267849310ce10443e78ab88113147c03a85250112286c03e852315d600a42638ae50a02048c88a8f2f007a2e0c1de8b32811301d429285210a3e2bbc28780750a4a148428f8aef02e623442918aeb005202e40448493073a421a044c02900ea1494290851f15de148c57588d111a601f405c81c709723e8c2ac866902e61bdc0de81b70de23cbc01e8f291f32176c0ec8f5b15a2022430241c782e60fac01d84e308863cba05cc0bd005201d429285210a3e2bbc03e852315d6100c05c8ad10d62461425c85d10c9d02e6291851f0a4a01d457588d10052148457784b900fa234c7d185590cd2169c0b986f7037a06dc3788089017243dc4b181c70ba22be20e3c0290c5a1bdc0db86f106b61afc5b4882d01ca1e6c1c240b9897205cc36e819d0c92193c05c84c7210d02262d3862d035e418c1aa86dd138e2be435f8827105a1e1c3cd833707060a8417e830705ee2ae203ec0290ada14f403a850123560e9a03ac1c7168e01d4044807d005241f436a85070c9d076639a87330c8d071e044807500521a0c83e86d50ee9022628f85210112071c18b89d8838f022403a85210a3e07640f28b230e66071c58f41e581120b64410879b036e44220ecc08905b201d429081b70a3e07940ec8b1e83cb1ccc0f28b2285b300a431686fb0de219d20f2d22910410766044866f00ea00a42f785850e6e1b4c63f41c7805218b437d81b70de217c42fa82d8811301d41f7807d0e0600a4290851f11e223bc59086830e6a2c7c5a3842d12f2034430880891e6d02c6360902b25f101f603e80290c3a155c2aa854100ea1c1c38187010a42148c28f8b17016213047a081cf038e075c0a48ac513b23cdc1ee8f2703b20f8c31e863b01722c8c59081e514510f8e290851d0a3e2c1c6348b53073e418461c846b171d0766290851f00aa017c2d9897907d64702058c07d00ea00a434180b1020f124c26740b18a42))) (q (q (ReplayFast.packedGroup 6 0x53e03890690e8203241a48f7b0cea0d240a786871ef601240378037006a096e40f923507822e0a0a7c3491ef64a3c0248391231e032410181bd20d2430c3a08f9b02ba49ac0378037006a053c2bf825b06f2130407e8f3703f20ca4570881105de2d4c5ab9239204d12a62548d2b0586344a254c2c1059a37121a4c0c920d2430c3a0815d029e3d2c1a484c11ff220721a4d0c3037a4a3c8348741029e03241bc84a91ec63cdc0fc81e31e9601241c8918f1f360574935806f006e00d482f857f04b612c41a48ff923023e1c1b98a150e6e09bc26385a707da3f8c81384df0bee378a26fceab101a27c472443499e96080c1a484cf09be0aac1a38fad13ca1c6a26fd1810a26129a254c04924d646921a2d08d1dae0a1a12dc0c906f2463c1c887f104064a3c2bf874102ba096c1a28811065223821a2c3450fe241a43a0814f02ba096c260928f00e20124935806f006e417c0648f9b218615fc0de80fd03f23cdc7f184030f46146c2b790fd1f590d163f8928f218606f418d834505320e4406487f1040606f42bf90690e82053c0ae825b09820bbc038804924d601bc01b803520be463c02a83a10952137c29085b7139e2c34589872711e114868c780c90fe21d040ae8071009249ac82f806f006a00dc12d8299068a137c1c88203037a15fc834814f09820bbc3478f7b103d137e9478f9b1fb60e4410181bd0afe41a43a0814f09820bbc25490c306f2469479b84df0dfe1cdc3478f7b04c20d3c5098fca89bf1c6c26f8620868b0a641c880c90fe2080c0de857f20d21d040a7815d04b61304177804900de00dc01a90c306f2463c61d8345095216dc58985891c2d0d1636c86cf0e350c6e1f68f3685df18742b4834484b70a643f881bd00e2012493580fd0722463c06487f1037a4a3c2bf90c30e820574834814f00e20124935806f006a00dc258831b098e096c82f820306f207e41778f4b0692460429082351a4e0b2c71245218a4228dc58643498e62203c78742ef81921fc49478f9b218606f40388f370b460e448c7857f0e820574834814f009249ac0378035006e12c418d84c704b607e4101837905fa3dec34382ef020217348ef42ef86e609bc1f687d284b73e6c1bc825b1476078417783491f1e136251dc1f91e6e28ec26c82fd0d0e1a2438d8f5b0d4e146c3e9ceef1f421f4a51dc20305ce0cec15583470ab21c6c39886830ade0fb47778a37046a332c67e8de31c3a06245114a378a421f4e58a87d31445279632284a70db215ba18dc7f120d21d04064831b0ce923c60f889c686371fc43a082e7009201bc01b831b13ca2c846ea8dc90782373218dc7f10e820b9c18d85891ba923864788dd08fe303240248781a11a3b5c14380cf00e1032606480708c43188422e4745a26a10022e0c3132385089e1b585c082c3057417c40c98192089c8638055170e05843a29165065243743c085c9149228ec8678a368f031724547474582c217240648227170e28ec52481611fb627a418e85d10f0105860648227170e0124037803724d609bc1aa8609149228ec18e91f3080505762bd866d22550326024905f21a249ac11390c700aa0e845c78b8711c245941d783290a9243745258a711342294c523872903de149406485d90cae04fc0ae90190eaa0d543a287f12292058434a920891c3225453889a1063a07bc7ed896711c227cc5398a6306ce0ca48fc90dd027e291a5c7ca3d170f089c863832908bd2d460bc92c494d31cac2c283ca94c33afc77884751ac529660f584f11f6528ee8998a74938f16241e5480d94b2296a3e6c57b0cc244aa2dec5a10686097222fd1fb138d0ece02490d4844f2e3c1d980d100922d447ce918f00de49ac82f803701fa072c11386870d121a042de84c7076215dc79b871b0a920f6422f84a70a260fb43a7826b068609ba2decb51044e1a1c024806f006e3e7486384c909622e541d98b51009249ac26483a50d021a2417e80d101fa072c7ed889500de405482f90c7231e27a419187d90f9a178c2de87818fa629822dec0370b7a0aac2e887808b7b0e442de91df216d1f3638d903f1725089e1d98fdb00922b7c44a806f006e2d4486382270f9a12c42638a688f9b2924863804900aa0e841d88a3b0af605044068a37168a196c8fa84290f9929a6863804900de00dc11383b301a249ac07e81cb1fb6225480a8b511f3a463c1c884c917c60e9486e8baf170e203c34642279fd229a44e383c1044d2ebe3418731170e2e567f48cb51f552e1e02a8a49146e2e1c09f830724290ece0248b51218e463c02a83b322ca0ebc76b854924d62e54344880d112a2a3c80d8baf14912e5682f8055112a2a3c80d8a49172a20345d7d231146d2e5652482fd243204fc51b900b17270c8c3ec82b7068e0cfc1334b5196a22e3e39a860d1717177c6a04b839a3237ca5a8c049170601bc01b81f901ea431c1c88b51171616fc1ed8ace971701bc44a805517161e04137836d1b1a29244f48a610e4215925c5d015112a380c2e785d108524a1c6c68b8793d229843e982fd101a47d25c1c0b701fa03445a8ce03151f225420e8429151e0a2c5a8488d91260a4c4464b7f8646460417d4a6194860a4c53b45938b26165438d4a5994c23dfc52c4b7990720a4444640818102497a181c6350605243e14c890e96eb15a45b7c61d0c9d) (ReplayFast.packedGroup 6 0x1e543bf854b0c86227c2aa82ce8c87081c102836d1f5d1556151889d040e080c3ec88a306c607a4456872d0aa20e0c3ca875911b621622a5c2d31162152c43b83670c421e643c887630f0e18ec452817d113e0dcc7d28555058a379231dc16709ee21e442c455586ce07a40b2818b012607f22a5c54b0aa30c4442c454b8a961e643f488ad0e5a154441d90e9115115464588555113e0d6c7ed88a11152477442c454b8c4222c2171c0bd03f90b4e456854b115222c41b285450aae193c324862d040e008c101855110ee155444f869d0c421e543c987590efe1e0c3fa8f8b09d613bc45280bd10b20c44169889d0fb20bd433188a306422dfc46d811920c50b4e42c8311027e0a8c16992b505c60464451865320c6131c8594621a19a21622aac207040a0dac407455191624a8c41d8551113e05f445284291ef1154605b817f06560dcc0fe454b915a154443b854306da1b7444f81650a961cb442c85550b57024c968455583d204840c587610f26432a2a8c3710a85152e103820506aa3ebc1ab889e8a870814252c5d104d111a60f6805d02a9106e2d582e2860b048442c417d82fa0c121f7c6c70dd61b121dcc4b120d10e56263924c872719f4341871a87231c44381868a80db00dc036438f89ea13fc27d8b2286ff0fbc72043499a123aac0c28d50860b081c10286b106a50a6e5088d78851f0d941b18a24846b2bdc14e8299126d02c64878b36804b005431d864321f1007602f8fd8802b0c1414d8015083e10b443088f11069005614d828f004a106c058919f06920dfc095828f060a08d400e838f002a0e54035885303f23fbc059885b234a0a4c8d681ab1c722b6c41240b188360a6c18282350162155400e85430aa2152c00a839107261ba4435886500d61cac973886103ee470c2e6836310b63fbc429434990c60a6e14d834911ca0ee400a8025051e0a6c1a4813708d10ee618288890f010d261828349085a2224424434981621ba44758305046a007400a839107260ee420d806f00d64b9c46983a30f720d2473f429b860a08d4058801d002a1cac21481f10a661f943ac83b908360a6c0ad90d923a201bc03586e90232048409e81410162155401288b71106198c0fc80b3261e089c15b43b9871e0e441dc446982520dfe11a80b1071e0e546b08d470d0e11a21a4c32111750a6e182872b046a407c7e2812905350c161a4837f046a400c45f8305109a41243ac87e521d623e2182d00307220e4c9738349016207bc1bf88bf027e0e5447c872f060a188436180550cc24a54262418183f206021a4c86b07220d24437882f10c20dfc42e8555004a0ad411a841d0ede487c1b2835710a621d41b7885e86930e3c1c886d910de32ac41a834912fd106e1c7839119910dfe058837f07220c8400a801d00de0e3c66443cb8e5e46a2182c23507220e4c182921886ff08d41c783911add0df62e48268860b4b9c3104235911e08d4188830506fa0a74437437d862220d2182c30506930d2405843058622216c11a8311052220d211ac4a508360dfc1be83110aaa150c2a8854b07220e5442b886110d608d41198305083a0f2c42e83a311e51b0e46b88bf11f21b0c47644a586fe0df418885550a8615442a58391072a129417f885b10ba0a4c5d2886f10ca20bc43085cd10d523ce5d28864894b0c4417e80b10aaa009417f885d041e129417a43498e6a0d22460c7350d1922261c88393083e10a497388d290e32e1487547498cc60be23a0c7211f9105be392858502dd19660f584fb1d9e19643f140b18162133c14744699ad611a46aa430b8b120c2c3a446f383e24722058c0b1071e0e4c28985d107f119d60a284128c43107421488d68a1707dc189890281ef07e405980f6816302c4485828f10ea133418b8391072a2e9446089011ad21884214890889bf0d941898f0881633c442aa85430c9202c443887230a1502c62aa85430c9202c426f886a81630d94318871d071e0e4c5b089e503de1bcc3a083850162169c275867489bf0d941c7839303ee46fc1c284eb09bd142e86687990fd22794444850b11fa23cc2778fbc93cb00941c78015072a05fc94e81312551236e0a08f528f13033c3c4488f871e0e4472a4621883a188446d45cd8bb24a9220dc391083620bc447450b8a161732478c39107264b9a3a0c391072a195432b87408f1749643c546798baa19e2470c4131f3123763918fd8916b0e8c809487986ce42ac82a90cc9023075438d42f58cc60bd2407c17106950ed674f83b71d610a3e147838f0722203c1da925a901f0a3c1c8838f1dbe0f0492d4575a4b60ed41e08ede851f0e3c6f64143828610bc14744a5856e094483544a1894a1b7c25040418aea0102406c68d0fe31c2437147d388be490a310c3910726188232cc7610cb11e8e38882828f0300741c78015072201ac66446e9898e1ba23a0c879174a220a374c66124dd1a4e39a8692883717ac1c8839301b6106a36cc01d002a01aa367cefd08d635ea33ac0bd080118862ef84128b9b05cc84745b783ee0d6c7bf429b87220e5409f81410535148606d86e889bf169c1fc429b916a2e9446e41bda30220740898134829f1d0484640c9829e2e2c30680c9029e1fc40de8b8b1fee0124038926b053606f47c9873306e50d262e48692829f0324024814f0f010bbe35282d908b9)) (q (ReplayFast.packedGroup 6 0xa34464888702fa190c0f388ef11fe1a6c148850b051240bc2d380ec851b0a3416d8355017e0a443978fd11faa3ff427584fd09e213ec3cc80930f760b8c46188cd118e231482087330b8e1a9430183cd0802121c27042e382fa190c47a428d85b60d5405f887b087205f4445828905223f4213cc1c3041620dc423883f02fa2114278816705b60d5432188510e5e3f3c7bc82cb14b1070e16d8355051a14c410581c3230e0b6a0e1c1c31162171c05f82db06aa1cbc2d58ffc83870a3410588b105b60d54103820311a2221c0f381c311fe171c07688b9065a0b8c13c432d8406081c05f81e701da22e43ec84ac81db02fc06282db06aa0bfc1c087990ea216ac07641c3851a2344105888702ca02fc2ec852505b60d54197850b0e461e440e19106851b0cb41b7828c865b082c458832d12ce2142196c32b0dee0b6a105c32d05b60d54105853199ae211a105c2db041622dc1b888fe8417082c45b850b85b60d5405f82070406234445c87230fb247a4256c8e90f321eec45a420b85b60d5405f88b711a21c8c8f487990f221d447b9853104160154448820304850cb600d820300260cb4256828c865b0b6c05f82070406211c145836b06e220e441f88510d3a22ec41e87d9065a210c42786310a1522ee16d8355017e0bfc151892f1e1122de16d88b386aa335a458c8f705b60d5428f8cd6915b0a2c5bc428d817e09c41468b78803b0c4400e48a38a1e05cc45148a9909a06aa452c86f0355228e0fc8f20914337941628db4913f0364013489da18e105c947488f885e07d47aa488d8e221c0c346488986e206ba442c03d021e122409b48838aee483a00ac01516b121f600a8b2a90f300545b54877802a42423e7c0150f9d200e00a880281e30054078417b802a05ea43ac015165901d600a807487e300541f8444f802a113a03ec01500f912ce00a84b2811300540444873802a3602056c015015921be00a904c8b6b00542da486d802a4a1a435c015202d219600a92908b7300542dc4863802a413a430c01523fd217e00a8f7690bb0054625416d802a05b242dc01521f51e3e00a878e90b300548784857802a43e2429c0152189179600a85e4909b005483045db802a176a3f5c0150fd5040600a8100909700547b64849802a3c9241dc0151e4d194600a8650804f00540134559802a156220dc7950f221e0c3c3841a906b469404848318a6a34a429a87df19fd14d635d85348fab09f413545978b2e366221cc2db0c860dc443d41a78faa069c21c482f9d823292412c36b0261208e1fd84e108f64832408c1ef1f8d150e2a183fc901f074c40846c783d61b1a32bc29d18ad0c1639183048617195c18543318662223218dc0d10635180e3528602836f07dc0db420b851a082a3dcc29924151b1639486c48d87155c36146798cba19e23dbc4c716611e0639789048df71a9492e45678ace1bea208c1f708211dbe0f992768dfb141c611402980522f02374c01504e202fc7df46d983d63eca363c7210f6d1b1618e92d28d87199c75c46798a9249ca31dc311253918868d18ebc8bff0c748fc455583d242a22a1c4030a1e0f9228fc0bf052225dc05f451181a23cda252c51121ed0dbe00d8203002612b2198c28b017d0b8e1c0872905fa0bd447d42db8a860b8a144c28905b6221216fc4f7215509e67ea91e9108d070e3c88f730f3203140f9827905be070a197c72323d240e441b42e38046004c19882e311160d8c098887302420cba198c365040a02fc1018d9d1b2209cc6c3432f817e080c1028d311a5e09cc696432d840e080c19082f485bb05cc28790f685b713bc443428989fa13dc477426d812618820fec2030451062e69482bd1b8502fe0c582dd017e49942aa832f084a1b0c42540bf85ba062c05f820704060814932910305021c4438581d1215e0d4c41e81fd05fe470a0fec35505c619e205fc2dd03ea037c28f818b04da080c102872f03fa0cc414e832d0c763f54144910305021c442e980bf215e0b6c459432d83160b740fe8331053a081c1028e33065a38b2198c2050d860cc41aa835b094a241a198d1030e2242bc45e91c3060e21b20fec18b05ba07f41038203040a440c41182810e164ab4465432f84da080c102882311a907f639781f504da081c14e81fd1fa23f5414488c302fa233c27884ef10fa0dbc46c428989d60a742ff41fd84da08141aa8289118607f413480930b4e20c216ec18b04da234436188f70baa14941038203040a49948818281108e1554388870b017e074485783531172232416dc2070406081414e872d03e638cc7168e29065e0cc416d82dd0df91b0e1018205104515560c5826d0d86155442346c3831609b4217842711a11ac66dd8dcd057a347a33cc83f06b220da31dd0011fa2155621188408aa313f47e84289840e08141a5834d03a21c2c144437d83e619e2182c35b23d10b4e18c927a84db036c2f5828883170814169837d05a6172496885551162024c13688770c86227c0b2835503d215443cc8763060a062a2a8c55106aa3c24454455584da1ad42aa46218b4e4b422aac8b110ee0dcc31d817d11490b563b08793070109b645482d305aa02f42e4826c85ab1cbc16a883b06e222c4310854b8f321fa487442d585a602cc16a42d385a6152c2aa91e710ed1556182836303d222b439685510706) (ReplayFast.packedGroup 6 0x3eb42cc83fc809f013c02581e08b5704543148ba881db184c07645938982052409b458f8b1e164c6b9846f1aad164e23184651abd163e6ad8d7c8afb431c89783211e9506ce0f483110365155613e8eec8a731c442bd8511075d14ae52884ef14ad001600288828a5300144544393800a0e4a293c0050c49020600280808a4b00142c94015800a00520dac005036902e600280b8893700147c34457800a4a1221ac0051bcd0f8e002900a87ab001466743a7800a40fa1acc00521790cbe00290c8864b00144264301800a20ca16ac0050af904060028100849f00143074231800a3ce2117c0050e35078600281e083bf0bf468591a1192105b60fc816c811b07a41ac808d1f71064e0f4836305aa1552004c0050326183a001c0090006026a0edc3671f9d059e0b38a58800b00145ed83bb178500165ae800517aa14a42958bb7231e2f6c59c83c517622d34246853d16c9075624d876a839b12648884069801a4202020c2ff12250016034800503b6093a002c005064a163a002c005039a0c0403481d5092607345ed87a7045e001429c815308c22ec422b879f0eda01045db918f1671075600283d5086a2d0c5ed41cd87aa073460d8bdb078a2d041db81d4839b0f5403487050a521c4c292849322ed00160ef81cd07aa2ce45d38bb104622f9c1f18b6305960012118d115179d077e5ed81cd0fe507568c78c1e839b073429c81d50a5213345e741db892e2f3a0eac3d500d21c1438991450d1907361ea80690e0a1c4c08c8231065e07345fa868c839b0464118832f1efa07340ed83d503be14a40ea84cd0de23052197c0690b1e0e9c61b849318d508c602a83d502322f6c03487050e2610cc2c787a70462149c269832f0b561a441e28493176116ae5ed8529099a45ec1df8c4e865f01a41d38c3109260cba293c3d50f4e08242938247133d163e1ea806909d61c1429487130d1a133425145719e6a1f045cd453184de09ac12c83728a4b0f540ea81df03b60734610443583be076c0e681d50869147e01a813087ab093c2948bcf0d0e13320ecc3d500120762285c58f1ea10c967be832487c72f9c5ed84eb0e2e1c3438285270a560fdc5e186e10c0a2f847cc86bb0be202d421b424f80d213ac5f3824f07c62d8c0028119058a129c7be8ba287c745cc5ed8be7049e14ac2858570849f2f6c275870d0e0a149c8b983e307ee1b84127851f18ca17cc35d8b29164a02f42788a348a3f14ac285424f8a562ffc60585f10d76093a1f1d17303be073429583e31785142e05b8f9889eb24c449484ef1255115e2b08031073101a68bf8c7917b601a43d5918f189d10d66108b5502a62e42034c4350a7245fc28f84f508ae01a438b89630a16318a28fc4f500d22632285c52b0242491c5108423142d082e1058ae4886b1ecc21a44f5886a142c2b684f508ce2fe2285cbef09eb10d48b4806909ea30dc2388073171913d621a91690ada13d48898b8c89eb10d48b48bc916d910d6382870d09d6115c21a86e088af01a427a8457231113d6293838f09ea13b42798a3089eb149c1c78a2d09f228a221ac0690a4e142c21a85250a3e13d4298838f09f6171458f45318a4e107451444f589da13cc27a8a310b8a28ba28fc51f09ea149c2958a1909f62bba292c50b086a149c295852509ea13ec20f8aee8a4b142c21a8069083e147e293852b143613b450c44358a3e31848b38c6708e610d228fc46518cd142e03484570ba2462222bc0690a4e115c50f8a2088af149c27e84f7160d10d65c88b9708ca11bc5c68457170101a603484eb039a07548be40698a3e0dc48b3851f03460464292806909e6142c21a800516e501a6285851f06aa13ac0e681d5017a0dc40d5852716461c8c08c85270a522c5c4ec81ef00d1142e28f83710a4a13b427c851f06aa149c28591c306222772285c1df1f26142a292c51f06aa13ac0e681d50a4a02f40d581190a4e2c1c39781f70a522bfc03489ca8a4b147c1aa84eb039a075429285310b5602f40d585b90622274a2dcc529160a046478487950eb2236c4e945ab86e2147a298c3711621149628f835509d614a40e681d509de2c0405e90a103562b4c29287b1157a14c410481190b56001459e45ab8a522c0429583a315c914c60ed871305f60a847ae87870f2243344e645258622273228fc4eb039a075405e81ac886b14a42938b1d164610d4588450b8a56142c27684ef15d210944b9450b8a4e14ac256842515e512b64b684f912f910e62138ae48813196c17f82a30e7a0e0a1b7c2931e190cbe62d84d318d50cb60a086f2864b2df459d8be685c7197c32e87110b7243fa16fc5130c82394a146c63509fe1b020afc317251102260af808884f31c84810426d8b76172c436420b884a109c58641e7848201c2076c10508d610f2009c0ed0026177c306820b06de081c101870104da46540f3426d817e09c4456420b80261cd407685df0c16172400941fd8d4a47b20e1c747224101a60a086368037059c16f40138386006c101801306de20e4034822883cf0c945258d9a8387147c00d801300d6080c64881fd00be090c42a417d87b20ffa076c17d01da10ac076840902fb03b4420841d108d03b6076817d017e0b6c1aa829319ad05f642380ed017e031414a85d705b60d548f5826d1ff503b616d8355017e22c410581c304f2))))) (q (q (q (ReplayFast.packedGroup 6 0x20b4525886d11852bfe3668a8095ef3fbc498c25106e5230e1c889311185287659a8ae0933700d450e8006921f26f44cd8423121d2bce31f81008d4301c456480c925ce2b847019003065225ec18986a095c32b24568c0c90ae92b2656283b311e52b1647b8e5e902f105420990c10392075c40b4abb93e60ada532c75908d129562d0859d110528fe4f991808b2f165c688428586ee0a120c1ceab1a1a060c6b2414f829e4302145c28b053227a22e6ca6514aa29bc2e68a3e8b73151c29f85b894b338e471d83bb1c6d1396385847b07361394315885d230521868df8861053229645af4a8f845e20b42de40319f56352a017c02f006105c60b8808a95031c2437f868a94af1c4452b4a698e221c2c315885c89af0ff426b8402948b22543978fc51491266e4cd83071489298e2b5839e943b07e4192458d943a163451743318c5e0cc252cca2f13be4a6c5944a578e1618aa529c205022a0ae412b8026887310bc21c4a5190ba1062525c5e5050d0a2e4f4828b140514ae211852b237d20d647291be8d430ecc7408e8e851b0da414640258c5e0092065c0cb10690c3638e830c85df1a8417744b385b612ca2e3c42b0b8d21de88188768f9f14fc3e748578c5e215a3f5c62f0fd50cfe313833e905307ac41447b782921eda317d26500250b5610482d4861b0c3431742ef8e120bba31bc1ef0c6d291e14e91ea947710a45344315862a47da51bc46116cd218e1038862852f0a5c1e54a3588260372516cac5145916e62a785b8945b24dc1488a3894570ff41f28a1f8a0e100a4bbc61f12ed27c61b289f094330b0c6df48f185ee49fc42442f391e2080c1794a13804e216441a4a1184d627cc12e48b588ce22d476349f384d60cec13749f186c628c2435d27f10d512861b6881d09412746189831113a127b612b835293cb0db412e49dd822607824e9d10b208a3d224e3c2db10b1267e71d83c11c6904ce0f78365026526361588fff0565218653989a114b64a6c4f941338e4604ca399c86101151b1e588835b15a5177641d84c08117022c12e44759cd211d4761858e8b6b1ccc30686090bba22342da86dd05b519a6334822e8a5f18c429784de86c30d84363438583de0d941c2497fa42e0ac24bbc61d022d0cfe19f82b292bf08dc650480f82e6203a46ac3bb19b5203e0e9880f02e22352498c61f05f524be6628eb1078e3aa2494c4cd0cda39d216acb9905a921be1df8c9c86a349f4263848715a10d3616d81ad035e00d4437407d80fa138a0e7c1cf012221220bac35102ea190c1a64913827e1162474c3d511d1243e4d08307148d077e0ef90e28c8f115c3234575a4b615d475d83bb1d9100c60188cf091d70524475445588aa04d2485cd2708ce3872276c4ed1459242634691150d21241e249864a920b0f1c64d490387760ef4652490199c6240477183c719b124061dd83bd19d923fe4238f2e8c2b185470548fd930e27cc8ee89ec91f70c4c4d248f99c2e08e465048f79cda0f0472648f59b6e088a479ce6d1cae0eec72f48f18cce0bda477c66705f523b67a5912e91d7111c25f46af825204ac4c446ab86a61aac35748e98196214a472c43709fa13bc51548d98d560d4a2d2c7090b4902b67ed91aa8147028c05645a58b4a199a46bc9df024228ba46ac5250d651886310922f245637e22c0c5810ab1234e22b90b091a33d2c83448cf87ba3cda466d24716ce273a465c4f7163d1b6e0fc81aa8da31b4436d42858cce08ba110c37905060a14025822091930b7c16c48c7a3fa3762462c05f1275230e1918b2e917f1cc41f148bb807a3cc245bc27b05f5088616a822085db0bb411748b588e2163a23ac58f08ea39a22cac5950d561562334c6bf0cd21562458cd231b7a386a456c4cf1e1e1322181c1f1060512b625684ed09de25ca357c6af0ab122a64af842312dd0fc61f892a089af135c8c148a189921cc478746db8db608ba448d0c12305222e00283ae910f32ec74483bf1cfd199e33586670ab1220e33f8685045d21ee416907f050d21562cc855882a30d640ce819502a12146193884f8d021a24117484d9e961332043c08701b9211e24683fe908b194442c809090872b2485d48419082331c4218cc29083210475183bd1d592106420884387760f1c6604841877e3a7241fc20917320e9c17885250ab120f639886e29073131c83448378e121bfc3464833a43a20cc64c83c71be120ce1e083c319491fce228851a8fdf012494783448f770fac79b415182a207823d9c86d02011eae22b85588f4f01ac39e8f988f030b2c6f2476d85aa088a3b5c10d004d1cf602192368e3715b42438b6e8e2f1c5c094812b12191c5e48a8121124d1c4e42586e08e1b0b2c6d847058a9e0aca37bc83b09891bce03e84e48de3072c0ee80fc8cb710a432d40ab81560ffc047826a8dab0fc4270469b808a4c1c035465b883a2aea1a0c26b068209ba2cfc59f15fa10a457c4643874e0ad22cfc41f083a2ca22c6c41f143514ee2cf83e489cf0fc4273438b8c262a020ecc5630b1a0e2c26986130fde14ec3d6873f03b10f8603e83e1012105e60bc80268c4b08bc37086d48c1f33e46e981851a2918160bc8175004d176621487808b9710ac1e545c78e4e07d403089c68b8b228468b45bb8b7610a420f89390fba294a2ddca6f127610743ee8a548b73) (q (ReplayFast.packedGroup 6 0x3e6c94787eb1c9e0a024a4c949112127062a985ed065a202a448cb4911de0c9a3d1c7a3112125b61048b988b6f090c190843486fb25cc1be85b7161a0a744b745b7a3de16da1becae312da0df458445b7938216dc4e546ab8426084443c82af0f1d05e619382e7042a085c1b985cf10f21aac157817886a72a041a94a47871e13b44958a47145d2bbe9138da491231fac14081d711221ba227bc4fd09ee2c7c577837d12f12bf621584291275227e06a889e94e7012c20c419f94e637720cbc19f032e0782574c00f223d2b86511892706fa285a56bc84905f52b4615984a892e72c54574837d12e511be568846f1bd637ca568ce211c1a37ba518c36506ae2b5a334c7010cd1138e0b984e2945328c42798a2895931a9c29346698e121c443344a1994323782237c46f08c6384a539cae11c15286650c8e2093c71c2438887150cd127764ee8ddc8f6326ec4ea89e313861ec44ec49dd9c160b3468f4239847238724d4c72f02cd222e4f8842b1351182e20189dd07f904ee09d860a8cbf132444584c481bb006406e858e8a77197c29d4a598d9a0e4a525c36514e516861d284c8868f0d1c2d04a498922146a522d1c3127104ee09d8fa892b7256c2158308839f075c0e7433386220cca50ec63d0c8a15624f4c2f50b75278612c8558846708cc64e45bb861e16ea4eec3d90a3516862d086b285f34a3c17c43ab9e2e367217cd0dd075641b42bd82f88a7719841d843c3a5ca0f0c67483c119990f0e1e383c31d910216042853a93931bbc4f0499983de3e422ddc3110b7525a627b897891f323e46e84931857e366247fc85d082523de538842f127922d67c883870e522c9a276c38f09f213b2407c19313b11dce6ac8d6d08c635d226ec40307fa137429d41a183420ec2346c3630b19108e34684231302109c57c4423884610bc4b4424d8ee6093230acb51004d171630a8dba895312a42e241a9901e06a238fc72b0e3e2c420d0c74f000906660d0819903c101be03880b700dd22562f88e708e9317c469f44db89b6431a2d2c7110b491c3629e8fc289370adc94f849a8d1b2614594842515f9117622e8d108b1f04444ee432597960c9223ac4750b1e11cc45a45bb85fe266222fc26b126209ba198cd3308c634da145ce4d1a7211c47354161856a165a037c07125264694378845f0d1a16ec01b81610662400c02a83e700de445450e916d0db63fa4135826f05160f564168c4315ed0a2e14588f7112901be2dd807125264694378845f0d1a00dc0b090030e1a01bc1ea80691afe071c6b1470d806e45b47f4468d8b760fa419845cd8e621a322ddcaff08bf36940b0c45f0e1a05840389293076627243a4445f80e24a4c8d286f10b9a058401b83b30e1a0cc4801805507d20f9c0558a1d22da117c2dd45cd82c20ecc38680710b9a23fc4e4c7dd0d42243e3888703121123fe2e68071252605843868749806e400c8b687488b9b05841d9870d14b10f5e2e68d9a82c31c34801805500e21bc48d2929302c203241eb8f6321821f740fc88950516391c22f88f791ee292247dc5d104d609bc1b6913491ef1cbc2b243d7a0061f4c0b080c90e1a35ba0b0c0710de24a4c8d2890f1ec607e447b870d066223fc3509015143a395478083d902c213241d285cd0d06115c1ed88fd07ae100a0b0c04920be1a8426383b120d215240b088fb056a24de15e8d98921f01c4949870d200623fc72a928f0e931d2435048ff8e1a267a47ec17b10fa146a3e9c31104e9135e26b826a8e931f4c3a4890e91ef2b4447b48fb9a660f0469e45f99446249c2178a208b77037c2dd85f91fb643044f48895260629222fcc2751f52228c2c685650bf21cbc53748d794ba10a452d48cb94b62974217893691230ab417d470d86520c8c33183310e1a0324038905f234a2bfc1f483e7006e01bc8ed826b13e6429c44891348e1b0ca4191866306ee01c480a90d120be4694949870d0a5600dc03791db00e24a4c8d2803700de0f541d990d10662400c46587dd2182178c1f48a10919709d42c681211a21218629d8fa907c509d613a89c9083a277a41ac12102b51c361bb88fa8df70ac440f45cd8e1a3442295cd9f078236b222ec2cd1b610cc652580c90b9a400c19882fd0d422c1401b911522da01c482f888d08be037c56443318662292c06485cd20060ff401b806f00e2417c47f8045008646942a08f9304de0d541ff839b09d62f8c2648861098a1bec22e4331a006292c19885cd00aa2c1401b856b07e60e7c8c5806f22da01c424a816d0e7a4694271852b1fd2174441a828b148a04845244835a37209841288a15069223f2295c8cb0b1a0d8c2e888350a563a6a465c2990ba220d62c6836311ae10dc41a88ca960b292c57fc0c90c41089e0fc8226943b417c50e807091af16341b191bf11ae2ca44ef8723206d16562ca862a95c30b0c6dd4ac98b7645e47484a4b93360ecc6d04a1d9f3a0f5428f499b9b3e36b41e08da491f730444cd82fa9187459489585e70a211a86187831111f517362e686a1118609bc57f83ff0dbe1a3c1c888bf0645230e2e68ac900e22b84801826b04de2bdc44a872f07fe13ac6bf81f71f921fb43cd8b351b1a29248668a768b9b400c03886a115c20ecc5648a1d252615ac19888c3112a1cbc92692e71b1a29240f88e0308521732461c0cf169e) (ReplayFast.packedGroup 6 0xbec40e8243006e01ac3d1873d21ae1adc2f686b91222202c38e8757051e05041d190ad12890f26193856b06e6004c3338243006e01ac8ed87a300920aac0a2858086a704cc1f4803f06a600dc035873d1f3227721a9c0d304850b5e73286bd1cc1034e2df813307ee0fa401f80130ad608f416b83271e2a3c0c3338215042e22c449488790ba24a3c1dc80d30c560dcc3858f37099e07440e480d510a50d26209841500964aca192d235103e0f1c64942d7807e3c54254428f8caa05045de84ae843b347c0168cfa830f061c1a441798eea2da453b4163809e3ba42368d6481c732cc0718d06809f35ac77584671de900fe099847f09121254027816306460ca433182d700de04b40bf803d0ad60e4454083e907ee16fc0bc8877053600fa0bcd16b09b62384009862b1b4a156414d821d0f1d058e0b1804f026611fc2448495007a004c886839115020fa41918131000e01a40fd8663003e0424118862b05f621e426d821b1469058e027832881a7165443c4091996e32cc2328cae809f04cc01e83c9009e0434098914f06d60a3c9789096809f0f24130813307ee0fa401e811905fa221423f849502f204b40ca819d0122090c1f6804f195902460098f470649013e009820907da2e6421b804f1f32009c04881d701a612fc0b1417984c21744009908302620dcc121810b06a605e2181cc830d6e17b41818552879304cc1f9803d0ad60fdc5bb83c920b212541f480071e3612b425384e90485129e11e84a6895b001c0868119095a090c852873d09e73e6470144ad85fa0fb41738ba9086e12fc15886271f322a940b143c9879204cc1f4847f092a12b4274d0a50e7a3e6472f44ad8486129e1f68cac88ff466c09943c982660fdc1f483f30ad622141e4446f84222c921e4c03d02320bf42378243073e12548418f47214a068434d8f190e7a012425f83c91f32058a237c267007a046417e9113092a0fb421b8f3f08de04b478d84bf1f32058c23ac2110f1d11be13382fd026223ac1048b99023207ec7cc823104f6058a21bd0c108260e440a243eda51e105c58240a1895a13ca01fccb11cda38ac6828ce1014200fa1e4c87314ae215a1dac3b51d2d0ede1288a14868b1fac14081d111b10c6e50a825125790aa62648574851f4294139c19d032a0c02099c1330c4109367508eb3076e3a620d0c0111db1058e2a9872f1381058644f8418826720cc0998b3b1a8205847ed8577225a2cdc780870b00de08f42e880b707f64694274851b098e03244cd41339676174409988330d0e133425b856900de08f48588bfb0aae2242099c833167601bc15483210f9a1a2411e8161105a019c02485d100aa169c17e80b70de2213c0b184ab0962131c0d091ab1cce152412681f91f26216408181331e3222941aa833f023209cc13a815b03de1d643ca90cd1e122bfc1c0427388de0fb2099c695016e0bf4275850f0e9e089c1b5811920b2099c125819f04ea056c09987550eb23dcc3f28fbd155a2bfc81e8af8849b0c843448073049a3d6c28d8509003e2d0a126c32106e62b420d0c2fd1fb60c6c039847516be0a3c38f81a1085227342b28a208343377419f881e82c702dc3788049074201548b2912b0992230c7ed831b0a920f640d0832b02c611fc0d8825a82c7129c08c8007049a09cc1308501131e056c3ad87590f521e541e483c1068a36b467e8d9702c6159a1e4cd9f079217dc86684368a0337bc1e08e1c858710a447242739432263c0ad875b0f520b0c6cf8ddb079209cc4f842c387820b0a139c5f711c909366d2819f04c237a47058d9519f6362c702856704e60932154cb3b106617440b084cd096e12c425a80490552133a1f6cde90a0217147008cfb174210f2154c0b7234a1bc4419806f00ce08f4193873705f608bc10383a702da21e400384a707da141c3a782a910c621121a2c3c11c4905864198b3b00de08f402485d105fa01ac01a88170d0e0c840b084c7068a266c2a98c830bda1adc4898940868b0eb41a2908d04a2098484e8f99142a377240bc8170b9e20cc59d801300de08f42e88948902f2cec419804900d600d426684b10ba2133c2538515102e266c267851509d60bf45a04b438c86096a5a0cadf0aa61ae435b92bd1f29205e4198049167601ac01a84cf094e01bc11e83ad211a09847cc88169293133425b894895b30dd41584161809201ac01a80110742015406b912b0a922b640b04b3d84a61ba259ccb391bd92cee6f68e0316730f0470b48cf804e227c4674ad98bda25042a98ad910152cde2bb912a80eb227c03a8414819303246a0908d02892cd6121832892cb0eb489749118d7218c435bc6b712210eb67cd896481af3edc06b80db07592cc63f582af0dd1272e903832892cb272c947853d240125164a2829312c9205e2478f1f13b9062689a8816830f061c0c48cf4965708a41738b2a965b38948a98ca692ff44f4293827f12fd2cae91d8596964f1fac22686e98dd20a02592c27d0f1d13ce279896e92f329e453884fd13ed13ce4c084f312f1245611b8ca2858737046f182c31c4903867308d0d01c2337a197c9cf053a24520d6c32f04b9022e0d68f9701152c8e69d84671c951ece102821304fa1eca590c243064244ba58bc2e722792c168348f41225d27ae1ab89ea95ff4bb45944ae3882a104c06c8e789397))) (q (q (ReplayFast.packedGroup 6 0xfac60683970e1e1c640ee87070e9e0fd45d98bfd1e6e300c35d8422807300e45e58495099d00e630387070e2a1a2c01c849500e644fc0d1881104fe01aa3aec7190e0e1832303c75d06ee21cc2dd875d221a309405b87190e0e0de459f8bf3078a0a6c5d683f70c0d21ce037875d973208245e5911d0481135689b825c82d705ac26a43b3892a01ca13fc495016a07e41cf85450a7a1d741d980492356478c42f834d1ec60f9c13f475d892a00d45f1875c815b21cc24a839f0a7a2f8c2648035015a0b32439c1a122f121ae4eb80471045150e05e854290d3035c860419582160652412c48f0c9d1e760868825212d102e090840a89d31c0417484e88ed7414c3ce4669a0d243043b544bd8cd212f242ac56d0926156a429c4930139211e01e849520b10c0633185cc833708f4037400980d2010c006800903360c02422c049098e230c035445d88ba367241fc6870abd20f61898311136911ae68a8dc908d6373a3f8c5e51dd90e66194839889971c043f843998d42132c6e8402f805e0e62411c24100dd205e112806f03bd20464b682428fa30a7421687d08edf08245cc820315e5140614e85010edd09e63908279037e3fb214bc319052d1f460f6805f0e520c743e7ca9f1fb11ec60398d388f570c441e547a9a00609d44bd858d0e5215923d3c06f01f51e8e03780fe8f0b1e14395923c8f0b29bc3928a70890b121488b478393d21a8232dc3111021107e8018275060e196c8018275060e107c76e46f78cc21bda3c0d0fd0121020e135808304ae0dca23fc8b9085211fa3bac22f05d2149a3b5d12f14e6088a27bc1d109ed0bb684685eb05d91d7616684c88eb71c045ad4757a38246bc0fc88e9234d1be637c91cc8cab1cc432a8ac91079197e34086890cbd1d3e1fb8c8e8e8717dc44a4705908e0ff2374c56b02651b8e2bb8e5a8db31b641e383bb19a91b6677083bd19d51b0e36183c711a91b0e77283bd19dd058e6728ef9077e3b6a027c04f02c518de39686368d7b097c4b246ab8bee3c1a1a3c3a7068e08ba339d2f5161919ae09992d0832f06944e381968cab1c0c38586e28c872bac8d8462f8ada1a1452a87aa8c4f00141d8437d86fa27da30ac6a7107917e68b081328a3b14747a545d58406014c013427795ca2c345108a9704ee3f7a11cc2391ba516ae29e8ed08b2b13ec36c458185c213122b3c13304d5158e48a8e1c8abf36a44af8e168a5f14bc71185631c4914be2af855d1c4d14866d7855d1b59107e20f8ab88a1327cc3828a108a03161433944f783ae045c44f4447803e111c2ee44e38e6a138a276c20f211913a656c8642832b065409844e390d2183205cc66b017108ce1198dcc85ef172409940e385c21302070c0e105ee038a166c137222e0b3226dc5c9007d021e13d8086847308e465144a58c3e21e20e9ced519be0efc779400983a6002222acf7505910d262908348844f05cc25240a9815242fa0bbc17708a902ce0598226895f18bc3e744ad840e1daa253c20510a911fe80188bc88e7400c4734437a006224a0a1c72b028510260338844802b0ddc00a41d988ca07620e2c207107d00260e2800887930d5c2044387862614ba1bfcbf709da28a21beca6d09e229c2105c6c3042e21e20c3cbab030e22a20e7c667039d061e217820a825f04bc09680268307061c0c142f781ce039464242cd821213120e7c1cf05ed086685a82190e2221aa164c2cd05921e0468b42c985920b1c69542cd9b8e37641668d1485c31c044f142d79b9a382c1648ddc85a7377c9348d22855f1cb41c382d30f2a06fc532427f83ba1c6479b42659046112c7a140919e6e10542f383b0807f04cc2e883e9055e0984069803f0ad6099416b827f0b2e36946d682e101220c6e4e4881c85c336941ce87a71b5a0f1c6484091873e0b8458b82290486024446542e185c202461e38090860718a408a83a285c33e64202832b06d61bbc1be85f90142437c2158b0684ff0fa41aa85a705fa0c0c2a9829b0e5e0c844a085ed027e0e7413f82a10362128c263880b21121e143f487d10eba475480383bd21b109fe40f87a716424922132c2af04c23e6c7cc8da5026600fc15785d105ae169c069826107d23e6c7cc831b073a15ac1bf83c909461a2426382e106d62cc413f826506450b861ce8f9b06f20d541b984e305c21ba414081c9213d0b8617e8f990542082457882e7074e25fc2e981e323861ec421b91090f2a1e0c1708ac7053a255a21bcb1d159626049338af8879316ac593437f807e207a1bece2f0e863972132c01303f6099218dcda506aa0c0c7cd8e0506360dac40f881d09c60df4027c04f08e611946b0431b86aa0dcc3778f9b1c0a0c6c2768a47071e28bc2ea8a1a86372b8427b8972855f04cc2e883e905ae034c01f85a707ee46dc157839d063610dc4ee431b84ce0c6c4ee8f990f4e105c14d8b2110810abe1e4837f055e10de4458d9c8793099c18d89dd1f32105c18142d787e604ca157c2d71c7901b6023806c84ff0b9c15587ea84cb174413082650426084443c88a506e61aac157827f0c29034e069832885af34d47328e6105ae11cc5124353882e431c57140d38266034c1a98243006e01ac0248da08747227c42e8f3686a704cc2b585bf00260c9c33380d30ba20fcc1fb83e9007e169c17e835306aa09841e4836b20c6) (ReplayFast.packedGroup 6 0x20bc0668903120903364378df480fb01f474183bd197901f61dd83c71971005e79f8246800f05b4037806500ce173c1318261002e06a42cc8205234a4a4c03e8667261e218c40e8f41000e04cc091924105ae41a489a92e70029001e1f9839f21ee001c251407d84c64a4c2e78261002e06a42cc807d1046048c1f4832707221444166407d833601bc057804705ae0054068807d01674acc89787dc80fb081441d885704fa1e3c334845301c5005e00b807d04c63d9200bc07d002e06a4059827d0bd60984091801507662772059c07d00de033c143819b041e09840d4825108a9022e25a80d680fb06a400b826100fa0fcc0998f1f059101f613187a704c603ec03e8823015e4a4c8d28261002e06a42cc808b0a3e1124003825d069e1c2441b88f10165022e03e826103520b2203ec26104c6005c0d486e902660fa407d87a7015e0e7c1d9807d108a4b9c066407d84c6174437481330f4e02bc1f4820501f601948c5807d002e09841d986f10352022c38486ff0e160d1c254408b8dd204cc13185d10b32005c13083b30352022a066c01513b9022e3d386f1040a022c39b822f028a1172059d12f1085022e170886d0999005e7f782630116005c07d408b8b3205c413182610301005e05985990992005c04540b38b32003c01a80b304b9005e0fc8017019a05340d6408b84c607e42cc824d04c212cc242808a849b1de42648be304c63f6c94984c5251e048a0d4c599040a15a4130816d00de019c2e8826305b208f413b87090dfe1c2c30d84a7042615fc399834d049a0b740fc818103521acc24584c904ae1602126c16d04c201bc03380650ba215a416c823d04ee186c2538213069a44542bf83510752132423e837b072a263c126437b840a43d489a807c849b39646e9837b04990ea62b4861b094e164430d84c721610e561888d6e86a305b403785d10ad20b6411e82770c3620941a6c61b1f1a42c216cc56904c616640b6806f00ca0814091882307d2445487782fd0de24a4c16c88c30a72130216cd2e7097a0d34701427782da09dc1f4911521de0fb497382cd802a380a13bc209173215a42e88277094e15e42bf90b1072615d213bc26102da01bc1048b990ba2019c102861d0c3209dc128825304fa115c39b86830bba035c7f78a15076909de30c861f0a9205b4037806500ce088c34d930e82db098c07d41238266208a08ac85d0a2100560918115002a01bc0338065200602dc94986f10a32208c947816d22220e7c3bc853d04d609bc1118f3f07521e3c13b84c31086173457b427797c637420b6c395073605b438087090cca1db40f1c0cf10ad05b673a84c28247045400a806f00ce02dc94991a50a32015409181e30cc209dc0b687b7098e19e41a88651056a04c416c86ff0d0a27b41b984a884ef01bc0f185190cc2045400a806700ca02dc9499111073e1de429e826b235613141668a5325fd078e00a83268247400c05b929304ea151416d847f1cce3cbc1aa813f072a17fc4bd411580de400c05b81150cd6265208ac06f00ca02dc94986f10a32048c0f1811505ee09ac567808f0b461374515865f099d045628c80b7252601bc032812303c6015408a84c5251e090208ac661022a2f8a0f1c4c1097e15ec1d74123802a01bc03280b725261464091841f03c609dc303824084ef12c46b741e3802a107c06787ef1add048e17b84d6802b01bc0329003016e4a4c28c80550cda4c3c1038015075e0be429e85490642048c267839f0b3e1302091c207022b05b43d44015a00602dc94985190cda01bc987820700ce019413a8055212a2e9421981150c52216432880fd002a078c2c6859f072e24a488a847b21ca0c8441b851d0ef242141f0826f09d6092c1aa8277024611dc3e487650ebe06340dc8efe84ef09dc20e842915cd09de33982768b3f135c0998879042e437228cc3a9069b015480182750c92167c1a685188b3f07bc7f587590f2a1d543e58141242640648f286ed238e2bd228cd0030d190d36801806f00ca19248018275016a07e402a81ef1fd61d643ca91090b3e14641b8834c8c9345d42148aec89c7112425643a9a0061f4a147c3f70265034e0f380d31cbe39b41e38cb083cf179c20983a90a2219243de828f074a15fc27181e68fb7381c2b08de883cf04cc0f346498bce104c1d4851113ae4a9a147c5e708261444324828f00e119262f384130a221f6c0698f3701aa0ea420b85490a8e14f443988911126284432485969127172488081329123151c2e8888b84de279413548738bce104c28883a913ad0a3e2bf824081a7179c288841701a6400c14d40d3a006179c79b80d508260e941d48511082e224444583a10afe21cc12187db0d72202c17e80d30c5a1ca414785ec81a7151c12180d31162275c508488b8bce1444209857f111522462f38413074a13342f38413074a15fc1d08511082e21ce40588731117079c123487385fa0c844a085ed082249145a2483ba11a15fc860481184e22c1235fc391232514961a8832687e319941f841ab83a207240d541c59e96071486e42038ad2014c2bf83b1096a0ebc89882030d0614942ac861b0c3e1afc2f5857c892f125c04e4581907616023a7c8e51ced1a2e27e89688c0f44bc47a427f812604e201cc093027200e413f842383ba072c3d1427f8eba0de401c829b0c0e)) (q (ReplayFast.packedGroup 6 0xfe409d83e508420ddc27282f10506090414d86a11b35108630f82b704be1b7c1fc81bd003e081c15983e5028e0064388859b1f5210342f38a1d1f3610840a28e5487cb1b5c36683e310ca21820bbc01f07ca218429f81768973187c10384031f5215b442e40bf84e202fc2f2400f801e3342210c3290b5641d21d0c4cd0cda0dda014c02920e10dde36b86cd045d0dd68cb8f5886632c8c1988d3a81fb03ec07e80d100290c7e05a8fdb05c7005407d423591a225920b8c7d70a0501e603c807b1b2505be0f98ecc806300c411a827106e902260b88a2d02e2033c6418967152e2a7418f816f017e05c40678c8305c60ddc460862d0e6a26b41b2831122de46fc54a84eb097202221bbc723019e26b40b789470642419453d431f953a27ec27e87230c7626b20b8c9ad062205c218bc05f03da1f943f387591e56422a185c1bf086505c606789470b962a5a0b7ca9b135a033c4a3805f03da05c45458421152e05bc18587270a662fa451c87ed127e1e6c4b184df153905c60b8816f95322a6c54b80cf128e07d44d684cf00be28ec1d0831702de2a4c84a8a7a862f033c4a3858503ea10ac18b8a7e86172a6c54b80cf128e171c1d0830b14f6162403081f50e4e26b4267831f1e7a42545494171952e033c4a38a9b085617042ef89630a91033e8018171019e0dd44d68a9900620c64294899886eb05c403780b71ec9091e4e681211441033e0b88a3914b6033c03792e1048e267480188d7252d091e1b189ee83c70c4417f89b882e3091c29c80cf1f2614e40b882110426155c06780bf259a019c0cd81e3016e05341ba837283c7078c2e68be30d1d0dd67fb82510c0a22341358f8910f105c62ab8539017e156412180cf05020944003882d0bd21c2c257837502e20dcc8254375819e0a044168377016e0dd21bbd08d002a0ddc328882d0bd246ac0338073019e0a0412884af099243944c686f708a223f440f437587220dd40a645599fde14e22abc539019e3e4c29c8557041e0c9c4e890288aaf02fc29c882d0e220ddc2f4908d13a2133c9108067002a46ac93191c3139a288458786c5160115261b28a9c8a531e643f48528831f169c0c745458f321fa42ec4539a0062a6439689ad062214e40dc90b913f514e64d68a9d219a1e643f49003153214a62ec8a968a4f22bc5bd8a748a3f372c6e784d31ba5147668081851c4114666038240867f0b9c19f434f9b720eec40f40ff81fe0d3a283c0ff245909ce07f827289d303fc32a44e581fe1dd226ec0ff0c4d0bb607f82ec89af03fc3ab419781fe065a1a3c0ff068d131607f862e850f03fc14344c381fe296225fc0ff0b1d066607f8198814703fc05144bd81fe2952259c0ff151d129e07f8646893703fc368448b81fe234a0a8c0ff02a1121607f885088ff03fc441447d81fe213a002c0ff000911de07f8528872703fc1c9447581fe149a040c0ff010106d607f81b488af03fc22b443581fe10d2229c0ff1ec50e9e07f83a686b303fc1ac410181fe0402127c0ff049d08c607f8230845f03fc11741e181fe07821c7c29d085e335a03ec07d110d0dfe1bf90df071e2c2c27e8b0682ef007c82b864d02ee0f92223c4932061037607f849b003e0372219c1ed2049108e57e8939085a29ba20cca050b0a10a437c43e1801e007c1f04377801e10620c7c7e30ec21f843c38377031d078e31f863903c5106600f8b3c87c311d443b41db89fa076a1e0c4c70a3907fe2638661216506e609092790aca06e402a88152585070e0ff81c286f30504397927886ef3fc4819437584a21e92114c22500de08a21a5c5db21fd0aee83487b70ba905b66a98d5106960aec6a6816d07761ef46a7434b878e322a15dcd530782354213fc2bb058e344a123c35502d907760f68fa72159072e128834b03a21daa09cc12b130d03fe09c81dd0396091c07e80ff0e322efc3dd8014848f2e7c1bc871904fe1c1c30685ed06ee250409f824702722e64104870f03ba154c5e5848d0926090412182fd007e01543de86e108321adc7cc925284ff0de45cf84230eba0a6a123cb9f03ba072c1bc875d048e1e8c14d4247848e02dc378424782722e641048243073e14fc01b877922220de438783750e321c1c38a8f4704ba09ac13483f5017a1892115c0ad076504e65cf827f048e2f5c1bc8375027244d45cc822b0ae62eb42b08377086617cc193866f0b161fe440083e088670bdc5ee441f85ee09aa09ccbad02722e7420f87fb0e962b045df441f9732091c5eb822b0ae62eb42b08377064e19bc2c585ef0acd091e5cc820910462e641048379048e400c7b8829a87e30bdc13743e19e922ee21dec2e10bb90ea6243867a872b1a1c483437ba006268a0d4c1a90ab10d460ae82fa869f0c8419f884e869b0d4c7cc430380de32220b5d18b0a7a44b201cc69f02d5002601c800885bb08143f842d98022111a0d4c5570351048e27c812285af1c442744087864201ba025c04b010d089e1b88226859b170c3744007a006001a157c49309c909962838264850f16dc124414383ea050a13bc299055d098e7af88b480eb00cc03a424d86f21eca0f8cb21049105d61ba8174814707e405141ad840e0c0a0d4c54907e106061ec851082e321f4928416d816e05320b1c64124a10536801826f000e099a091c1f10e81038e3618162819b) (ReplayFast.packedGroup 6 0x29e44fb872312f218ea0eec42d00be23740df81dc89bb269409089f689af01a401a84e2899323144d1435386a608a225fc2cb1a5112e63b785cc85eb234417a44af9b3624c46d84499926a0a7452642eb85d609ec0f0445b83ae22da01ac035007a20ca226c0d7199106a62b781a8888b0a745864317853a2c6216dc3910bc6179c0bd41e78e9e38520dec6ab08b5067e3ee8014832f10ac18b90e8831f4a2c874418385fa470a0b1c73120d206f43b78f0e822314541cf40f58d3a0a8c1af833681e7063c41440a782ca426203fc511002901d67cc8da480d701ac0b1807f0c1201d203fc06b002a377203acf991bb901c628c807080d7065c16d818300fe067c035839b006e0fac1fa885d0e7a01d4251844d088a227c048407587d61cf43888037091229a4088810d166e01d2035c19f00fe060c0cb803705b611ec1cd83eb14d21cf4037806b01ea029c079419f830600dc1f5873d16e101fe0c18163032e00dc16d911520b643bc2b6849907d61cf40cf81e722560444388807e82231774053811080ff0b6c03f88cf0bba0ef43db90471691060e137816382c60fa41fb80370e7a053403541158e7a1a6c035851125ce045487e8b3682c717242548ea9032e11841fb83e907e6125423d84af02da3aac6848ea503063a9c0168162895f1724254c0151f31114e3c08114833f23fc20a861d0c3e13da0cbc037033e065c3bc86430c12114c1f5826e88a705b41ff80bd1199067e3bc83f504dd065e03980bd00de12bc9498037095e12a416d885f03f244440cb8453021a00540cf44af806e3bda254c2db10be43da250c16d1b8e0af46da448d8c3e0044327446d80561ce43a38c2d00e50ea6112806f15dd0e962b683a8871715fc411434d8d920e2a197c229069a2bba079c65101e612fa0b5c143097503fe39e91008043008414989ce8043033c197401f99ee008400f87bd009200dc07f83e9000e284a07fc7bd01fe36b46d28015080a0f746d18b4b1e9903fe07f8e27222a386207fc7bd094238642548daf023205ac708810508da123470f84af01fe005470440ff8aee15340b5806f009200dc1d288cf0a220fac8d2929304de045c07f84cc895f184c06f806f047a01241d7912b0956131c8d9843d01921f1c3e185110e9a20041f58830895312840248e1902d638442368daf0f7a400c1cf853d075e3f6c8d99247139d1286694822b1c31116e3a18e6e88af46cc6d2444f8d121cda210cd651d0e0b2c77a440da0b2067a200ce311f0a3b9a1f2c2e70d790f0664f83c71c1d06268608188815b02b40394033806609ba1b3c3670aa1058e0828162874300b40c2816287331b5c22b438b8da608ba19ed26d05e50cc631a8d2a85f30ddc38642f189523c7c50c42ed8e5e06e2174c06f07850b7633f83770c7218fc2f242d5992a436c64341c5a1ba085c0e24299a29a0902142c241229a0922141c0071fad005e2f583ad1a82005a139d003141a0c1c4c942458faa051205ac0b509ad026e69282cb1c4101e606f80790135087e2058987025626720dec7090cc213720d2c26f04d60dac0d28744832327cc1b941778f820e2a0b1c5710e8e449a0a3c4f50d1625f4278898082770e9c55d4135806a429413981308223435c4eb40dd8c7e18e42f288be81730a74519408186aa020400c82992581020681a829a80330d8c4f5401181021b3436e80110dae18fc0de83e3003209aa040c0b701b9006630f833b17a2007c16e4011837a187c19e86df02c60204322845b026a00441bb82f105d2194c0a386d70d9a18b400c408180220ddc17882e90ca6058c0a3861f067a1b7c36b86cd0c5a02041d4813500330dc41b682b700321374801882315be091447c8ce70d420df474785850a4d020630f81108023058c36e861f01720044040811182221932040c6dd0022020430f833d0dbe191422d813506da187c15b801f09721002088c14706da466425040b982c61b5c30f86cd017205dc1b68711056e0064088813b0b6505de103885b073102e60c881470dae187c36e86cd040e087c17388f3028a0db425780b905da216c0bb8875159d087e10f806702c6051c36f861f040e49040a2828310ba19142b6902908b6416419889d0850700540a28e5e843f4bc4124419182c61b7c30f86dd040e4b7c42e840d0ada0fe20b1c1471e820db440e41478d9a1b5c0de821f0dae1b7c80181bd0dba1b3430f8207028e21742f2828302c61a1c26482f9032243741e082d51ed61bba141c4cd099e219c00291ab05f24a3c59a421f87c60e820dec36d2245037636e80dc82ef1b7c36b861f056e06f40bb41478c8a18fc26740dd8022020436f84028023187c1b682b70022111c06e861f06da0acc0a3837705e215b436b86cd040e0a14272821f050608b40ae83db11fd08b6122822d08450a0e30f836d0566051c1bb82f10dae1b3427283e3050609143508e848507187c1b682b3028e0ddc17886d70d9a139441140dd8c3e0db4159814706ee0bc42b686d70d9a081c142821f217212bc0fd80dc828f187c1b682b7003e1b7c0de8146843f187c2b686d7040e113a0a3c56d0102081c42e8fa907fd02061b6808082770b5410f4081a172187c15b825f0566051c00c833d040e04ec2b683eb0b4a0ddc42e80bf03f6020209dc61f056e097c00f86df037a0acc36b86cd040e)))) (q (q (q (ReplayFast.packedGroup 6 0x237c471821914b600ac0dd80c5018e03d40448ae509da2af2015c3050f221e1c3cc87510d3a07cc7fd80ef0056015c07e82a508da070c03b833881fb43b419a8169038501764b78445003a2b4c58883050f221e1c3cc87510d8e03540bf81f311c6036405e812f024a046c02e915f058a2c1c87683350a1e06ec12580fd02663fec0778057038504ce0be843880bb0c4418287930fea1e543bf87710d3a1cb436084eb20c60b4415082a3157a198c02e84d8825f0c4418287950efe1dc43ac8d15059e0a8c0978abd027a0c842348a5a825f0a841518abd0cc6017619082fb14b6082402e823a81ab03644b7801d15a6288406a8abd139a01cc18881211a2a0c8452d842d0431035606a89cc820721941bb40fd92de07cc06c85a700ea10b47cd83690111007606c896f088a03f404480c5085a1cb400e89cc81fb25bc222906700e9036607e80d90126003c4b88031139e2334039805d0605036606c812f1626040c3ca8759139e003c4b880fd119a3a4a097c0fd025e2c5407989cf01fa288c1908073119a2afc1b180d502da0db456a412f81fa288c90287950eb2273c007897100be04bc1908abf027e06ca097c0fd01e5040e39480fd2406288a07ec9cf001e25c485c8b150e4643343cc87e921d22c32079c073119a3452007c9cf001e2c240798b15161a1cbc85c8a2309e218ea079c0d9001e2c244e78365219a1e643b1801b14463f6c57391dd1619036618889ce811b03cc1b0400f801e288c4e7831105da2c32007c0b7139e11cc0fc88a302e6143c11390f706d6046458a8a31001e44fc18890cd0f2a1d6458688db01b22c0c0468ae681b347744e740d582ca0c440f48363027e0a8c20d83830dd61bb43c580a681431bac37a8600813b0eb4310407987ee15ac1f99113035d01b606c81ab01aa04ba006c5c9001900fe109908c801b00fc2b4813302063cbc00680790ba20fa407e806d0b62192c30d832108fe02747cc841725b5027601f807902061744036813307e62dd4009856907d2164436a809d01fa0fdc1218da507da074c1c480a0820703f401f813300da124c24383e904860fb466940fd826600fc03c911507d203fc27940cb942a01aa01fc079007d02d61008dba80f30a3c003806d059a04cc2e8814d07e60fa406580fb00ce3cbc11e8065252601e407e8015039214440488703016a149203cc0fb00ce3cbc11e91b9234a0bf46d280791176380a03cc3550db60dcc19586ef040e380c36d821d08c2462c7028cfb051201e4204874702061f1479a87c108022e6c6fe4207a3862bfa05ac71105f6081c32882ad10b901b62e4813300da214c1af84da80db17241af80b5026601b41f4889d19a502d603783531d2a02d42e885c902660b34049835306be0bf42d384db0c5a124c343873700d2129c2e985fa816b0d4c2e48e95016a0bdc1f983f70ba215ac049835f06f61ee401f905b04ce09843f582810c3e06ac1a2837284cf099c42081af076d02d61af85c906a63a5404983c3086e17441fb83f30b920d7c1d6803f04c2094482d80b5125d10de3dc8da486f70d4c6d243718ac636aa1a9c35f05ee17241f48f9906a6108a1afd00300de17e218ac7311019071e03987171a2902d60d78a14812702d40498a5d134629bc091d28b024506e631a869d06be424a05aca77012642e44d18a5d13ea3ec4537409394de024c53b8721016a24ec0fa83650372152c7c041b98622268a049ca6f0126190439880b503720d541b8836d13ea29340b285d10846180c53584f1038e3dbc23141b98a26024c32091c48127024c4d140e986c61702049c51314de01a43c280b51276132487487e50eb20c54074883521e6024c4fa8119111102d60dc80b514b906e6537837b06220dec7d8925713ea42e453b40b586f629bc3978311086e01bc0dc80b513e9071e4fa81e9038e0632231c1e909e214b2225c65d0c5502e605c8b4688873914542829112b9102e01a905887f7430433a42ab8a9e0aac12e4171820a134c2b88170879f445412443a3874610ac21689de8747246c2148918826b068409a437d8f7a39d21bcc5bb1ba104e6205813886df26fc6e843698bae0dba1aed1d31b99044e463811301f10b663578088857f24fc4b142af84d2068c13542998a7e3cba131c3cf13b1086618c8262814f0d74053401b86d2006a067c00d0431008e01182d88113033c04442938e220aba13ccb2b03bd09de215827884c707bc13b4205885a14020e5c2fd0f0505ae10284c4829301bc14c82f7028f12545314113857e0b2c68940f99a56371415e88c681ef051c216874e817702ec6bd8d5d08c635c205dcec508e21b3a051c3d908961bf41d1839d01760fea046c50701a2052405181f908ee03e2034ca7101ee137c8018a75011a23dc0348b1b01ee0db408987a106fa27dc1b18fd08227400c034808d14ea24f41b6889b112e05ac520408d80d20db48018a7501ee27dc350808d052601bc52081cb171213741948113235e0d8c9418d42811b1a848018a7501ee27dc0f5854504c501a60348a5f149e03dc4fb8fbb134901a652780f713ee269480187851132144c350832909ba0de40468d1514ce0df403484430d4a00d437940f781ee139485c84e319ad03de8018a7516360a4c520806f01ed13d61b28cd689cb400c2148a7489c70d9453c44df934a) (ReplayFast.packedGroup 6 0xe414f877d0f7e10c48df8acd02c61edc305403988523a2c03f803904c5003e003802b016e03ec00a85eb05061e9c846819b0366068c0a6835500aa3fbc8018057001e01fc55b8add138a04fc39786a880ff10a474589c3060e2ad202bc05708523a2c50583071321015e8018993145e28341399232801f001c01580b701f6005420b83e70bd6060414187a700ce3e6c846846f033606cc43490c11076003c2148e8b0d560c2413187cd0f6e12e486f400f800e00ac05b80fb002a105c1f385eb03021e9c0338f9b211a11bc0cd81b310d2430441d8405044a3fbc138900301be0a7c3be87bf0862015c045807f098e12e4007837f1f7602344f3407f899e2b3424a860e80af400c02b8acd1ba1015e3db91110d1d001e05b814d00ae00ac05b80fb234a4a4c003807f033609ac1718fdb01a2020c05980ed0fba14443e683dd11f612cc34480f307ce2ce2079d0031afe079a076c26b25a21c0c2f185e705b6200c3828b3707ba188450883e7052502ce78e8afb03fe2cda041c0b70056001c96880fb0f4e0b8c0688fdb234a02cc78e8afb1fce2cdc041844108a21942059c0b70056001c02b87a700fe0b8c7ed807301e60c8417e8355016623ec1ff84eb06da03b2079c42900ee359a076cadf2006003c8df8a2f163e2b1c3c68adc816702dc7ed802b01f6400c28d860b06fe44440de91bf1ddd01fe01580b701f6400c254800700ae02dc94987a701f601fc059851107ba0f6c1208a1109b244ba059c7cd0e063c0448483fc80ff1f744878620800f02dc3d380fb00ca019c8d2800d000e046c08489951fca06ac0594057816e1e9c07d806701da265403f805702360fa4084862107ba06ac897405780fe03b402b80b70f4e051401580fb01e6188400a83dd07b60e2c8958241142223b2079c7a700564a4c07d9003048209ac89a85a306d60cec8da80f307360bcc897819e80ff02dc3d38145005601fc07d4109a00600ac05b84a901f500b688a802c81db02dc3d3814501f64a4c006819b04d602960159003014a44d428884a8814b0294015405780ae00348d940a586760c9c1a8819e80af00ac2fb8dd5028e00aa017c00d0d2500ae05b80fb0056012c6f48037005e0fcc2b5877907d2347c2308cfb1c0a37f402b8e012316380a017ce091c0e00ac6f4802f07ce012c10e80df0aba33ec6fe845713a500be702802b009637a422b8cfb01be347c3ef874d100e14d470591151c0500ae966806f00ce1a6c05b8397200605340e5802f001a08f42b38acf0056023c780887b142216f41a8832708fa380a017c0b70396053403780670d3601941cb8823132a00bc94790690afe3f6c052826b094a08d2052c0b7000e16e4567840307b21b7c47e810902ba26fc6e6402f932a02dc0a6839703964a3c834857f1fb600bc26b82351e96001c2dc82230ade100c0d482e108de02943ea849b021e29241de402f872e072c83484ab0fb6074c017879f1c16347c3e080ed1c060ee470041d3a51e0e5c2308a61115a0ee426787030e62013c0c0851a83970e5c310414b8b761c440a585790395070e1b68614836717ac3c4407780ee091a0d5c00d0415068e2f58ff8816b16142c380688097012c6f4803d20b6380c24a840c815b014c1f683af07ba1752025cde9075202d4701804b092a00f43bc80ad1b4a182412491b30125012e01e8c111c061254796807322f2068c1ac920d01f6048c0d5804a834b00240c5c0b713ad02d66f480b520b6382a05acde903162214006862d007a069405a8e03092a3cb4039813702fe0d646dd85c51c0e362c7008e090a5e38142b9838d08ca1aec0ec8dfd036613440e1850b1b29070e0d591828367141430b41ab881e0dac0c4418b9bd2062c0d2c8471c05062e316835c830b145c058417d8556278415b4173806a12b20b1c163159905c61a8832682d346d40a3c429066504f6068845282670d944d3412f818a0a544474123801a09aa065c3730195046e00688228213146c241848f098103e6230803500e604dc82c90b902121adc08d80f91016050409184590aa5048e17e84d907bd03e608d846100e642e435b803501f22ba482c80130dee15f42a987d912820f7c489411b8822118403990b90d6e1ae438e8ae9006a4164094830d0c6625044058f4b001a02f40d2829925a9041608286b7217202e4094855309f63492082c1230aa503e601a911681330ae459982b0811b07ac046407b8316375a016c11b025e051c2b5918b073e11841f4813300f600dc1f983f7001a04f47108e0b1a56384c28e802d09a6041407c857104ca1d1c04c80df01fe258209ec07b07d215ac1cf84612316051c1f9813d1a4a347c6908d270c26134c0b887af0e7e10ec25581690776346a0b8c14707e634942b5918b1a42134c68f83d12252101c6878d1b000e1ef209ec3f3001a04f41658dd282d3230c3de413d805a01ec2b5839f08c2462c1f983e9001a06141658dcd1b9e147c0b8810503ca15c43e187470f5a026421283d082670fdc0068cf919e20b2c680412f828e0fa40068dcb1a3a0b2c6ff411b801a0b542b588ba81fb003412440f582520cc206ac00d04dd031e432810080ef04a4958405d806a093a02bc105074100ae2dc826a803b007485c80d4803b273402e801d0d8e2c4406a817f15a625bc22280d9085a046418287910f0e)) (q (ReplayFast.packedGroup 6 0x325c11b8de2848f0a74069423f8e92369211dc27b10ad023e8ad8b168027004c1a540038006023a01cc003007101c60018070809b000c026417d802605f2020c0030081031e00980c681f3000c07c42398006110a082c003020906160018184803b000c00e40ff800603fa09ac003026908b600183a28293000c0a4422780060df203ac00300e9087600184988417000c197420780260b72100c00305090206001808081bb004c06e41ff8006256a0fdc013077907e600187b48173000c05c4179800605e20f5c003220107a6001886a83cf004c56b41e580261c4a0ecc01304d9075e00184108343000c0d041d580061ada0b0c01302c1074e009889e83a3000c21141cf800629120c3c003030d073600985dc8397004c33341c98006420a0e3c0030e2d06f60018b1a8163000c05841b3802621e20bdc01302f506b6009886c8357000c14d41a9800625020d1c0031905067e00189da8337000c4054189800617b20c0c0030aa505de00186b882e7004c42e4171800648fa0b4c0031e8d058e0018f988203004c080414d8026212a0a3c013109104f600181fa825b000c4a140278026009a091c0031265046e0018920822f000c4ae41158006252a087c0031245042600189528207000c4a640fb8006247a07bc00312e903ce001895481e3000c49340ed800625aa070c0031271037e001895081a7000c48c40d180062472065c003121902de001892a8167000c4c140af80062562056c00313090296001894e8147000c492409b80062602048c003122d004e0018012811f24ac4968429238502362da82be80d701ac1da408ba0d20902000c0010f790216024806580024292015d0030125007e2b684930c9900562e48374800f0fe4042840280074b34000c0b700060034037823d000e00042018acf002a3f6c84683d9003e23ec28d84791589005600a802a803f02dc0019293234a01bc00692d102460004567808f0ca216e4201823d000e3f6c84683d911f6284428d811709222b12000c00100de02dc001800d25a2007c328814d07fe075411e8065252646940158015063e0344048908d0a22178c508888b022e12043f9401f816e000c091802b000e095c00f81890029000605b80030246003401585a3011e0f9c00081bd011a000c1f380b7255e01bc091808f0b4608f40a69293000e026c12883430116029423e8da8811702dc001800d011601bc09185a3011e0f9c04d89f3029a0db4968823d015e4694015871115ae0c9c00a839107b20a4c1bf409b811602dc0378003024608f4006825d0136032a046c08b016e01bc0018123047a00340a6808d07aa097204dcc431059023600180b7029a01bc032800d25a203c40b98119005606f411e8355015e4a4c801836d06d643d403983b307360ef447782c3131e020e7b386368003022c05b806f0006048c0478007001a148411e822500ca4a4c01580df07ce36b46c18cf71b6236bc2b9809b100a1ffc3a5873b0002162c6c78da10cde05cc0b84003800e366c0468003016e053403780af20060fa401680830ef1000e046882300de089405b808b0056001c06f85211b5a33dc6d88daf0ce217c404d87fd100a1ffc79a87c10e961cec001858b1b4214dc94790691b52101425584b107a6369c6d1843d08ca0f9c6d5409b8be214d47a68dab07ce368a046c02b000e14aa045c0b70056001c046809b133e0234015806f132a022c04d900310460534310928f1fb605a483484b5251e080c08184c70c15022e045809b805600dc223801501a215b4877905b222202340378995234a4a4c4118065027a0f741ed8651077a25dc8348a50811b00ac006806f047a09ac96891a52526023482d90ef039a005403c80ab211a168c50881170ca102360038ac5001a09bc56d84028117001c562407987fa07341ff406d9bba01ac64b83c71bc500e62e4803880cf190c06c405782ee1ff2016c05500590136124832f084500e62e88f9907d203fc01c8f99002615ac1f980a300da015a01cc06d07ee0fa4009856b07e6466c1cf80671f3216fc04580390e16179c93684e101ee03840264057801a092402b404d801a026c0e34039801a16fc7cc841700263cdc20981d10392075c03c887924da0134273862301ee130426782870071022e30f887511fe01e62d080d280db0fa42b5800d00da0fcc8cd807900ce12347cc841707ae320c08285ec80db0fcc009856b1f320fa41fb806d10ba019c30f808a80db01b479b408b87d23e6420b80130ad600340368f37082a179c1ce8067035a022c0d783d704c20dac3de829b015208fc0d5913c81170e747cc8495025a03fc056822c810702cc0154067801a400c045811300ce12841f480830d62023424980b38ad600348068037095201bc4ca8114811b15ac1cf900c8107003404590030ad602341cf80830d610236045800d00ce1284089801320060fdc1f482610ad60e742df86b1039e124c0068f9901fe09241bc408ba0b6003475b9003072e012c04584af000e04d2045c00d1d6e4034041c24903be108a03fc4a100cf09fc68a82c11b65015e21180f706e100e621082390845003e284826b04ae4542003c0df2006001c1388fef005602dc07d87a7029a019c0328225002a0d54202908d0bd620ec7cd8417218221a40d181b3033611bc141824b079a0604007840309d6) (ReplayFast.packedGroup 6 0x1d6403b815a8023017c1858156800f001c0088005001a1b9c2658c3b217213ac19084e905e1004600280170629001e0028017237a001485c803100e61172002c017000a001c343824903be03c400986390c7e190485c873100321b941c98011017e087c0a58d148033001400386870492077c07880670c8242e436686a7003204e40b6400781e2004c033863f0c82005c00386cd007e00c4137855b051500fe31f8007029a1b34002801701e2043400980670c82090c10980a30ab609ba003c0f1021a004c033800700b636a2003c013000a005c39886e50c7e0374103824904410016028800507261a9433e834d222a004c0038051000a0e4c35186a70c7e19f408084c3069a09bc134806f007e44ea002c70b00a24454002862080a3004c02886390c7e400c05f80670c8242e4039806b0147016c145406b8c7e19041cf405b820a0622028c63f0c820e7c80190b90c8201440398067002611fc0d082ef0ee602ec00b843f119a17cc14540518c7e19047c68005073e1882009c6390c7e004c02840058e6200148d587cd018d014602d86cb0dbe1cc4028822f072624bc3e6806a80a3016c36f80670c7218fc32090b9017e01cc0b6805121721904067405b826e031485c80670c7218fc0519003017e05cc2e984eb06c607bc094858d017204bc5008f05145e0d5c188872d0a1a3e0c73e816f00b61dda09bc0c50c7218fc0519003017e05cc27590b906c6163405b812f81720c4462240c5a17203141b180ca818b18e431f80a3200602fc0b985d309d642e413a83631322264c4c4898b03ea1cac0978523018a0efc8c640f1a172190403940a38c7e1b2c398839308fe0f8c36f90b906ae0d8c09b81ab1411019e0338731014619041f181e300ce028c23f8262814718fc31c8173002e019c39880a309d61b9432080bf2006068c0c388b30039028e32086390c7e02fc80181a302e6028c0c38fd10039028e32086390c7e400c06c80bf011205cc85c835506c603c443f8881142e07cc051872d084e28840a1820c826f0f8c117817504b206b2086c6390c7e004a033d0b90c821a9c36680a30d921c2c4b1806681470d5c1b18a0e800742e43988003083a20ac051410b8ada124c32740138b92004a063c63f018d03f60ec82de81ef00c40de40a9844a082a04ec31701ed024e02f827680ff0fd442a86e680fb0754318817680a328dc21681c6807304f40f0402d9142133a00bc0510072003403f80170b9e17446d2807d03fe21345fd802c80fb00346cd402d813a092200bc07f00a200e42e4800d0ba21cdc04982412482084c0d980a9002e188401689bf00f902a6028803909160e9c07e802d0292096a049c5c900a2174439b85cf00fe00e40bb814503aa122c31880930c4200b40714093801a09040e2912e80ff172403f8051037a020401c806f001a16fc2e785d10e6e05e405481630466024c12b80b5070d02a60a78f9b0bd63f8c42681cb068d01462e48051006201bc05481d11b4902a600681de80a300e409b85c900a201d4006810b006a12bc1d5810d04c204c40e9879d032a0674054814703c1042e00683d6813b05241eb40518b7e0034120803900a222342bc820302f60274310405180a200e4006824110721884016824880a302740288621001a09042e880390b920ee4834857f00a6080c78781b30eb6042c0c4818103aa3c4c0dc823882170034120928f2482419c12481a10561014601c809d001a09042e481a304260f840d9810b07260144310409d801a298c1244051801a0ee494783ad0896419c130809c807300e4028803100ff36942e4800d102e0742028c00d049200340289241007201c434781e50ae9014600680710482011c03281a100721a3c975807f04c225942ba4039801a0dbc2e7803904ba003401c8241042a18840f58cd28073003401c82412482085c58280510b7e0cf201cc5c9001a01bc1e183970072012c0c28da4838b003412081c520d107960068241042e2c1430e81b280830c4402041ab85fe374209bc00d04820f3c10186208217186c41b40f59ace08fc69e40cf838e01dc16c829119ae0b1c1e5409d8592115401a80cf0959020680181aa8063400c0d5803101020ba2036c00d08bd00c60369003046e1a04343809d064602c485c8179001a00c407a8035081602f4157813708b60d64137409d80de0204263844c80db08dc3408081200601b4049824f03ca00d426b813108920c8c0f3809d021604f417541e5a00602c48018093046e00340908d6680db08dc1919003046e0204114806f001a477c344868704f2086c0398491013a0794128806c810308dc801800d05fa09940498257043a092c13390b90102470a133c2652006024c10e824b03ae095c91187ed0f3602c48668178843b0994801809304ae400c0498237043a00346bf421da006024c39580b101ae0eb426382510062087432c81b9049e42e40bc4265846e09948018087107e09e4596855f092a0ecc01890b90c6a05e2132c323046d098e1c98dd084432cbc348822104aa06b212ec06f19a501b650a837300d9092e8608e8c846f400c0588817049501b611b806c84970c441254257853a0382127c29d0235092e049829d049e42e40bc83650495093e08d8363049707440e7406d9bc6325c125800d078a01b473983110161092e3218092846f))) (q (q (ReplayFast.packedGroup 6 0x194009928d014901963978065031e02fa032c067085e0d6c14e8cd680a3019402840678172019c543812d150607d408683130831019e03980671511012e0a9811d024e03bc075802d009501ce001812c80cf02e40968a8306ca0e3a028c0511565018e03380c7136a1cbc031883d032d019e85c806300ce01cc074898880e71cbc8eb831d036e1fb485c879b24060272033c42b00c50196031805100fe0082031c0df014a1c941898063021e1514901406380a242e4084405180a2037c052801306ca0e140af85f12395014602889b501760c440db405180a2018c05f831d0125018e02881f5107a1062028c0630d6a10ac02885c080c712ec3f2881b0b0a1ad403e883d0ced0176112806300ba040a031c06500ba0054040806321722ab44d8831903b90196031801500ba10b450089b102420862031c0b700bb005402e80a508560a5c05f405d802a0c3c2fa4015802a28f202dcdd10012345200ac997024600ac217808100b601a4188801480b7048c015842f0102000c27a8a4280a30d9401040098106080417e808300a20464004805b0642090c0eb820900ca018c06a80cf01da131c02e82e501b50196004824300ca125441c8cc880cb0024006807300ee02f40ce826e80b70024033800d00b63cb4032840280cf014424a89cb00c5019605e806680b70024006805b04dd00260068065026a0024137408380a200c4194823700a101ee11a80530afe0bd411d822280a30144042822b1ca9018e06e80f901a901860308063002501de01a807700e5013e00b8a1e8097030404f401183da0042020d2350766067424a803d036900fe337804e805f04d40d0802f230201ea017c03f1bad0066062804a8027034c04180cb0026024400c80fb011a0d8c0ed8f79059626a200cc08301960d8c04d8019011a3f3c7e8802f0081026e00c80830196067c1b180d3011a3f3a00cc0130122020c06584f101a5004e04680d3002603ec00c8083019603541b34019803203ec009c0d3002e1a9404180cb011a004c07480d08033034c046808301960d9c04180cb0162076c00c819e8107020c04680d3217213d407d408381a6023485c80fb06ca170406880b101aa470c00cc019008101fe18981b680ef04940da40578c8a18f442b404f8b1202d2026c12b0b2900ee0268da5009a0fd41fb803b0926125423d84571c16381468f83eb0fee37f470080570a6900ee01d8f2f07ee15b48d98397009a012c1f583f501b2013c18d881e809b01d402683eb07ea00ec1fb80bd088e01fc062841701fe0204041809b03e201da026c3eb10aa01d407180a9018a013402d80f7048604bc1fd8321069104be12183e50649038e07f80c48137240407186bb0db1020e04d842b085a020a094c1ef0f9d0496157827b0485045e092809e813702b4214809a816b02d4015407da00601f2026d003009903e680180f8821b400c11c40d9a0060362082d003089d02a680180a88203400c37140fda006075207bd00303a103ce80189bc81e3400c07b40b1a00602c2076d0030351037680181a281b7400c0cd40d5a0060622067d0030301031e8018176818b400c0b140c3a006045a05fd003136502ee8018aae8167400c05940afa00602ba056d0030159029680180a48173400c54240b7a0062aa204ed0031405020e8018b288043400c558401d803a01cc00e8497093e07241e1401d801a02f400e849d093e100a00ec0b7200642e4325867f227e125c08c82fd006200d419091190b2602e41aa815106d60074010816301b603e40c4402183ae192c018832105fa00848e19003013a2ca456e9105158d00860c18083048d0076801811901b21c7c00e80210346036c0b1832d053a03b205cc0bd01a902de82d8497158901d603a80519b5a0144648407587d603fc03a40a38d420ca46cd408da00608b203ad00300e901de80181d5030201f405c92bd1d6901ae122839880cf00d409881a100b501768018159027e050456181b701e5016e41980bd076501461e38da4807f12fc713402d818603ba00cc321041e208c93a40158b0a1c9400a88131042184200ac7530ebe10cc0df90ac8027001439891ec8007001400180131c061afc1164003a1722b7c009801905fa001c1aa8015045a470c4ef91e50f2e20243c88787053a1cb4001800d000a1cc433781fd13b2064c4e684c70a262754370836d0d2a270c1e485af1eba26ec1538321010e268403085870bfa33bc0d38cea802b0064340800d05fa004c0038355000a1cc4001801509d6126c8df85e103f2144c0fe880f139900560028014803300fc00c8005005900fe00280fd0b990066002868e802700fc00c80132172014400b88c880a301dc3d8403f8032017c0f7800706aa000c1888fb51069006680180130302001c1b6801900be42e4002803f02c60484017805103923272028cc8d03421bea01fc007002e0db401890b9000a1cc406d85eb211a13b47cd847504220954126856f03d604f402e8c928033004c00c402f806200141908300803342e400c4013800e0d5421592968007004c0038355000621c485c800706aa00bc0184003a172001c1aa80cb0622000c8e1402f88560e3c8e182fd062202344c94013a1722b7c0038355016e264402f8013003300c414e8291145e2804017808c80272644188865b070205045138795098e) (ReplayFast.packedGroup 6 0x143108b3b1066012411e81a1031603241378403001e133412d84b50276126c0824019849207a41248071002e09040068005048a09bc3108b3b07fa100c045857f256e1dec25b84b50226066424d8190802b005c13582e713e6020c15980290c46008a009c01704de0054458401183d601140d0800505ae089a007c23d002e09bc00281a1147e0c9c3ec815d05f244aa006c00d000a003c65481071b51003e006899b222a36a2006c59708ba00344cd80750022090c0078da88023266c0008da0801b0f5c6cd8249010e005c0f481a1147d00160028031000601bc64840058022001400e802f072200342ba8cd303420062006c011005e0014006803d010a00d4190824300d2259402782ba801b0014042802f07850016017800519a60014009802f00220c84121806912ca41a42bf804b009a02640b588b0800b004c01780110642003417e8055034200dc00081eb0086009c0029031004a36a402d805d00d6385c6fb925500b1009e45881b105620ad44f9854107ea452a009c02f0aea00bc1e1802f0022003411e81a102d201243e68027031600cc20f80130d0a12f4002803900be150c036403980ca08bc03b83fc8027003400988b0805f0044190911b005e00ec01c8041801200341378243001e0c9201cc02f007600440048321223600340d08169000207ac137826b0086011401c804b056200fe1a78040807300ec006826b04de019423e859d00a201f41a08038805f20cc0088321223618840d08009001a01240c5825b00260fc2008c02f002e375c6cd80110492375401f80710be604d46e88d6f20d212c441c846b01b100be0178017007f09240f4826e805f005c0088249034204d40f4826b008e00fc02580f3056200bc07a8089126d011e00b824903d209ac09a8011008e05a403881a1011a018400b826b00ca0924023836b00fa155403f85470a7e153c040807b02260e4c2ba408d86da0014180807e80c304f400b801106e614c40c88341022602342c8806105ea3d2c154408d82f602342bf8574811b123c201408981ea17cc15e8dc081070ac4041804a810f24dc688401184820042015d1d901ce039464040078056001a02bc057000d01b60368006810709c4047408184e205f203fc27109a901f613892d480ef09c40804073875a001a035c27101f901a613881f080cf09c447d4025804a001a032c2710b79018e06b800680c309c421a405fa11a001a02ec27101d9016e13880d480b309c4067405184e23bb2027c253000d013613e800680970944003403f841e001a01ecae9227e444c01e88850a7614f40e683b0805b00b41e0890b078e321c2338ca2805b347c70084671c09000e0308002803f0034343839500d6007a015c00d04d609ec2378359027a08c2007c2e7067e0034007826b04fa121200fc10b000a007a014c2b123220aca00cc03d072e058400c4021807e03c200dc3a5000a1c6a00ac01703422aec2a08629073e128c08885130321004e04382b1067609aa008c2290007005c015800300621a841948e8a8007000c0098a4b002203dc3d5401381ee00ac008872d0026073c02f812880270c440084003802200ac00180690652004c3e880e080070c4401581710062000c2a28f908007000c070401380220c4485c802b002604840db811a80270044188805a8023004c015801100d21a8410240119342004c015800302660e3a005c0b3015e02b40e080c2800f001c0088021001600543e881028023001c008401580162aaa008c9b10017018c02840078042002c0fb8429002a001c94c87ed0f360d9486690010025001e005801509f2022427784eb000e42e4032836b0036004408a401b802a0d9400584ef000e42e403280210e5a063c32b89af0b5a26aa00ac007001642e408480fd136e0c442e540078016005c0038015003600a427784f1140d00a60058017000e005400d8029004200b450389ff09f202247f086ad00e6209c4fe402d8016005c0038015003600a401092a309f62a9c0448fe10d5a01cc4138aa08053042427e810e8037002c00b8007002a008421481f725321fb43cd801b02124334009401b8016008400b8007002a4afc8004015800a070a003c021001610a400b872d00ce01940038731000a000c1aa810f02ca01340448603022a059c40c84f10fc23f3c3c382bd1eb9004687a80bd035e1224027400b8042040c216800b02fe0084081829d00fa22ac45389b1002a019c1b5801b01120044866401b817a4a0400483651c7d005602f817f00420a740f9869d06b60c143ca87990f221d643a88787086603ac01681bb037e030419b8311054a045c0aa40118f321d443ca8759053a07cc008804b03b9002e0108103053a07cc03b92bf1fba1e5c40487930fea1e643a8876300fa1cb445588a7140210b400a8089025618d414684ff07de1a6434b80a11ed2047c0c685a90b06025404b81bb0ed203bc02c800a802b00540338077257e040c0108657151a280414e81f31fba1e643b1807d1fc22a8c00d89b0802b28040108103053a07cc03b92bf1fba1e443c3807d0e5a017400a869d014e059453e8663064200a40df9279136101f655680778006040a039c02113f24a8c5484021814a01cc010800300e6008403180b680e702dc05f8723031e0292032c06706ae019407e8fd50f321fa42ec802080cb)) (q (ReplayFast.packedGroup 3 0x42005c01704de06940004007800e0004004813519a5001e0058001026a002401a824907862214408807304be001a005c001026a090a000c019001e002c01d800104860334006801b00230fac1f6400d819a22c41f282d28003003c005803b000237ea005c00f0032005c00691b3000a09bc13580110ece006c0098243019a00ac01690690afe007c1f6881101b23d0495b804b00ae002a009c01b000a005c13787670ada09ac01b9115015601e42d181fb1bf60014895806300ce1c32008c00f0032004412180cd064a41a40298041002900460078013002e09bc007801903d600040218011007d003e00c8017001a) (ReplayFast.packedGroup 1 0xa00040378003194900160008021000a028c000c007002e09bc00580010012090c66983c3110a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26145 : (runProg 6 (evenMask 217) (s26145,get4 s26145 0) p26145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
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
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h18 h26 h32 h36 h44 h76 h82 h86 h88 h90 h96 h100 h102 h104 h112 h116
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s26145 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5098 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1975 102),(R (R Z6383 u44 44) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2884,(R (R (R Z7272 u18 18) u82 82) u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z225 65),Z4163,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1176 u88 88),Z5441,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2167,(R (R Z6714 u18 18) u82 82),Z2167,Z2167⟩,⟨Z3107,(R Z7655 u44 44),Z3107,Z3107⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4720 u112 112),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1397 26),(R Z5839 u112 112),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2369 u38 38),(R (R Z6916 u18 18) u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3249 127),(R Z7841 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z681,(R Z4900 u112 112),Z681,Z681⟩,⟨(R u32 (R Z1627 u31 31) 32),Z6132,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R Z2645 u116 116),(R Z7171 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z967,(R Z5174 u112 112),Z967,Z967⟩,⟨(R u36 Z2037 36),(R Z6474 u44 44),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2952 113),(R (R Z7289 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4338,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1235,Z5498,Z1235,Z1235⟩,⟨Z2184,(R (R (R Z6759 u18 18) u44 44) u82 82),Z2184,Z2184⟩,⟨(R u127 Z3151 127),Z7701,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4751,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1429,(R Z5864 u112 112),Z1429,Z1429⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7047 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3267 63)⟩,⟨⟨Z713,(R (R Z4933 u76 76) u112 112),Z713,Z713⟩,⟨Z1765,(R (R Z6182 u18 18) u82 82),Z1765,Z1765⟩,⟨(R u113 Z2744 113),(R (R (R Z7206 u18 18) u82 82) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4018,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5220,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2109,Z6563,Z2109,Z2109⟩,⟨Z3003,(R Z7518 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z302 15),Z4468,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1294 26),(R Z5639 u112 112),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2238,Z6830,Z2238,Z2238⟩,⟨Z3200,(R (R Z7751 u104 104) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z519 15),Z4800,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1481,Z5984,Z1481,Z1481⟩,⟨(R u113 Z2527 113),(R Z7094 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3325⟩,⟨⟨(R u15 Z737 15),(R Z4995 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1830 36),(R (R (R Z6207 u18 18) u82 82) u104 104),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2790,(R (R (R Z7224 u18 18) u82 82) u116 116),Z2790,Z2790⟩,Z3697⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4092 u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u86 Z1111 86),Z5297,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2136,(R Z6632 u104 104),Z2136,Z2136⟩,⟨(R u127 Z3050 127),(R (R Z7548 u88 88) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z365,(R Z4658 u112 112),Z365,Z365⟩,⟨(R Z1362 u31 31),Z5706,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2342,(R (R Z6866 u104 104) u116 116),Z2342,Z2342⟩,⟨Z3224,(R Z7791 u116 116),Z3224,Z3224⟩⟩,⟨⟨Z618,Z4878,Z618,Z618⟩,⟨Z1510,(R (R Z6034 u18 18) u82 82),Z1510,Z1510⟩,⟨(R u49 Z2544 49),(R Z7152 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3452⟩,⟨⟨(R u79 Z757 79),(R (R Z5052 u76 76) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1906 102),(R (R Z6228 u18 18) u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2841 127),(R (R Z7244 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z5115,Z917,Z917⟩,⟨Z2001,(R Z6395 u88 88),Z2001,Z2001⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z7276 u18 18) u82 82) u104 104),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z233 65),Z4184,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1181,Z5453,Z1181,Z1181⟩,⟨Z2171,(R Z6734 u88 88),Z2171,Z2171⟩,⟨Z3116,(R (R Z7670 u104 104) u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z434 65),Z4728,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1401 32),Z5844,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2380,(R Z6985 u104 104),Z2380,Z2380⟩,(R u127 Z3253 127)⟩,⟨⟨Z691,(R Z4906 u76 76),Z691,Z691⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6144 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2667 36),(R (R Z7178 u18 18) u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3591⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z976,(R Z5183 u112 112),Z976,Z976⟩,⟨(R u36 Z2047 36),Z6527,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2958 113),(R (R Z7313 u88 88) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4354 u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1273,(R Z5503 u112 112),Z1273,Z1273⟩,⟨Z2188,(R Z6796 u88 88),Z2188,Z2188⟩,⟨(R u127 Z3162 127),(R (R Z7713 u44 44) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4763,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5870 u112 112),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7051 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z718,(R Z4953 u76 76),Z718,Z718⟩,⟨Z1810,(R (R Z6190 u18 18) u82 82),Z1810,Z1810⟩,⟨Z2764,(R (R (R (R Z7210 u18 18) u44 44) u82 82) u88 88),Z2764,Z2764⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4036 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5244,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2115,Z6579,Z2115,Z2115⟩,⟨(R Z3013 u90 90),(R (R Z7524 u88 88) u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4498 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1301 26),(R Z5648 u112 112),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6839,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3208,(R (R Z7760 u44 44) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z551 79),Z4807,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1493,Z5999,Z1493,Z1493⟩,⟨(R u113 Z2531 113),Z7112,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3375⟩,⟨⟨(R u79 Z744 79),(R Z5033 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u36 Z1842 36) u44 44),(R (R Z6212 u18 18) u82 82),(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R (R Z7228 u18 18) u82 82),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3715⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4106 u76 76) u112 112),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5303 u112 112),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2144,(R Z6655 u44 44),Z2144,Z2144⟩,⟨(R u127 Z3061 127),(R Z7556 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z375,(R Z4678 u112 112),Z375,Z375⟩,⟨Z1371,Z5822,Z1371,Z1371⟩,⟨Z2347,(R (R Z6875 u44 44) u116 116),Z2347,Z2347⟩,⟨Z3229,(R Z7819 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z630 15),Z4882,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u26 Z1519 26),Z6059,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2572 113),(R Z7156 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3463⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5058,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u102 Z1956 102),Z6256,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2850 127),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z949,(R Z5134 u112 112),Z949,Z949⟩,⟨Z2022,Z6412,Z2022,Z2022⟩,⟨Z2912,(R (R Z7281 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨Z244,(R Z4238 u112 112),Z244,Z244⟩,⟨(R u32 Z1190 32),Z5487,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2175,(R (R (R Z6750 u18 18) u82 82) u88 88),Z2175,Z2175⟩,⟨(R Z3122 u116 116),(R Z7685 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4736 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R Z5849 u112 112),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨Z2384,(R (R (R Z7039 u18 18) u82 82) u88 88),Z2384,Z2384⟩,(R u127 Z3257 127)⟩,⟨⟨Z697,(R (R Z4917 u76 76) u112 112),Z697,Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6152 u44 44),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z7191 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,(R Z5189 u112 112),Z980,Z980⟩,⟨(R Z2054 u38 38),Z6540,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u26 Z2978 26),(R Z7468 u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u102 Z286 102),Z4366,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1282 u90 90),Z5507,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2217,(R (R Z6801 u44 44) u88 88),Z2217,Z2217⟩,⟨(R u127 Z3166 127),(R (R Z7724 u44 44) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4767,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1465,Z5955,Z1465,Z1465⟩,⟨Z2478,(R Z7084 u88 88),Z2478,Z2478⟩,(R u127 Z3291 127)⟩,⟨⟨Z723,(R (R Z4962 u76 76) u112 112),Z723,Z723⟩,⟨(R Z1815 u100 100),(R (R Z6196 u18 18) u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7214 u18 18) u82 82) u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4046,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1051 86),Z5287,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2122,Z6587,Z2122,Z2122⟩,⟨(R Z3017 u90 90),(R (R Z7528 u88 88) u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4634 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 (R Z1310 u18 18) 26),(R Z5683 u112 112),(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2295,(R Z6849 u104 104),Z2295,Z2295⟩,⟨Z3213,(R Z7767 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R Z562 u76 76),Z4811,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1497,Z6008,Z1497,Z1497⟩,⟨(R u113 Z2535 113),(R Z7121 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3397⟩,⟨⟨(R u79 Z748 79),(R Z5040 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1893 u38 38),(R (R Z6218 u18 18) u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R (R (R Z7233 u18 18) u44 44) u82 82),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4116 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1129,(R Z5308 u112 112),Z1129,Z1129⟩,⟨Z2154,Z6667,Z2154,Z2154⟩,⟨Z3086,(R Z7562 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z379,(R Z4696 u112 112),Z379,Z379⟩,⟨Z1382,Z5830,Z1382,Z1382⟩,⟨Z2352,(R (R Z6884 u18 18) u82 82),Z2352,Z2352⟩,⟨(R u63 Z3235 63),(R (R Z7826 u44 44) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4886,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u86 Z1546 86),Z6079,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2597 49),(R Z7160 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3510⟩,⟨⟨(R u15 Z765 15),Z5068,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1960 102),(R Z6339 u116 116),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2871,(R (R (R Z7254 u18 18) u82 82) u116 116),Z2871,Z2871⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,Z5167,Z960,Z960⟩,⟨(R Z2028 u104 104),Z6455,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2940 113),(R (R (R Z7285 u18 18) u44 44) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4246,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u32 Z1200 32),Z5491,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2179,(R (R Z6754 u18 18) u82 82),Z2179,Z2179⟩,⟨(R u63 Z3126 63),Z7693,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z459,(R (R Z4747 u76 76) u112 112),Z459,Z459⟩,⟨(R u32 Z1411 32),(R Z5857 u112 112),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u102 Z2394 102),(R (R Z7043 u18 18) u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3261 127)⟩,⟨⟨Z707,(R Z4924 u76 76),Z707,Z707⟩,⟨(R Z1737 u38 38),(R (R Z6170 u18 18) u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2733 113),(R (R (R Z7202 u18 18) u82 82) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3982,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z990,Z5215,Z990,Z990⟩,⟨Z2095,(R Z6551 u44 44),Z2095,Z2095⟩,⟨Z2992,(R (R Z7505 u88 88) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u102 Z291 102),(R Z4454 u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1287,(R Z5628 u112 112),Z1287,Z1287⟩,⟨Z2229,Z6820,Z2229,Z2229⟩,⟨Z3184,(R Z7734 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R Z510 u90 90),(R Z4780 u112 112),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1471 u31 31),(R (R Z5964 u18 18) u82 82),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2518 49),(R (R Z7090 u44 44) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3317⟩,⟨⟨(R u15 Z731 15),(R Z4984 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1822 36),(R (R Z6202 u18 18) u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u86 Z2783 86),(R (R Z7218 u18 18) u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3684⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4062 u76 76),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u86 Z1058 86),Z5293,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2131,(R Z6611 u44 44),Z2131,Z2131⟩,⟨(R u63 Z3031 63),(R Z7535 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4646,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1343,(R Z5694 u112 112),Z1343,Z1343⟩,⟨Z2327,Z6854,Z2327,Z2327⟩,⟨Z3217,(R Z7780 u104 104),Z3217,Z3217⟩⟩,⟨⟨(R Z588 u44 44),Z4835,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 Z1503 32),(R Z6019 u116 116),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2540 113),(R Z7132 u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3434⟩,⟨⟨(R u79 Z752 79),(R (R Z5047 u76 76) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1899 102),(R (R (R Z6223 u18 18) u82 82) u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2826 63),(R (R Z7237 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4140,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1154 u31 31),Z5312,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2163,(R (R Z6680 u44 44) u116 116),Z2163,Z2163⟩,⟨(R Z3096 u44 44),Z7646,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4712 u112 112),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1392,(R Z5834 u112 112),Z1392,Z1392⟩,⟨Z2360,(R (R Z6905 u18 18) u82 82),Z2360,Z2360⟩,⟨(R u63 Z3241 63),(R (R Z7831 u104 104) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4894 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6091 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),(R Z7166 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3525⟩,⟨⟨(R u79 Z786 79),Z5094,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6368 u88 88),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2879,(R (R (R Z7262 u18 18) u82 82) u116 116),Z2879,Z2879⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3814,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5099,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6386 u88 88),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2885,(R (R (R (R Z7273 u18 18) u44 44) u82 82) u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z226 65),Z4168,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1177 u88 88),(R Z5450 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2168,(R Z6726 u44 44),Z2168,Z2168⟩,⟨Z3109,(R Z7657 u116 116),Z3109,Z3109⟩⟩,⟨⟨Z406,Z4722,Z406,Z406⟩,⟨(R u26 Z1398 26),Z5840,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2370 u38 38),(R Z6948 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3250 127),(R (R Z7843 u44 44) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z688,Z4901,Z688,Z688⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6135,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u36 Z2653 36),(R (R (R Z7174 u18 18) u82 82) u88 88),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z5175,Z969,Z969⟩,⟨Z2038,(R Z6476 u44 44),Z2038,Z2038⟩,⟨(R u113 Z2953 113),(R (R (R Z7290 u18 18) u82 82) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z275,Z4346,Z275,Z275⟩,⟨(R u26 Z1236 26),(R Z5499 u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2185,(R (R Z6760 u18 18) u82 82),Z2185,Z2185⟩,⟨(R u127 Z3152 127),(R Z7702 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z472,Z4753,Z472,Z472⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5865 u112 112),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7048 u18 18) u44 44) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z714,(R Z4934 u76 76),Z714,Z714⟩,⟨(R u36 Z1770 36),(R (R Z6184 u18 18) u82 82),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2745 113),(R (R (R Z7207 u18 18) u82 82) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4026,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5221,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2110,Z6568,Z2110,Z2110⟩,⟨Z3005,(R (R Z7519 u88 88) u116 116),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z305 15),Z4482,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u26 Z1295 26),Z5640,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2240,(R Z6832 u104 104),Z2240,Z2240⟩,⟨Z3201,Z7755,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z524 15),Z4801,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1482,Z5988,Z1482,Z1482⟩,⟨(R u113 Z2528 113),Z7107,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3326⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z4998 u76 76) u112 112),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u36 Z1831 36),(R (R (R Z6208 u18 18) u82 82) u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u86 Z2792 86),(R (R Z7225 u18 18) u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3701⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4096 u76 76),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u86 Z1112 86),(R Z5299 u112 112),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2141,(R (R Z6636 u44 44) u104 104),Z2141,Z2141⟩,⟨(R u127 Z3051 127),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z366,(R Z4659 u112 112),Z366,Z366⟩,⟨(R Z1364 u31 31),Z5818,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2343,(R Z6867 u104 104),Z2343,Z2343⟩,⟨Z3225,(R Z7794 u116 116),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z619 15),(R Z4879 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R (R Z6036 u18 18) u82 82),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u49 Z2546 49),(R (R Z7153 u44 44) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3456⟩,⟨⟨Z758,(R (R Z5053 u76 76) u112 112),Z758,Z758⟩,⟨Z1911,(R (R Z6230 u18 18) u82 82),Z1911,Z1911⟩,⟨(R u127 Z2846 127),(R (R (R Z7245 u18 18) u82 82) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R Z5123 u112 112),Z922,Z922⟩,⟨Z2002,(R Z6396 u88 88),Z2002,Z2002⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z7277 u18 18) u82 82) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z237 65),Z4186,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1187 32),Z5481,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2172,Z6737,Z2172,Z2172⟩,⟨(R Z3118 u116 116),(R Z7671 u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4732,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,Z5846,Z1403,Z1403⟩,⟨Z2381,(R (R Z7017 u44 44) u104 104),Z2381,Z2381⟩,(R u127 Z3254 127)⟩,⟨⟨Z692,(R Z4913 u76 76),Z692,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6147,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2669,(R (R (R Z7181 u18 18) u82 82) u104 104),Z2669,Z2669⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z977,Z5184,Z977,Z977⟩,⟨(R u36 Z2048 36),Z6535,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2961,(R (R Z7315 u44 44) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4355 u112 112),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1274,(R Z5504 u112 112),Z1274,Z1274⟩,⟨Z2189,(R Z6797 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R Z7714 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4764 u112 112),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1447,Z5883,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7052 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3272 63)⟩,⟨⟨Z719,(R Z4958 u76 76),Z719,Z719⟩,⟨(R Z1812 u100 100),(R (R Z6192 u18 18) u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2774 u38 38),(R (R (R Z7211 u18 18) u82 82) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,Z5245,Z1023,Z1023⟩,⟨Z2116,Z6580,Z2116,Z2116⟩,⟨(R Z3014 u90 90),(R Z7525 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z328 79),Z4502,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1304 26),(R Z5649 u112 112),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6841 u104 104),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3209,(R Z7761 u44 44),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z555 79),Z4808,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1494,Z6000,Z1494,Z1494⟩,⟨(R u113 Z2532 113),Z7117,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3378⟩,⟨⟨(R u79 Z745 79),(R Z5037 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u36 Z1843 36) u44 44),(R (R (R Z6214 u18 18) u44 44) u82 82),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u102 Z2796 102),(R (R Z7230 u18 18) u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4108 u76 76) u112 112),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5304,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2145,(R Z6656 u44 44),Z2145,Z2145⟩,⟨(R u127 Z3062 127),(R (R Z7557 u44 44) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z376,(R Z4680 u112 112),Z376,Z376⟩,⟨Z1375,(R Z5824 u112 112),Z1375,Z1375⟩,⟨Z2348,(R Z6878 u116 116),Z2348,Z2348⟩,⟨(R u63 Z3232 63),(R Z7822 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4883,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u86 Z1534 86),Z6063,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2573 113),(R Z7157 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3465⟩,⟨⟨(R u15 Z762 15),Z5061,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1957 102),Z6311,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2852 127),(R (R Z7251 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,Z5135,Z950,Z950⟩,⟨(R Z2024 u104 104),(R Z6431 u44 44),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z7282 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z247,Z4242,Z247,Z247⟩,⟨(R u32 Z1191 32),Z5488,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2176,(R (R Z6751 u18 18) u82 82),Z2176,Z2176⟩,⟨(R Z3123 u116 116),(R Z7686 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4738 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5850,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u102 Z2391 102),(R (R Z7040 u18 18) u82 82),(R u102 Z2391 102),(R u102 Z2391 102)⟩,(R u127 Z3258 127)⟩,⟨⟨Z702,(R Z4918 u76 76),Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6159 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),(R (R Z7194 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z987,Z5190,Z987,Z987⟩,⟨Z2083,(R Z6544 u104 104),Z2083,Z2083⟩,⟨(R u26 Z2981 26),(R (R Z7494 u88 88) u104 104),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u86 Z287 86),Z4438,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1283 u90 90),Z5508,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2219,(R Z6802 u88 88),Z2219,Z2219⟩,⟨Z3175,(R Z7727 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R Z507 u76 76),Z4769,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1468 u31 31),Z5959,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R Z2479 u44 44),(R Z7085 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z727 15),(R Z4963 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1817,(R (R Z6198 u18 18) u82 82),Z1817,Z1817⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7215 u18 18) u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4052 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1052 86),(R Z5288 u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2125,(R Z6591 u116 116),Z2125,Z2125⟩,⟨Z3018,(R Z7530 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),(R Z4636 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1311 26),(R Z5689 u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2300,(R Z6851 u44 44),Z2300,Z2300⟩,⟨Z3214,(R (R Z7777 u44 44) u104 104),Z3214,Z3214⟩⟩,⟨⟨Z579,Z4812,Z579,Z579⟩,⟨Z1499,(R Z6011 u44 44),Z1499,Z1499⟩,⟨(R u113 Z2536 113),(R Z7125 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3399⟩,⟨⟨(R u79 Z749 79),(R Z5041 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1894 u38 38),(R (R Z6219 u18 18) u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,(R (R Z7234 u18 18) u82 82),Z2806,Z2806⟩,Z3724⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4118 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1130,(R Z5309 u112 112),Z1130,Z1130⟩,⟨Z2155,(R Z6675 u44 44),Z2155,Z2155⟩,⟨Z3093,Z7633,Z3093,Z3093⟩⟩,⟨⟨Z380,Z4704,Z380,Z380⟩,⟨Z1388,Z5831,Z1388,Z1388⟩,⟨Z2354,(R Z6887 u88 88),Z2354,Z2354⟩,⟨(R u63 Z3237 63),(R (R Z7827 u104 104) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4888,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6080,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2598 49),Z7162,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3517⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5069 u112 112),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u102 Z1967 102),(R Z6354 u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2872,(R (R Z7256 u18 18) u82 82),Z2872,Z2872⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,(R Z5168 u112 112),Z961,Z961⟩,⟨Z2029,Z6456,Z2029,Z2029⟩,⟨(R u113 Z2943 113),(R (R (R Z7286 u18 18) u44 44) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4247,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1201,Z5492,Z1201,Z1201⟩,⟨Z2180,(R (R Z6755 u18 18) u82 82),Z2180,Z2180⟩,⟨(R u63 Z3127 63),(R Z7694 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4748 u76 76),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u32 Z1412 32),(R Z5858 u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2397 u112 112),(R (R Z7044 u18 18) u82 82),(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u127 Z3263 127)⟩,⟨⟨Z708,(R Z4929 u76 76),Z708,Z708⟩,⟨(R u102 Z1755 102),(R (R Z6172 u18 18) u82 82),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2738 113),(R (R (R Z7203 u18 18) u82 82) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3990,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z991 u18 18),Z5216,(R Z991 u18 18),(R Z991 u18 18)⟩,⟨Z2104,(R Z6552 u44 44),Z2104,Z2104⟩,⟨Z2994,(R (R Z7509 u88 88) u116 116),Z2994,Z2994⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4456 u112 112),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u26 Z1289 26),Z5629,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2230,(R Z6822 u104 104),Z2230,Z2230⟩,⟨Z3194,(R Z7736 u44 44),Z3194,Z3194⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4781,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1478,Z5972,Z1478,Z1478⟩,⟨(R u49 Z2524 49),(R Z7091 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3320⟩,⟨⟨(R u15 Z732 15),(R (R Z4987 u76 76) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1824 36),(R (R Z6203 u18 18) u82 82),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u102 Z2787 102),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3686⟩⟩,⟨⟨⟨Z152,(R Z4064 u76 76),Z152,Z152⟩,⟨Z1064,(R Z5294 u112 112),Z1064,Z1064⟩,⟨Z2133,(R Z6612 u44 44),Z2133,Z2133⟩,⟨(R u63 Z3037 63),(R (R Z7536 u88 88) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4648,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1355,Z5701,Z1355,Z1355⟩,⟨Z2328,Z6855,Z2328,Z2328⟩,⟨Z3219,(R Z7781 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R Z589 u44 44),Z4836,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u32 Z1504 32),Z6023,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2541,Z7133,Z2541,Z2541⟩,Z3436⟩,⟨⟨(R u79 Z753 79),(R Z5048 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1900 102),(R (R (R Z6224 u18 18) u82 82) u116 116),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2834 127),(R (R Z7238 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4142,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1167,Z5436,Z1167,Z1167⟩,⟨Z2164,(R Z6691 u116 116),Z2164,Z2164⟩,⟨(R Z3097 u44 44),(R Z7649 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4714 u112 112),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1393,Z5835,Z1393,Z1393⟩,⟨Z2361,(R (R (R Z6910 u18 18) u82 82) u104 104),Z2361,Z2361⟩,⟨(R u63 Z3242 63),(R Z7835 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4895,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1617 32),(R (R Z6102 u18 18) u82 82),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2634 113),(R Z7167 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3536⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5095,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6372 u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2880,(R (R Z7264 u18 18) u82 82),Z2880,Z2880⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5100,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,(R (R Z6391 u88 88) u116 116),Z1977,Z1977⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R (R Z7274 u18 18) u82 82) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z227 65),Z4170,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1179 u88 88),Z5451,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2169,Z6727,Z2169,Z2169⟩,⟨Z3110,(R (R Z7668 u44 44) u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z415 1),Z4724,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1399 32),Z5842,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2373 u38 38),(R (R Z6954 u44 44) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3251 127),(R (R Z7846 u44 44) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z689,Z4902,Z689,Z689⟩,⟨(R u32 (R Z1630 u31 31) 32),Z6136,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u36 Z2664 36),(R (R Z7176 u18 18) u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z5177,Z970,Z970⟩,⟨Z2039,(R Z6482 u116 116),Z2039,Z2039⟩,⟨(R u113 Z2955 113),(R (R (R Z7291 u18 18) u82 82) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z276 86),Z4350,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u26 Z1241 26),Z5500,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2186,(R (R (R Z6761 u18 18) u82 82) u116 116),Z2186,Z2186⟩,⟨(R u127 Z3153 127),(R Z7705 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4760,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5867,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7049 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨Z716,(R Z4935 u76 76),Z716,Z716⟩,⟨Z1808,(R (R Z6186 u18 18) u82 82),Z1808,Z1808⟩,⟨Z2750,(R (R (R (R Z7208 u18 18) u82 82) u88 88) u104 104),Z2750,Z2750⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4030,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1020 u82 82) u116 116),Z5239,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2112,Z6572,Z2112,Z2112⟩,⟨Z3008,(R Z7520 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z308 15),Z4486,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1298 26),(R Z5643 u112 112),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2241,(R Z6834 u44 44),Z2241,Z2241⟩,⟨Z3202,(R Z7756 u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z531 15),Z4805,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1490,Z5991,Z1490,Z1490⟩,⟨(R u113 Z2529 113),Z7108,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3327⟩,⟨⟨(R u79 Z742 79),(R Z4999 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1834 36),(R (R Z6210 u18 18) u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 Z2793 102),(R (R Z7226 u18 18) u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3703⟩⟩,⟨⟨⟨Z173,(R Z4098 u76 76),Z173,Z173⟩,⟨(R u86 Z1122 86),Z5300,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2142,(R Z6648 u104 104),Z2142,Z2142⟩,⟨(R u127 Z3056 127),(R (R Z7551 u88 88) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z369,(R Z4660 u112 112),Z369,Z369⟩,⟨(R Z1366 u31 31),(R Z5819 u112 112),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2344,(R Z6868 u104 104),Z2344,Z2344⟩,⟨Z3227,(R Z7795 u116 116),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z621 15),Z4880,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z6040,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u49 Z2547 49),(R Z7154 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3458⟩,⟨⟨(R u15 Z759 15),(R Z5054 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1923,(R (R Z6231 u18 18) u82 82),Z1923,Z1923⟩,⟨(R u127 Z2847 127),(R (R Z7247 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,Z5124,Z941,Z941⟩,⟨Z2015,(R Z6398 u88 88),Z2015,Z2015⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z7279 u18 18) u82 82),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z238 65),Z4194,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1188,(R Z5484 u112 112),Z1188,Z1188⟩,⟨Z2173,(R Z6741 u104 104),Z2173,Z2173⟩,⟨(R Z3119 u116 116),Z7677,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4733 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R Z5847 u112 112),Z1404,Z1404⟩,⟨(R u102 Z2382 102),(R Z7018 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3255 127)⟩,⟨⟨Z694,(R Z4914 u76 76),Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6148,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R (R (R Z7183 u18 18) u44 44) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z978,Z5186,Z978,Z978⟩,⟨(R u36 Z2049 36),Z6536,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2965,(R (R Z7404 u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z284,Z4358,Z284,Z284⟩,⟨Z1277,(R Z5505 u112 112),Z1277,Z1277⟩,⟨(R Z2212 u44 44),(R (R Z6799 u88 88) u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3164 127),(R (R Z7715 u104 104) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z492,Z4765,Z492,Z492⟩,⟨Z1452,Z5907,Z1452,Z1452⟩,⟨(R Z2476 u44 44),Z7057,(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z721,(R Z4959 u76 76),Z721,Z721⟩,⟨(R Z1813 u100 100),(R (R Z6194 u18 18) u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R (R Z7212 u18 18) u82 82) u88 88) u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1044 u22 22),Z5255,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2119,(R Z6583 u44 44),Z2119,Z2119⟩,⟨(R Z3015 u90 90),(R (R Z7526 u44 44) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z331 79),Z4510,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1307 26),Z5650,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6843 u44 44),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3210,(R Z7763 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z556 79),(R Z4809 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1495,(R Z6004 u104 104),Z1495,Z1495⟩,⟨(R u113 Z2533 113),Z7118,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3380⟩,⟨⟨(R u79 Z746 79),(R (R Z5038 u76 76) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,(R (R (R Z6215 u18 18) u44 44) u82 82),Z1871,Z1871⟩,⟨(R u86 Z2797 86),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3719⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4110 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5305,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2146,Z6659,Z2146,Z2146⟩,⟨(R u127 Z3063 127),(R (R (R Z7558 u44 44) u88 88) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z377,Z4684,Z377,Z377⟩,⟨Z1376,Z5825,Z1376,Z1376⟩,⟨Z2349,(R Z6881 u116 116),Z2349,Z2349⟩,⟨(R u63 Z3233 63),(R (R (R Z7824 u44 44) u104 104) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4884,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u86 Z1535 86),Z6068,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2575 113),(R Z7158 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3498⟩,⟨⟨(R u15 Z763 15),Z5065,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1958 102),(R Z6331 u44 44),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2855,(R (R (R Z7252 u18 18) u44 44) u82 82),Z2855,Z2855⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,Z5137,Z951,Z951⟩,⟨(R Z2025 u104 104),(R Z6432 u44 44),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2921 49),(R (R (R Z7283 u18 18) u44 44) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z249,Z4244,Z249,Z249⟩,⟨Z1192,Z5489,Z1192,Z1192⟩,⟨Z2177,(R (R Z6752 u18 18) u82 82),Z2177,Z2177⟩,⟨Z3124,(R Z7690 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),(R Z4744 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1408 26),Z5851,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u102 Z2392 102),(R (R Z7041 u18 18) u82 82),(R u102 Z2392 102),(R u102 Z2392 102)⟩,(R u127 Z3259 127)⟩,⟨⟨Z703,(R Z4920 u76 76),Z703,Z703⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6163,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3976 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z988,Z5191,Z988,Z988⟩,⟨Z2084,Z6547,Z2084,Z2084⟩,⟨(R u26 Z2984 26),(R Z7502 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u102 Z288 102),Z4444,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1285 u90 90),(R Z5594 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2223,(R (R Z6803 u88 88) u116 116),Z2223,Z2223⟩,⟨Z3177,Z7729,Z3177,Z3177⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4772,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1469 u31 31),Z5960,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u49 Z2510 49),(R (R Z7088 u88 88) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z728 15),(R Z4964 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1819 36),(R (R Z6199 u18 18) u82 82),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2781,(R (R Z7216 u18 18) u82 82),Z2781,Z2781⟩,Z3680⟩⟩,⟨⟨⟨Z141,(R Z4054 u76 76),Z141,Z141⟩,⟨(R u86 Z1053 86),Z5289,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2128,Z6607,Z2128,Z2128⟩,⟨(R u63 Z3024 63),(R (R Z7532 u88 88) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4638,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 (R Z1314 u18 18) 26),Z5690,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2319,Z6852,Z2319,Z2319⟩,⟨Z3215,(R Z7778 u104 104),Z3215,Z3215⟩⟩,⟨⟨Z586,Z4832,Z586,Z586⟩,⟨Z1500,(R Z6012 u44 44),Z1500,Z1500⟩,⟨(R u113 Z2537 113),(R Z7130 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3432⟩,⟨⟨(R u79 Z750 79),(R (R Z5043 u76 76) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1896 u38 38),(R (R Z6220 u18 18) u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),(R (R (R Z7235 u18 18) u82 82) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3739⟩⟩,⟨⟨⟨Z194,(R Z4120 u76 76),Z194,Z194⟩,⟨Z1135,Z5310,Z1135,Z1135⟩,⟨Z2156,(R Z6676 u44 44),Z2156,Z2156⟩,⟨(R Z3094 u44 44),Z7643,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z390,Z4706,Z390,Z390⟩,⟨Z1389,(R Z5832 u112 112),Z1389,Z1389⟩,⟨Z2355,(R Z6894 u104 104),Z2355,Z2355⟩,⟨(R u63 Z3238 63),(R Z7829 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4890 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6083 u44 44),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),(R Z7163 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3521⟩,⟨⟨(R u15 Z767 15),Z5070,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1968 102),(R Z6362 u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2875,(R (R (R Z7258 u18 18) u82 82) u104 104),Z2875,Z2875⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,Z5169,Z962,Z962⟩,⟨(R u36 Z2035 36),Z6459,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2946 113),(R (R (R Z7287 u18 18) u82 82) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4318,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u32 Z1202 32),Z5493,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2181,(R (R (R Z6757 u18 18) u82 82) u104 104),Z2181,Z2181⟩,⟨(R u63 Z3128 63),(R Z7698 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z463,(R Z4749 u76 76),Z463,Z463⟩,⟨(R u32 Z1413 32),(R Z5859 u112 112),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2401,(R (R Z7045 u18 18) u82 82),Z2401,Z2401⟩,(R u63 Z3265 63)⟩,⟨⟨Z709,(R Z4930 u76 76),Z709,Z709⟩,⟨(R u102 Z1756 102),(R (R Z6174 u18 18) u82 82),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2739 113),(R (R (R Z7204 u18 18) u82 82) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3998,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1004,(R Z5218 u112 112),Z1004,Z1004⟩,⟨Z2107,Z6555,Z2107,Z2107⟩,⟨Z2997,(R (R Z7515 u88 88) u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4458,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 Z1291 26),(R Z5634 u112 112),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2236,(R Z6826 u116 116),Z2236,Z2236⟩,⟨Z3196,(R Z7738 u116 116),Z3196,Z3196⟩⟩,⟨⟨Z512,Z4782,Z512,Z512⟩,⟨Z1479,(R Z5976 u88 88),Z1479,Z1479⟩,⟨(R u113 Z2525 113),(R (R Z7092 u88 88) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3321⟩,⟨⟨(R u15 Z734 15),(R Z4988 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1825 36),(R (R Z6204 u18 18) u82 82),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u86 Z2788 86),(R (R (R Z7222 u18 18) u44 44) u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3690⟩⟩,⟨⟨⟨Z158,(R Z4072 u76 76),Z158,Z158⟩,⟨Z1075,Z5295,Z1075,Z1075⟩,⟨Z2134,Z6615,Z2134,Z2134⟩,⟨(R u127 Z3045 127),(R Z7542 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z349,Z4652,Z349,Z349⟩,⟨Z1356,(R Z5702 u112 112),Z1356,Z1356⟩,⟨Z2329,(R (R Z6864 u44 44) u104 104),Z2329,Z2329⟩,⟨Z3221,(R Z7787 u44 44),Z3221,Z3221⟩⟩,⟨⟨(R Z590 u44 44),Z4846,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u26 Z1506 26),Z6024,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2542 49),(R Z7134 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3437⟩,⟨⟨(R u79 Z754 79),(R Z5050 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1901 102),(R (R Z6226 u18 18) u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2837 127),(R (R (R Z7241 u18 18) u82 82) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4158,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1168,(R Z5439 u112 112),Z1168,Z1168⟩,⟨Z2165,Z6695,Z2165,Z2165⟩,⟨Z3100,Z7651,Z3100,Z3100⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4716 u112 112),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1394,Z5836,Z1394,Z1394⟩,⟨Z2364,(R (R (R Z6914 u18 18) u82 82) u116 116),Z2364,Z2364⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7837 u116 116),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4897,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1623 32),(R (R Z6104 u18 18) u82 82),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u113 Z2635 113),Z7169,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3550⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5096,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6374 u88 88) u104 104),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2882,(R (R (R Z7265 u18 18) u82 82) u104 104),Z2882,Z2882⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3817,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5101,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1978,(R Z6394 u88 88),Z1978,Z1978⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R (R (R Z7275 u18 18) u82 82) u104 104) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4174 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),Z5452,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2170,(R (R Z6731 u18 18) u82 82),Z2170,Z2170⟩,⟨Z3113,(R Z7669 u104 104),Z3113,Z3113⟩⟩,⟨⟨(R u1 Z426 1),Z4726,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1400 32),(R Z5843 u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u102 Z2379 102),(R Z6955 u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3252 127),(R Z7849 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z690,(R Z4904 u76 76),Z690,Z690⟩,⟨(R u32 (R Z1631 u31 31) 32),Z6139,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u36 Z2666 36),(R (R Z7177 u18 18) u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z975,(R Z5179 u112 112),Z975,Z975⟩,⟨Z2040,(R Z6483 u116 116),Z2040,Z2040⟩,⟨(R u113 Z2956 113),(R (R Z7292 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4353 u112 112),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u26 Z1242 26),Z5502,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2187,(R (R Z6763 u18 18) u82 82),Z2187,Z2187⟩,⟨(R u127 Z3154 127),(R Z7712 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z474,Z4761,Z474,Z474⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5869 u112 112),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7050 u18 18) u82 82) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3270 63)⟩,⟨⟨Z717,(R Z4936 u76 76),Z717,Z717⟩,⟨Z1809,(R (R Z6188 u18 18) u82 82),Z1809,Z1809⟩,⟨Z2753,(R (R (R Z7209 u18 18) u82 82) u88 88),Z2753,Z2753⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4034 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5243 u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2113,(R Z6576 u104 104),Z2113,Z2113⟩,⟨Z3012,(R Z7522 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z309 15),Z4494,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1300 26),(R Z5647 u112 112),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2271,(R Z6836 u116 116),Z2271,Z2271⟩,⟨Z3203,Z7758,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z550 79),Z4806,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,Z5995,Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R Z7111 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3372⟩,⟨⟨(R u79 Z743 79),(R (R Z5032 u76 76) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1837 36),(R (R Z6211 u18 18) u82 82),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u86 Z2794 86),(R (R Z7227 u18 18) u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3706⟩⟩,⟨⟨⟨Z179,(R Z4100 u76 76),Z179,Z179⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5301,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2143,(R Z6652 u104 104),Z2143,Z2143⟩,⟨(R u127 Z3057 127),(R Z7553 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z372,Z4662,Z372,Z372⟩,⟨Z1369,Z5820,Z1369,Z1369⟩,⟨Z2345,(R Z6874 u44 44),Z2345,Z2345⟩,⟨Z3228,(R Z7797 u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z622 15),Z4881,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 Z1516 32),Z6043,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2549 49),(R (R Z7155 u104 104) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3460⟩,⟨⟨(R u15 Z760 15),(R Z5055 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1955 102),(R (R Z6232 u18 18) u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2849 127),(R (R Z7248 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z948,Z5131,Z948,Z948⟩,⟨Z2016,Z6411,Z2016,Z2016⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z7280 u18 18) u82 82) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z239 65),Z4196,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1189,Z5485,Z1189,Z1189⟩,⟨Z2174,(R (R Z6748 u18 18) u82 82),Z2174,Z2174⟩,⟨(R Z3121 u116 116),(R (R Z7679 u44 44) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4734 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z5848 u112 112),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u102 Z2383 102),(R (R Z7038 u18 18) u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3256 127)⟩,⟨⟨Z695,(R Z4916 u76 76),Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6151 u44 44),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),(R (R (R Z7185 u18 18) u82 82) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,(R Z5187 u112 112),Z979,Z979⟩,⟨Z2050,Z6539,Z2050,Z2050⟩,⟨Z2977,(R Z7407 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u86 Z285 86),Z4360,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1280,Z5506,Z1280,Z1280⟩,⟨(R Z2214 u44 44),(R Z6800 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3165 127),(R Z7716 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z503,Z4766,Z503,Z503⟩,⟨Z1464,(R Z5943 u116 116),Z1464,Z1464⟩,⟨(R Z2477 u44 44),Z7071,(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z722,(R Z4961 u76 76),Z722,Z722⟩,⟨(R Z1814 u100 100),(R (R Z6195 u18 18) u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z7213 u18 18) u82 82) u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),Z5256,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2121,(R Z6584 u44 44),Z2121,Z2121⟩,⟨(R Z3016 u90 90),(R Z7527 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z334 79),Z4630,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 (R Z1309 u18 18) 26),Z5651,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6845 u116 116),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3211,Z7765,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z557 79),Z4810,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,Z6007,Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z7119,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3395⟩,⟨⟨(R u79 Z747 79),(R Z5039 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1892 u38 38),(R (R (R Z6216 u18 18) u44 44) u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R (R Z7232 u18 18) u82 82),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3721⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4112 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z5307 u112 112),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2153,(R Z6663 u116 116),Z2153,Z2153⟩,⟨Z3071,(R (R Z7561 u88 88) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z378,(R Z4694 u112 112),Z378,Z378⟩,⟨Z1381,(R Z5828 u112 112),Z1381,Z1381⟩,⟨Z2351,(R Z6882 u116 116),Z2351,Z2351⟩,⟨(R u63 Z3234 63),(R (R Z7825 u44 44) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4885 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1536,Z6071,Z1536,Z1536⟩,⟨(R (R Z2593 u82 82) u116 116),Z7159,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3501⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5066,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u102 Z1959 102),(R Z6332 u44 44),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2859,(R (R Z7253 u18 18) u82 82),Z2859,Z2859⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z952,Z5165,Z952,Z952⟩,⟨(R Z2027 u104 104),(R Z6439 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2932 49),(R (R (R (R Z7284 u18 18) u44 44) u82 82) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z258,Z4245,Z258,Z258⟩,⟨(R u32 Z1199 32),(R Z5490 u112 112),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2178,(R (R Z6753 u18 18) u82 82),Z2178,Z2178⟩,⟨(R u63 Z3125 63),(R Z7692 u44 44),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z455,(R Z4746 u76 76),Z455,Z455⟩,⟨(R u26 Z1410 26),(R Z5853 u112 112),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2393,(R (R Z7042 u18 18) u82 82),Z2393,Z2393⟩,(R u127 Z3260 127)⟩,⟨⟨Z704,(R Z4922 u76 76),Z704,Z704⟩,⟨Z1712,Z6168,Z1712,Z1712⟩,⟨(R u113 Z2732 113),(R (R (R Z7199 u18 18) u82 82) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3978,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z5209,Z989,Z989⟩,⟨Z2089,Z6548,Z2089,Z2089⟩,⟨Z2986,(R Z7503 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4448,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R Z1286 u90 90),Z5595,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2224,(R Z6805 u88 88),Z2224,Z2224⟩,⟨Z3183,(R Z7730 u116 116),Z3183,Z3183⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4777,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1470 u31 31),(R (R Z5963 u18 18) u82 82),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2515 49),(R Z7089 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u15 Z730 15),(R Z4965 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1821 36),(R (R Z6200 u18 18) u82 82),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u102 Z2782 102),(R (R Z7217 u18 18) u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3683⟩⟩,⟨⟨⟨Z146,(R Z4056 u76 76),Z146,Z146⟩,⟨(R u86 Z1057 86),Z5291,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2130,Z6608,Z2130,Z2130⟩,⟨(R u63 Z3025 63),(R (R Z7534 u44 44) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4640,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,Z5692,Z1341,Z1341⟩,⟨Z2326,(R Z6853 u116 116),Z2326,Z2326⟩,⟨Z3216,(R (R Z7779 u104 104) u116 116),Z3216,Z3216⟩⟩,⟨⟨(R Z587 u44 44),(R Z4834 u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z6015,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u113 Z2538 113),Z7131,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3433⟩,⟨⟨(R u79 Z751 79),(R Z5044 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,(R (R (R Z6222 u18 18) u82 82) u116 116),Z1897,Z1897⟩,⟨(R u63 Z2815 63),(R (R Z7236 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4130,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1153 u31 31),Z5311,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2158 u44 44),(R (R Z6679 u44 44) u116 116),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3095 u44 44),(R Z7645 u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4710 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1390,(R Z5833 u112 112),Z1390,Z1390⟩,⟨Z2358,(R (R (R Z6903 u18 18) u82 82) u88 88),Z2358,Z2358⟩,⟨(R u63 Z3239 63),(R (R Z7830 u104 104) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4891,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6087,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),(R Z7165 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3524⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5071,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u102 Z1969 102),(R Z6364 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2878,(R (R (R Z7260 u18 18) u44 44) u82 82),Z2878,Z2878⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z966,Z5173,Z966,Z966⟩,⟨(R u36 Z2036 36),Z6460,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2947 113),(R (R Z7288 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4322,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1205 u22 22),Z5496,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2182,(R (R Z6758 u18 18) u82 82),Z2182,Z2182⟩,⟨(R u63 Z3140 63),(R Z7700 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4750 u76 76),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1414,(R Z5863 u112 112),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3266 63)⟩,⟨⟨Z710,(R Z4932 u76 76),Z710,Z710⟩,⟨(R Z1762 u100 100),(R (R (R Z6178 u18 18) u82 82) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2743 113),(R (R (R Z7205 u18 18) u82 82) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4002,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5219,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2108,(R Z6559 u116 116),Z2108,Z2108⟩,⟨Z3002,(R (R Z7517 u44 44) u88 88),Z3002,Z3002⟩⟩,⟨⟨Z300,Z4460,Z300,Z300⟩,⟨(R u26 Z1292 26),Z5635,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2237,Z6829,Z2237,Z2237⟩,⟨Z3199,(R (R Z7749 u44 44) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z518 15),Z4783,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1480,Z5982,Z1480,Z1480⟩,⟨(R u113 Z2526 113),(R Z7093 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3324⟩,⟨⟨(R u15 Z735 15),(R Z4989 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1828 36),(R (R (R Z6206 u18 18) u82 82) u104 104),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R (R Z7223 u18 18) u82 82),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3694⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4076 u76 76),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u86 Z1110 86),Z5296,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2135,(R Z6619 u116 116),Z2135,Z2135⟩,⟨(R u127 Z3049 127),(R (R (R Z7547 u44 44) u88 88) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z353,(R Z4657 u112 112),Z353,Z353⟩,⟨Z1361,(R Z5704 u112 112),Z1361,Z1361⟩,⟨Z2338,(R Z6865 u104 104),Z2338,Z2338⟩,⟨Z3222,(R (R Z7788 u44 44) u116 116),Z3222,Z3222⟩⟩,⟨⟨(R Z591 u44 44),Z4876,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u26 Z1507 26),Z6031,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2543 49),Z7136,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3439⟩,⟨⟨(R u79 Z755 79),(R (R Z5051 u76 76) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1905 102),(R (R Z6227 u18 18) u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2840 127),(R (R (R Z7243 u18 18) u44 44) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4161,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1174,Z5440,Z1174,Z1174⟩,⟨Z2166,(R Z6703 u116 116),Z2166,Z2166⟩,⟨Z3101,(R Z7653 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4718 u112 112),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5838,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2367,(R (R Z6915 u18 18) u82 82),Z2367,Z2367⟩,⟨(R u127 Z3248 127),Z7839,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,(R Z4898 u112 112),Z671,Z671⟩,⟨(R u32 Z1624 32),Z6123,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2636 113),(R Z7170 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3566⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5097,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z6376 u88 88) u104 104),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2883,(R (R Z7271 u18 18) u82 82),Z2883,Z2883⟩,Z3811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26145 ok26145)
