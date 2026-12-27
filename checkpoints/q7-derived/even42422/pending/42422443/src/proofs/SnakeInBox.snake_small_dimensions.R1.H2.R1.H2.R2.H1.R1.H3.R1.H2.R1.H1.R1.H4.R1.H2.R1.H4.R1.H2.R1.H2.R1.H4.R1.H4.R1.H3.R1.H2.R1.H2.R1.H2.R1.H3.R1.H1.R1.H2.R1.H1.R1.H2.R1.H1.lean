import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s25203 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 107212048072720) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 1080949679992766492) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 765686706665242632) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980549875) (lf 6979780656) (lf 16980549875) (lf 16980549875))) (node (node (lf 9597722763) (lf 1135014320159031342) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865974057385996) (lf 8043618185729653817398) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 119311441649815) (lf 765688909446594572) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067180221) (lf 108864805060676) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10182981046451145187346) (lf 1134986279256260624) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 134153036398740) (lf 972882532268441612) (lf 134153036398740) (lf 134153036398740)) (node (lf 193522637144096) (lf 9002857866071852417044) (lf 193522637144096) (lf 193522637144096)) (lf 3391773)) (node (node (lf 8117414157133615939724) (lf 837769590141796376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980123837) (lf 118760074313784) (lf 16980123837) (lf 16980123837)) (node (lf 15772246187) (lf 120957285662756) (lf 15772246187) (lf 15772246187)) (lf 3408215))) (node (node (node (lf 1597587) (lf 13086916632) (lf 1597587) (lf 1597587)) (node (lf 31339370061861) (lf 7084369471799921393704) (lf 31339370061861) (lf 31339370061861)) (node (lf 129757137633420) (lf 7305757404690416893960) (lf 129757137633420) (lf 129757137633420)) (node (lf 16577781975) (lf 990907372917112880) (lf 16577781975) (lf 16577781975))) (node (node (lf 1171471) (lf 981891933633462330) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 9298276005921082507318) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973385241) (lf 990868890009927692) (lf 5973385241) (lf 5973385241)) (node (lf 1007727) (lf 9002983993249698086980) (lf 1007727) (lf 1007727))) (node (node (lf 963870385950048390) (lf 6862972500923845558288) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558569) (lf 105014366699556) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925315) (lf 8707854076080038838292) (lf 1925315) (lf 1925315)) (lf 3260711)) (node (node (lf 1269911) (lf 1080969471201902616) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 14966898758) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584211023) (lf 1062940778772758566) (lf 7584211023) (lf 7584211023)) (lf 3162467))) (node (node (node (lf 13221601413) (lf 927831143905607708) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 1134999473396285480) (lf 1400875) (lf 1400875)) (node (lf 120410953375891) (lf 120955406614536) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905708437720) (lf 1062957271447273528) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10035244966473436872716) (lf 113262784577614) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 62126769446953) (lf 1116998268757901376) (lf 62126769446953) (lf 62126769446953)) (node (lf 51133398212635) (lf 7969885229540465754124) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105473) (lf 129756868477016) (lf 2105473) (lf 2105473))) (node (node (lf 10537361547) (lf 8855301925681393827856) (lf 10537361547) (lf 10537361547)) (node (lf 67624059232307) (lf 860285396771553322) (lf 67624059232307) (lf 67624059232307)) (node (lf 16443613413) (lf 801730896981262372) (lf 16443613413) (lf 16443613413)) (lf 3506487)) (node (node (lf 270353) (lf 1135043453861691416) (lf 270353) (lf 270353)) (node (lf 1613893) (lf 120959097700444) (lf 1613893) (lf 1613893)) (node (lf 13577312605488510992432) (lf 891806189405798442) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3375481))) (node (node (node (lf 1122313) (lf 963862690173468712) (lf 1122313) (lf 1122313)) (node (lf 4093992997) (lf 864786791604420654) (lf 4093992997) (lf 4093992997)) (node (lf 64327135158293) (lf 90169349013516) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846250203) (lf 8117450201319434911804) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 1080981571400237142) (lf 5570453523) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 860264503768612872) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398294557) (lf 9003074034455920082956) (lf 51133398294557) (lf 51133398294557)) (lf 17248952513)) (node (node (lf 85837127663780156267462668) (lf 1116978477548142616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222026781) (lf 1564720) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642341) (lf 7231970443788607258660) (lf 66528037642341) (lf 66528037642341)) (lf 3178821)) (node (node (lf 11342749829) (lf 8043600157037493141532) (lf 11342749829) (lf 11342749829)) (node (lf 7047159879) (lf 7748299118475156291592) (lf 7047159879) (lf 7047159879)) (node (lf 16846332147) (lf 108863060230186) (lf 16846332147) (lf 16846332147)) (lf 89619861536784)))) (node (node (node (node (lf 1138821) (lf 1080971122617221136) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 9150566931048665137180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906611403) (lf 93467615510536) (lf 15906611403) (lf 15906611403)) (node (lf 16980549861) (lf 1062952873400696880) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476787339) (lf 927848737836482614) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 864791189650931766) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061472918) (lf 846753699786522636) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224653501) (lf 115461874925636) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10537312403) (lf 7084252365015470014480) (lf 10537312403) (lf 10537312403)) (node (lf 30239992635415) (lf 1098983321835044876) (lf 30239992635415) (lf 30239992635415)) (node (lf 942187) (lf 8707745989688981749780) (lf 942187) (lf 942187)) (lf 3408159)) (node (node (lf 270359) (lf 1080963973643681816) (lf 270359) (lf 270359)) (node (lf 1564735) (lf 882810542942093372) (lf 1564735) (lf 1564735)) (node (lf 8389533805) (lf 972867686445547556) (lf 8389533805) (lf 8389533805)) (lf 3391835))) (node (node (node (lf 4630585349) (lf 131954482479128) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 7084387486198430908456) (lf 57728185999397) (lf 57728185999397)) (node (lf 1504262753983447054) (lf 846751503716155400) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 2039929) (lf 129749620686896) (lf 2039929) (lf 2039929))) (node (node (lf 9731956875) (lf 927848738507571264) (lf 9731956875) (lf 9731956875)) (node (lf 7583703087) (lf 8855301948771138011194) (lf 7583703087) (lf 7583703087)) (node (lf 991321) (lf 7231970430594467725324) (lf 991321) (lf 991321)) (node (lf 2105583) (lf 118760544075846) (lf 2105583) (lf 2105583))) (node (node (lf 48932092846101) (lf 9150368766067990708240) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524279136297) (lf 882810541331480612) (lf 66524279136297) (lf 66524279136297)) (node (lf 1597603) (lf 91270471270436) (lf 1597603) (lf 1597603)) (lf 3359023)) (node (node (lf 1564823) (lf 1080977167783411736) (lf 1564823) (lf 1564823)) (node (lf 140750441922748) (lf 14967046232) (lf 140750441922748) (lf 140750441922748)) (node (lf 16175194343) (lf 11140923430) (lf 16175194343) (lf 16175194343)) (lf 3285391))) (node (node (node (lf 1105927) (lf 1080953531236483100) (lf 1105927) (lf 1105927)) (node (lf 102816082649227) (lf 9298239969427482083368) (lf 102816082649227) (lf 102816082649227)) (node (lf 981902380672499858) (lf 972852293282758664) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389615723) (lf 852024) (lf 8389615723) (lf 8389615723))) (node (node (lf 88520417976457) (lf 1080977171206242382) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466419) (lf 9298122889031309770816) (lf 1466419) (lf 1466419)) (node (lf 12765696388745191309338) (lf 115458116829196) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8658067521) (lf 8117540285406610391122) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111123) (lf 1080943082922999824) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 12819185706) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443547813) (lf 11006246948) (lf 16443547813) (lf 16443547813)) (lf 3391803)) (node (node (lf 12953329809) (lf 8043537106642709839900) (lf 12953329809) (lf 12953329809)) (node (lf 1630279) (lf 1099008064269221996) (lf 1630279) (lf 1630279)) (node (lf 140753663541484) (lf 1062942977796014122) (lf 140753663541484) (lf 140753663541484)) (lf 3506553))) (node (node (node (lf 2751602697) (lf 1134999476013858856) (lf 2751602697) (lf 2751602697)) (node (lf 7315365931) (lf 9150449847353957941294) (lf 7315365931) (lf 7315365931)) (node (lf 48933972254741) (lf 9002749775282748817420) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727732084845) (lf 108864268189756) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161191059) (lf 1117024659922944112) (lf 14161191059) (lf 14161191059)) (node (lf 12013838485) (lf 14966390792) (lf 12013838485) (lf 12013838485)) (node (lf 8389369885) (lf 9932505108) (lf 8389369885) (lf 8389369885)) (lf 3285391)) (node (node (lf 103914386186381) (lf 864783491727163416) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860061) (lf 12818645040) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584161833) (lf 9002857874867945439268) (lf 7584161833) (lf 7584161833)) (lf 3375433)) (node (node (lf 1368103) (lf 7084387479601361141788) (lf 1368103) (lf 1368103)) (node (lf 5973254153) (lf 6272631650169745866760) (lf 5973254153) (lf 5973254153)) (node (lf 16309182643) (lf 118758665027626) (lf 16309182643) (lf 16309182643)) (lf 756694357259911184)))) (node (node (node (node (lf 1138823) (lf 89620666875928) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 6715398561528040243240) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832672909) (lf 9127198728) (lf 14832672909) (lf 14832672909)) (node (lf 8121147447) (lf 1098986069003108400) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 1135007172595253302) (lf 1155085) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 9298023804341949300790) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5973401685) (lf 76972793659404) (lf 5973401685) (lf 5973401685)) (node (lf 139104127525053) (lf 129755526299716) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3691192343) (lf 6420223621556246741008) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730988573316399126) (lf 860285395295158292) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1990885) (lf 120956211920916) (lf 1990885) (lf 1990885)) (lf 3178789)) (node (node (lf 188431) (lf 981886979388424216) (lf 188431) (lf 188431)) (node (lf 516143) (lf 1062954528037240892) (lf 516143) (lf 516143)) (node (lf 139104396091621) (lf 765703199339659302) (lf 139104396091621) (lf 139104396091621)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 756694358065217564) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128457) (lf 7896071247040891846696) (lf 57727649128457) (lf 57727649128457)) (node (lf 1071978770998018190) (lf 7748515291257270468616) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66527500640313) (lf 891816085010481208) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11745222795) (lf 981890282822516800) (lf 11745222795) (lf 11745222795)) (node (lf 62126769446959) (lf 9298239979323086733370) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777878) (lf 7305793435686459179020) (lf 1777878) (lf 1777878)) (node (lf 2056431) (lf 134153707094086) (lf 2056431) (lf 2056431))) (node (node (lf 84628054252200188107210760) (lf 8855256889685120040976) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524816023577) (lf 945860936114782244) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047258181) (lf 765702100364902436) (lf 7047258181) (lf 7047258181)) (lf 3244337)) (node (node (lf 2214830105) (lf 136347495596056) (lf 2214830105) (lf 2214830105)) (node (lf 565315) (lf 972892981051457618) (lf 565315) (lf 565315)) (node (lf 16040943791) (lf 846770192460939306) (lf 16040943791) (lf 16040943791)) (lf 3482023))) (node (node (node (lf 10134560903) (lf 1135014318951071772) (lf 10134560903) (lf 10134560903)) (node (lf 1053944579064422562) (lf 8855256906177794457646) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 48933972369477) (lf 666609714423037964) (lf 48933972369477) (lf 48933972369477)) (node (lf 8255266907) (lf 1062968266563715128) (lf 8255266907) (lf 8255266907))) (node (node (lf 87970662170764) (lf 1135020368882270286) (lf 87970662170764) (lf 87970662170764)) (node (lf 12550856883) (lf 9298239982621621616704) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675162) (lf 129751768203276) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056881) (lf 9003002018643323879512) (lf 1056881) (lf 1056881))) (node (node (lf 8043618171440365453450) (lf 9298239956233342550032) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260044443) (lf 105014769811498) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047274535) (lf 1062939679261065252) (lf 7047274535) (lf 7047274535)) (lf 3350935)) (node (node (lf 352291) (lf 7084333436405832597532) (lf 352291) (lf 352291)) (node (lf 1035945575865442498) (lf 6936606350433440595976) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 17181843692) (lf 8117414162626811232298) (lf 17181843692) (lf 17181843692)) (lf 3391869))) (node (node (node (lf 756683911430455428) (lf 927848737299611694) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315267621) (lf 1116988373153251374) (lf 7315267621) (lf 7315267621)) (node (lf 64327672045589) (lf 765688905688498188) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329235005) (lf 118759872987196) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161240211) (lf 756683904919994384) (lf 14161240211) (lf 14161240211)) (node (lf 16443220133) (lf 860280996711710732) (lf 16443220133) (lf 16443220133)) (node (lf 138553297944732) (lf 846758097833099284) (lf 138553297944732) (lf 138553297944732)) (lf 3522833)) (node (node (lf 121508719763613) (lf 1134999473395925016) (lf 121508719763613) (lf 121508719763613)) (node (lf 8389107741) (lf 882810542271004722) (lf 8389107741) (lf 8389107741)) (node (lf 7181262891) (lf 882795693897973796) (lf 7181262891) (lf 7181262891)) (lf 3440975)) (node (node (lf 88859811084653856798556166) (lf 9150422815860589019164) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 7305649318299359805448) (lf 1663051) (lf 1663051)) (node (lf 68727597867093) (lf 1062942977796407338) (lf 68727597867093) (lf 68727597867093)) (lf 878301992559493136)))) (node (node (node (node (lf 1204363) (lf 102265520603160) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 783718699776720936) (lf 57727649128487) (lf 57727649128487)) (node (lf 120959836651660) (lf 9127264264) (lf 120959836651660) (lf 120959836651660)) (node (lf 16712130775) (lf 14764703792) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321394720901) (lf 102265520816186) (lf 86321394720901) (lf 86321394720901)) (node (lf 855780147877691534) (lf 8855401025763917086774) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5973401625) (lf 882782497342423052) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513899808129212) (lf 8707809066472044118084) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429642899) (lf 8855193839290336739344) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974220161190) (lf 12819005460) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990887) (lf 8117513229723985657876) (lf 1990887) (lf 1990887)) (lf 3326245)) (node (node (lf 1319063) (lf 927847081589604376) (lf 1319063) (lf 1319063)) (node (lf 1564847) (lf 107764958167108) (lf 1564847) (lf 1564847)) (node (lf 1135039063399416036) (lf 91266444820518) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473761))) (node (node (node (lf 11074084997) (lf 878301993364799516) (lf 11074084997) (lf 11074084997)) (node (lf 11342758052) (lf 9298023796645367906344) (lf 11342758052) (lf 11342758052)) (node (lf 50033618214931) (lf 108860778528776) (lf 50033618214931) (lf 50033618214931)) (node (lf 141303956283609) (lf 1062952873400696888) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1187857) (lf 1116998271643877440) (lf 1187857) (lf 1187857)) (node (lf 7583703081) (lf 9298086860234290741312) (lf 7583703081) (lf 7583703081)) (node (lf 2031833) (lf 8117450174931155845132) (lf 2031833) (lf 2031833)) (node (lf 2023615) (lf 1062958370959196230) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 7600896307069098344464) (lf 3959660571) (lf 3959660571)) (node (lf 11511308765289750265880) (lf 1062954526426628132) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 7315693605) (lf 93469494558756) (lf 7315693605) (lf 7315693605)) (lf 3309875)) (node (node (lf 2214797329) (lf 1117012562409111576) (lf 2214797329) (lf 2214797329)) (node (lf 1614019) (lf 990910678095855704) (lf 1614019) (lf 1614019)) (node (lf 8855513644349823500462) (lf 1062942977795948586) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277173))) (node (node (node (lf 13355835527) (lf 864783498371137576) (lf 13355835527) (lf 13355835527)) (node (lf 3288686629) (lf 837765193840148526) (lf 3288686629) (lf 3288686629)) (node (lf 64327672045651) (lf 738667308461096972) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599003) (lf 1099008059235991608) (lf 16980599003) (lf 16980599003))) (node (node (lf 1543675923) (lf 136352529055828) (lf 1543675923) (lf 1543675923)) (node (lf 16308986035) (lf 1117024657037197396) (lf 16308986035) (lf 16308986035)) (node (lf 6241869909) (lf 8707836057283482812428) (lf 6241869909) (lf 6241869909)) (lf 17249050865)) (node (node (lf 51131384569877) (lf 864776894657298456) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150619963546) (lf 105015977410608) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577781959) (lf 846766893926121508) (lf 16577781959) (lf 16577781959)) (lf 3473729)) (node (node (lf 1400995) (lf 9297942725255005323292) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 630578721601978376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852679219) (lf 107763548586026) (lf 7852679219) (lf 7852679219)) (lf 3359103))) (node (node (node (lf 92368641532038) (lf 1080959579020197934) (lf 92368641532038) (lf 92368641532038)) (node (lf 4093943821) (lf 9298239972726016966702) (lf 4093943821) (lf 4093943821)) (node (lf 12618104419557713690646) (lf 7231889365801174908940) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 114852675792889672121417788) (lf 972880880585080892) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15944596496403) (lf 864770297587499024) (lf 15944596496403) (lf 15944596496403)) (node (lf 134153036513444) (lf 882810539720867852) (lf 134153036513444) (lf 134153036513444)) (node (lf 193522637176920) (lf 1062930883168108564) (lf 193522637176920) (lf 193522637176920)) (lf 3326229)) (node (node (lf 121508719730829) (lf 95663149137944) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685107357) (lf 105015977410616) (lf 12685107357) (lf 12685107357)) (node (lf 15906726059) (lf 891802893152731172) (lf 15906726059) (lf 15906726059)) (lf 3162451)) (node (node (lf 127005338443943) (lf 8043645193033766928412) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698537163) (lf 747672308155727880) (lf 14698537163) (lf 14698537163)) (node (lf 13724936101522781798484) (lf 107756703383600) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 878304191582781456))))) (node (node (node (node (node (lf 155659) (lf 981874338628845584) (lf 155659) (lf 155659)) (node (lf 6715398561535624495238) (lf 1116978477548601372) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832722117) (lf 6936741458422261956616) (lf 14832722117) (lf 14832722117)) (node (lf 139104933028069) (lf 12616958000) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403029131) (lf 864791194952532022) (lf 10403029131) (lf 10403029131)) (node (lf 11068532865973654683660) (lf 8855274924974350483510) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 135804116164807) (lf 8707628891700623392780) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067049149) (lf 7969885260326791331908) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10182981044251920580612) (lf 6198808649475800924176) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499191) (lf 990896930777956364) (lf 1499191) (lf 1499191)) (node (lf 843877) (lf 7748515297854340235284) (lf 843877) (lf 843877)) (lf 3490077)) (node (node (lf 8117414155484147122316) (lf 864791188308672536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472861) (lf 122610042732600) (lf 139101174472861) (lf 139101174472861)) (node (lf 9224444023324234301610) (lf 11006705700) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 117658683621400) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 8855256902879259574312) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 103363220307976) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 1098993765584617520) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154255887) (lf 1080966176089964602) (lf 3154255887) (lf 3154255887)) (node (lf 3288719401) (lf 7600923351756606799930) (lf 3288719401) (lf 3288719401)) (node (lf 8120901717) (lf 76972793724940) (lf 8120901717) (lf 8120901717)) (node (lf 14093889000144529899582) (lf 8707854102468317904964) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 31337759301653) (lf 7084333429808762830864) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558553) (lf 860285396368900132) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925283) (lf 9003001981259928535060) (lf 1925283) (lf 1925283)) (lf 3309863)) (node (node (lf 1269903) (lf 1116998268757737496) (lf 1269903) (lf 1269903)) (node (lf 96718788228421268288176160) (lf 1062958376529264710) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7584210991) (lf 8117414160427787976742) (lf 7584210991) (lf 7584210991)) (lf 3342691))) (node (node (node (lf 11074183301) (lf 927848736091652124) (lf 11074183301) (lf 11074183301)) (node (lf 3959808043) (lf 8855401018067335692328) (lf 3959808043) (lf 3959808043)) (node (lf 133605092909203) (lf 9127657480) (lf 133605092909203) (lf 133605092909203)) (node (lf 140754200477912) (lf 1098986069003108408) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10035244966473436872712) (lf 963883583041880142) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 62125695639569) (lf 1135012667535818816) (lf 62125695639569) (lf 62125695639569)) (node (lf 67626072694859) (lf 891789699013197836) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658067577) (lf 134154915053656) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550643867) (lf 9150449830861283524624) (lf 12550643867) (lf 12550643867)) (node (lf 32439015923739) (lf 105014769418282) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906676933) (lf 90163711967268) (lf 15906676933) (lf 15906676933)) (lf 3211577)) (node (node (lf 532513) (lf 6420223628153316507676) (lf 532513) (lf 532513)) (node (lf 11953940565910645915652) (lf 1062970471157170268) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13577380161132323242032) (lf 11408965674) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3424633))) (node (node (node (lf 1677795335) (lf 981877088682983464) (lf 1677795335) (lf 1677795335)) (node (lf 2885984269) (lf 7896071250339426730030) (lf 2885984269) (lf 2885984269)) (node (lf 64327672078421) (lf 7969732107153134878732) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846250171) (lf 882808888037507132) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 1117010368419266646) (lf 10134659219) (lf 10134659219)) (node (lf 12685041829) (lf 105012487651336) (lf 12685041829) (lf 12685041829)) (node (lf 68725718605853) (lf 81367618945044) (lf 68725718605853) (lf 68725718605853)) (lf 1157563659344281792)) (node (node (lf 85837127663781805736230924) (lf 1134992876326060056) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723839311931) (lf 115461539381296) (lf 68723839311931) (lf 68723839311931)) (node (lf 8121032805) (lf 103365099356196) (lf 8121032805) (lf 8121032805)) (lf 3260741)) (node (node (lf 15369314469) (lf 8855256896282189807644) (lf 15369314469) (lf 15369314469)) (node (lf 5973270537) (lf 8707529810309797806088) (lf 5973270537) (lf 5973270537)) (node (lf 16443662547) (lf 891806191687614506) (lf 16443662547) (lf 16443662547)) (lf 107212047581200)))) (node (node (node (node (lf 1204357) (lf 1116999919636250640) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 9150666010240467468316) (lf 1384489) (lf 1384489)) (node (lf 14832722061) (lf 765686710423339016) (lf 14832722061) (lf 14832722061)) (node (lf 1135043461982863588) (lf 13153894448) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11476885643) (lf 107214598209590) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810471) (lf 8043645207327418089526) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798001593970114710) (lf 882782497342357516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224522429) (lf 118760409858116) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10537312389) (lf 8855139796094808195088) (lf 10537312389) (lf 10537312389)) (node (lf 65424633258023) (lf 860277698713649172) (lf 65424633258023) (lf 65424633258023)) (node (lf 106994141370981130044981282) (lf 9002893894868871446548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473695)) (node (node (lf 270351) (lf 1116992771199516696) (lf 270351) (lf 270351)) (node (lf 532543) (lf 945860937725395004) (lf 532543) (lf 532543)) (node (lf 139104396091627) (lf 8707836070477622345764) (lf 139104396091627) (lf 139104396091627)) (lf 3473755))) (node (node (node (lf 1409392645) (lf 136350381572120) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 837761895305265192) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998051014) (lf 8707709954294892953608) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528306077785) (lf 8117414167024857743410) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9731956871) (lf 105564055699520) (lf 9731956871) (lf 9731956871)) (node (lf 35737416622121) (lf 9150449853951027707962) (lf 35737416622121) (lf 35737416622121)) (node (lf 729113) (lf 103363488743436) (lf 729113) (lf 729113)) (node (lf 2105567) (lf 120959567364166) (lf 2105567) (lf 2105567))) (node (node (lf 48932092846089) (lf 9297942718657935556624) (lf 48932092846089) (lf 48932092846089)) (node (lf 66524279136281) (lf 891817740586237988) (lf 66524279136281) (lf 66524279136281)) (node (lf 8929278100447367282850) (lf 747687705076613156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408175)) (node (node (lf 1564815) (lf 1117005965339246616) (lf 1564815) (lf 1564815)) (node (lf 1153027620231151776) (lf 1564776) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175194319) (lf 129753513033766) (lf 16175194319) (lf 16175194319)) (lf 3375473))) (node (node (node (lf 2617319431) (lf 1080971123422527516) (lf 2617319431) (lf 2617319431)) (node (lf 129205167055019) (lf 6863008546213539004462) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089988771729391762) (lf 8707836055084459556872) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389615707) (lf 15838576696) (lf 8389615707) (lf 8389615707))) (node (node (lf 720655664502898824) (lf 1080977173353726030) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11289668611578869858322) (lf 8855419045659984740416) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510733439179) (lf 118756651761676) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034801) (lf 9002984000946279481426) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627467) (lf 1134986279256752144) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648939) (lf 945860936517435434) (lf 103916399648939) (lf 103916399648939)) (node (lf 15369543845) (lf 945846087204601892) (lf 15369543845) (lf 15369543845)) (lf 3473723)) (node (node (lf 105563922071696) (lf 8855193845887406506012) (lf 105563922071696) (lf 105563922071696)) (node (lf 5839118407) (lf 6051162634893771505672) (lf 5839118407) (lf 5839118407)) (node (lf 16175186156) (lf 7231970447087142141994) (lf 16175186156) (lf 16175186156)) (lf 3187075))) (node (node (node (lf 2751668233) (lf 878301994572759086) (lf 2751668233) (lf 2751668233)) (node (lf 7315218445) (lf 9298023799943902789678) (lf 7315218445) (lf 7315218445)) (node (lf 64327403610133) (lf 6272640659568023879692) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926889558125) (lf 8117459208518689669180) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013723795) (lf 1117024662070427760) (lf 12013723795) (lf 12013723795)) (node (lf 16443138213) (lf 1062954524547579912) (lf 16443138213) (lf 16443138213)) (node (lf 16980353243) (lf 945837291111579668) (lf 16980353243) (lf 16980353243)) (lf 3375377)) (node (node (lf 88521223348365) (lf 92364614205464) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362575901) (lf 129755190755376) (lf 4362575901) (lf 4362575901)) (node (lf 8121032745) (lf 7305793448880598712356) (lf 8121032745) (lf 8121032745)) (lf 3162443)) (node (node (lf 56628540203047) (lf 7600896313666168111132) (lf 56628540203047) (lf 56628540203047)) (node (lf 7046995977) (lf 738665108900970504) (lf 7046995977) (lf 7046995977)) (node (lf 9224480056519836713138) (lf 11409358890) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 878294295977984016)))) (node (node (node (node (lf 1204359) (lf 107212852920344) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 6862972514117985091624) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906414733) (lf 972852292208689160) (lf 15906414733) (lf 15906414733)) (node (lf 7986667575) (lf 13288128560) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946296333) (lf 864793393975787578) (lf 1946296333) (lf 1946296333)) (node (lf 96218744414351) (lf 1080963973643927606) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106603545) (lf 1062926485121531916) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445872513900345131228) (lf 134153572876356) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5838675991) (lf 6715371526736136437776) (lf 5838675991) (lf 5838675991)) (node (lf 135801968418983) (lf 105013293023252) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876163) (lf 9932963860) (lf 1876163) (lf 1876163)) (lf 3195173)) (node (node (lf 516111) (lf 1080966172666970136) (lf 516111) (lf 516111)) (node (lf 1581247) (lf 1098983325056270396) (lf 1581247) (lf 1581247)) (node (lf 16175177957) (lf 6936741474914936373286) (lf 16175177957) (lf 16175177957)) (lf 3375457))) (node (node (node (lf 4630814725) (lf 878294296783290396) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999369) (lf 8043645199630836695080) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 7969876220142187741192) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 113643749955258445950812216) (lf 12616958008) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892706443) (lf 981891934036115520) (lf 13892706443) (lf 13892706443)) (node (lf 62125695688721) (lf 927847081992372288) (lf 62125695688721) (lf 62125695688721)) (node (lf 16644776150) (lf 107761535320076) (lf 16644776150) (lf 16644776150)) (node (lf 2056415) (lf 8117540278809540624454) (lf 2056415) (lf 2056415))) (node (node (lf 84628054252200188107194376) (lf 9150404794865009737744) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 66524279021593) (lf 972882533879054372) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047258149) (lf 6936741473815424745508) (lf 7047258149) (lf 7047258149)) (lf 3162419)) (node (node (lf 2214830097) (lf 138546787287064) (lf 2214830097) (lf 2214830097)) (node (lf 581699) (lf 990907379560972370) (lf 581699) (lf 581699)) (node (lf 16040911055) (lf 882798990016774186) (lf 16040911055) (lf 16040911055)) (lf 3506545))) (node (node (node (lf 11208302727) (lf 783718705078321192) (lf 11208302727) (lf 11208302727)) (node (lf 1053937981793255562) (lf 9150404811357684154414) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327403610195) (lf 7969660049559096819724) (lf 64327403610195) (lf 64327403610195)) (node (lf 8255135803) (lf 1062970465587003448) (lf 8255135803) (lf 8255135803))) (node (node (lf 87970662170760) (lf 117660831105108) (lf 87970662170760) (lf 87970662170760)) (node (lf 12282388627) (lf 9298276011418640646208) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029609626) (lf 134149814779916) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969217) (lf 1062968266563846232) (lf 8657969217) (lf 8657969217))) (node (node (lf 1286173) (lf 9298275985030361579536) (lf 1286173) (lf 1286173)) (node (lf 7010609527555859234970) (lf 1062954526829281322) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7449927719) (lf 1098968476816900132) (lf 7449927719) (lf 7449927719)) (lf 3375425)) (node (node (lf 417827) (lf 783712102706954268) (lf 417827) (lf 417827)) (node (lf 963883583311200390) (lf 7231754255613330292744) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990771) (lf 846770195413827626) (lf 1990771) (lf 1990771)) (lf 3416479))) (node (node (node (lf 79174032212100) (lf 107214061338670) (lf 79174032212100) (lf 79174032212100)) (node (lf 4094042125) (lf 1135002771931168814) (lf 4094042125) (lf 4094042125)) (node (lf 64327135043605) (lf 6567806579146423091212) (lf 64327135043605) (lf 64327135043605)) (node (lf 68726792364093) (lf 12617318460) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161436819) (lf 783705503086870544) (lf 14161436819) (lf 14161436819)) (node (lf 16443220117) (lf 860285394758287372) (lf 16443220117) (lf 16443220117)) (node (lf 1827035) (lf 882786895388934164) (lf 1827035) (lf 1827035)) (lf 3178773)) (node (node (lf 103914386137229) (lf 819750793317302296) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559227) (lf 972882534818578482) (lf 12953559227) (lf 12953559227)) (node (lf 16040960235) (lf 8707745998485074772004) (lf 16040960235) (lf 16040960235)) (lf 3457359)) (node (node (lf 88859811120682653817520134) (lf 9297996768450533867548) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328513094792527882) (lf 90169080578056) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13724936103172250681444) (lf 1098971775352242218) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 837748699420712976)))) (node (node (node (node (lf 1335435) (lf 105564055535640) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 8855220874082240544808) (lf 31338833174537) (lf 31338833174537)) (node (lf 129755929673868) (lf 74773770469384) (lf 129755929673868) (lf 129755929673868)) (node (lf 16712130743) (lf 852016) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940485) (lf 107214866645050) (lf 9731940485) (lf 9731940485)) (node (lf 1071961176664260774) (lf 9298140897932261146678) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526426882073) (lf 891789696731381772) (lf 66526426882073) (lf 66526426882073)) (node (lf 1056891) (lf 9002956971651933814852) (lf 1056891) (lf 1056891))) (node (node (lf 12282159239) (lf 9150341744470226436112) (lf 12282159239) (lf 12282159239)) (node (lf 1107989974220161174) (lf 972882532805312532) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892547) (lf 9002956945263654748180) (lf 1892547) (lf 1892547)) (lf 3162407)) (node (node (lf 1319055) (lf 105558753935384) (lf 1319055) (lf 1319055)) (node (lf 1581121) (lf 1062957277017636932) (lf 1581121) (lf 1581121)) (node (lf 1957999) (lf 11140530214) (lf 1957999) (lf 1957999)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 837759151358033948) (lf 13221568645) (lf 13221568645)) (node (lf 92919873962120) (lf 981877083783987240) (lf 92919873962120) (lf 92919873962120)) (node (lf 102158438002440724053245970) (lf 7969885227341442498568) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153058410315284696) (lf 13153894456) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 26939175837705) (lf 1116999922857476160) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477585) (lf 963875879145603136) (lf 4362477585) (lf 4362477585)) (node (lf 1794139) (lf 882782499758440460) (lf 1794139) (lf 1794139)) (node (lf 1958111) (lf 120959835799626) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 8855274904083629555728) (lf 6107144219) (lf 6107144219)) (node (lf 11511308769138242289688) (lf 1098983323445657636) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 7852564549) (lf 7969759141945038684196) (lf 7852564549) (lf 7852564549)) (lf 3326259)) (node (node (lf 4362346521) (lf 1135026961187029016) (lf 4362346521) (lf 4362346521)) (node (lf 1630403) (lf 118760074444888) (lf 1630403) (lf 1630403)) (node (lf 1974385) (lf 6936777505910978658346) (lf 1974385) (lf 1974385)) (lf 3309941))) (node (node (node (lf 11208417415) (lf 878307491728326696) (lf 11208417415) (lf 11208417415)) (node (lf 4094042155) (lf 8855274920576303972398) (lf 4094042155) (lf 4094042155)) (node (lf 51132995624981) (lf 6936714439023520940044) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980598971) (lf 7305793462074738245692) (lf 16980598971) (lf 16980598971))) (node (node (lf 1812111379) (lf 138551552344148) (lf 1812111379) (lf 1812111379)) (node (lf 16308920467) (lf 1135043453861691476) (lf 16308920467) (lf 16308920467)) (node (lf 8389369947) (lf 9002983962463372509196) (lf 8389369947) (lf 8389369947)) (lf 17249050817)) (node (node (lf 85837127537679366701088780) (lf 85767544340504) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 107764957872176) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781927) (lf 11006312484) (lf 16577781927) (lf 16577781927)) (lf 3506497)) (node (node (lf 1466531) (lf 6863008536317934354460) (lf 1466531) (lf 1466531)) (node (lf 5973270597) (lf 8707493781512778776584) (lf 5973270597) (lf 5973270597)) (node (lf 8255332403) (lf 882798992432857130) (lf 8255332403) (lf 8255332403)) (lf 3383707))) (node (node (node (lf 92368641532036) (lf 1080971124630487086) (lf 92368641532036) (lf 92368641532036)) (node (lf 7315365925) (lf 9298276001523035996206) (lf 7315365925) (lf 7315365925)) (node (lf 119311441748167) (lf 7305676342096147333132) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792886373586534460) (lf 9002983988851651575868) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 46730922074131) (lf 79170474541072) (lf 46730922074131) (lf 46730922074131)) (node (lf 134153036513428) (lf 891817738975625228) (lf 134153036513428) (lf 134153036513428)) (node (lf 193520221224992) (lf 1098959680723943444) (lf 193520221224992) (lf 193520221224992)) (lf 3375385)) (node (node (lf 6936696433977169445004) (lf 1080959575597105176) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16980091067) (lf 107764957872184) (lf 16980091067) (lf 16980091067)) (node (lf 16040943819) (lf 8707755005684329529380) (lf 16040943819) (lf 16040943819)) (lf 3227987)) (node (node (lf 100616656707719) (lf 8855301932278463594524) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893197963) (lf 747672308692598792) (lf 13893197963) (lf 13893197963)) (node (lf 13724936103172250566740) (lf 108856349229104) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 864780748316999696))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 981891930814890000) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 1134992876326518812) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906463941) (lf 7231889363602151653384) (lf 15906463941) (lf 15906463941)) (node (lf 16980582645) (lf 972880879511109680) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476770955) (lf 878307492667850806) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 9150422830154240180278) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571270) (lf 9002776796880513089548) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224719085) (lf 8117459212916736180292) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182981046450943836164) (lf 6420169578360718196752) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 105012756545548) (lf 31339772796967) (lf 31339772796967)) (node (lf 942181) (lf 7969876226739257507860) (lf 942181) (lf 942181)) (lf 3522845)) (node (node (lf 8117414157133615890572) (lf 100061195714584) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16980091037) (lf 120959097602104) (lf 16980091037) (lf 16980091037)) (node (lf 1941613) (lf 129753378816036) (lf 1941613) (lf 1941613)) (lf 3490135))) (node (node (node (lf 1409359877) (lf 117660831105048) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128485) (lf 9150404808059149271080) (lf 57727649128485) (lf 57727649128485)) (node (lf 43435743043599) (lf 7969840191345168711688) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577650871) (lf 1062968266563715120) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301739535) (lf 1135009371618508858) (lf 5301739535) (lf 5301739535)) (node (lf 4362477615) (lf 864793388674187322) (lf 4362477615) (lf 4362477615)) (node (lf 5973385241) (lf 1062926485121597452) (lf 5973385241) (lf 5973385241)) (node (lf 2105595) (lf 1062957271447568452) (lf 2105595) (lf 2105595))) (node (node (lf 31337759285257) (lf 783705505637187600) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023607) (lf 105014366765092) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990851) (lf 1062930883168501780) (lf 1990851) (lf 1990851)) (lf 3162411)) (node (node (lf 1564827) (lf 1135012667535654936) (lf 1564827) (lf 1564827)) (node (lf 96718788228421268019740704) (lf 972888583004946506) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449731119) (lf 8707709970787567370278) (lf 7449731119) (lf 7449731119)) (lf 3211625))) (node (node (node (lf 13221666949) (lf 107212853379100) (lf 13221666949) (lf 13221666949)) (node (lf 32438747488267) (lf 8855419032465845207080) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361344659) (lf 129751499767816) (lf 133605361344659) (lf 133605361344659)) (node (lf 140754200461528) (lf 13288128568) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10035244966473436856328) (lf 981897979403911246) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 62126769446929) (lf 8855401031261475225664) (lf 62126769446929) (lf 62126769446929)) (node (lf 12765696388745191374922) (lf 8707754992490189996044) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8658067569) (lf 15838576744) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698127515) (lf 9298023783451228373008) (lf 14698127515) (lf 14698127515)) (node (lf 67623924949035) (lf 860290894329774122) (lf 67623924949035) (lf 67623924949035)) (node (lf 15906676901) (lf 846766893926055972) (lf 15906676901) (lf 15906676901)) (lf 3277113)) (node (node (lf 10805813393) (lf 7084306414808068325404) (lf 10805813393) (lf 10805813393)) (node (lf 15369543813) (lf 1098999268176199772) (lf 15369543813) (lf 15369543813)) (node (lf 13577380161132323209264) (lf 972870983906426922) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 1080956280485314600) (lf 22541666230281) (lf 22541666230281)) (node (lf 7315218469) (lf 8043645202929371578414) (lf 7315218469) (lf 7315218469)) (node (lf 51133264076821) (lf 738667311682322444) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846119099) (lf 8707746011679214305340) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 1080983768276009050) (lf 10403094675) (lf 10403094675)) (node (lf 12685041813) (lf 882810539452432392) (lf 12685041813) (lf 12685041813)) (node (lf 8389369941) (lf 846758097833033748) (lf 8389369941) (lf 8389369941)) (lf 3162371)) (node (node (lf 86322065875085) (lf 783718697226534936) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124061) (lf 118760074313776) (lf 4094124061) (lf 4094124061)) (node (lf 8121098345) (lf 8117414159328276348964) (lf 8121098345) (lf 8121098345)) (lf 3293509)) (node (node (lf 15369281669) (lf 9150404801462079504412) (lf 15369281669) (lf 15369281669)) (node (lf 7047012361) (lf 9002677715489687502856) (lf 7047012361) (lf 7047012361)) (node (lf 16577880275) (lf 8707755008982864412714) (lf 16577880275) (lf 16577880275)) (lf 734172510832263184)))) (node (node (node (node (lf 1335429) (lf 1134996725959720976) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 9298239962830412316700) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906463885) (lf 8707628889501600137224) (lf 15906463885) (lf 15906463885)) (node (lf 2023543) (lf 945863679390810160) (lf 2023543) (lf 2023543))) (node (node (lf 13624500363) (lf 1080963977066709046) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122169894) (lf 8855301946572114755638) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1777753) (lf 9395634188) (lf 1777753) (lf 1777753)) (node (lf 139104664527037) (lf 120959433146436) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85771907383428) (lf 9150287701274697891856) (lf 85771907383428) (lf 85771907383428)) (node (lf 93696104730989123407855638) (lf 860280997248581652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892581) (lf 8117459186528457113620) (lf 1892581) (lf 1892581)) (lf 3490079)) (node (node (lf 221207) (lf 864793387331960856) (lf 221207) (lf 221207)) (node (lf 516155) (lf 972882535489667132) (lf 516155) (lf 516155)) (node (lf 16175177963) (lf 1062939679261524004) (lf 16175177963) (lf 16175177963)) (lf 3490139))) (node (node (node (lf 4630618117) (lf 136352529055768) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061833) (lf 8855274917277769089064) (lf 31339370061833) (lf 31339370061833)) (node (lf 999912930287337614) (lf 7305793433487435923464) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528306077753) (lf 118759201898546) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745239183) (lf 107215269298240) (lf 11745239183) (lf 11745239183)) (node (lf 26941189333009) (lf 9298023806540972556346) (lf 26941189333009) (lf 26941189333009)) (node (lf 8120901657) (lf 846753702739410956) (lf 8120901657) (lf 8120901657)) (node (lf 2105535) (lf 13288407110) (lf 2105535) (lf 2105535))) (node (node (lf 84628054144109948558278664) (lf 6863008529720864587792) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35737953443865) (lf 909832139095752740) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876069) (lf 8707610890496253411364) (lf 1876069) (lf 1876069)) (lf 3457327)) (node (node (lf 8191210140627507527822) (lf 119852807913496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 140750441922720) (lf 1826920) (lf 140750441922720) (lf 140750441922720)) (node (lf 16175194287) (lf 1062940778773151782) (lf 16175194287) (lf 16175194287)) (lf 3408241))) (node (node (node (lf 4765048839) (lf 1116999920441557020) (lf 4765048839) (lf 4765048839)) (node (lf 129205167022219) (lf 7084369475098456277038) (lf 129205167022219) (lf 129205167022219)) (node (lf 1089990970752647314) (lf 1062924286098735112) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615675) (lf 1098993765584617528) (lf 8389615675) (lf 8389615675))) (node (node (lf 720655664502898824) (lf 1117005970372755534) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11289920813158002606098) (lf 9150566950839874437184) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675210) (lf 120955675049996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056889) (lf 8707854110164899299410) (lf 1056889) (lf 1056889))) (node (node (lf 14698111115) (lf 9150548910053085855760) (lf 14698111115) (lf 14698111115)) (node (lf 103916399583387) (lf 972882534281707562) (lf 103916399583387) (lf 103916399583387)) (node (lf 1099008066820014244) (lf 972867685371478052) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3506491)) (node (node (lf 303139) (lf 9297915703657241051164) (lf 303139) (lf 303139)) (node (lf 47834057990151) (lf 6272523563778688778248) (lf 47834057990151) (lf 47834057990151)) (node (lf 140753663541484) (lf 103365502009386) (lf 140753663541484) (lf 140753663541484)) (lf 3219847))) (node (node (node (lf 92918464454791) (lf 864786796906020910) (lf 92918464454791) (lf 92918464454791)) (node (lf 4094042149) (lf 981880382318870574) (lf 4094042149) (lf 4094042149)) (node (lf 64327672045637) (lf 747674507178983436) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329366109) (lf 891816087292264508) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161207443) (lf 1135043456478969976) (lf 14161207443) (lf 14161207443)) (node (lf 16443138197) (lf 860268902083624972) (lf 16443138197) (lf 16443138197)) (node (lf 14832853149) (lf 972858889278455828) (lf 14832853149) (lf 14832853149)) (lf 3457297)) (node (node (lf 121506840682645) (lf 1080956277062172696) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389140541) (lf 134153237332016) (lf 8389140541) (lf 8389140541)) (node (lf 108807751488355205487820840) (lf 107763145932836) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3244363)) (node (node (lf 56628540137479) (lf 837755298235498524) (lf 56628540137479) (lf 56628540137479)) (node (lf 7047159817) (lf 738665109437841416) (lf 7047159817) (lf 7047159817)) (node (lf 2007157) (lf 129753781469226) (lf 2007157) (lf 2007157)) (lf 783715955024183312)))) (node (node (node (node (lf 1335431) (lf 92369915805720) (lf 1335431) (lf 1335431)) (node (lf 31339370061863) (lf 7084333443002902364200) (lf 31339370061863) (lf 31339370061863)) (node (lf 15906611341) (lf 74773770403848) (lf 15906611341) (lf 15906611341)) (node (lf 16712130803) (lf 14093533232) (lf 16712130803) (lf 16712130803))) (node (node (lf 86321394720907) (lf 878307492936286266) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971431) (lf 1116992771199762486) (lf 131403384971431) (lf 131403384971431)) (node (lf 729175) (lf 7231925394598193938444) (lf 729175) (lf 729175)) (node (lf 9445872513900345131196) (lf 7969939303522319876164) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5838921751) (lf 6862945479326081286160) (lf 5838921751) (lf 5838921751)) (node (lf 135801968320663) (lf 860290892853379092) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876131) (lf 129752305074196) (lf 1876131) (lf 1876131)) (lf 3260709)) (node (node (lf 10551816850932691550222) (lf 1116994970222805016) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1564859) (lf 891820491177246788) (lf 1564859) (lf 1564859)) (node (lf 16980517101) (lf 91263223595046) (lf 16980517101) (lf 16980517101)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 783715955829489692) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 8855301938875533361192) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728595) (lf 8707745983091911983112) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445145505848) (lf 972880879511109688) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11745222791) (lf 1080969474624847936) (lf 11745222791) (lf 11745222791)) (node (lf 4362477609) (lf 8855365002464456196160) (lf 4362477609) (lf 4362477609)) (node (lf 16644776150) (lf 7748515293456293724172) (lf 16644776150) (lf 16644776150)) (node (lf 2056383) (lf 972886378143219782) (lf 2056383) (lf 2056383))) (node (node (lf 1269787) (lf 9297978747454954586128) (lf 1269787) (lf 1269787)) (node (lf 11511056563710617518104) (lf 990896932388569124) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 7852630117) (lf 7231889378995314442276) (lf 7852630117) (lf 7852630117)) (lf 3195187)) (node (node (lf 4362346525) (lf 1080981565829988376) (lf 4362346525) (lf 4362346525)) (node (lf 614467) (lf 115461539561554) (lf 614467) (lf 614467)) (node (lf 16040911023) (lf 11408900138) (lf 16040911023) (lf 16040911023)) (lf 3539313))) (node (node (node (lf 13355786375) (lf 819747502097350696) (lf 13355786375) (lf 13355786375)) (node (lf 1053944578863022218) (lf 9297978763947629002798) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48933972369429) (lf 6272631652368769122316) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980599027) (lf 1098999263142838328) (lf 16980599027) (lf 16980599027))) (node (node (lf 87970662154376) (lf 119859854393428) (lf 87970662154376) (lf 87970662154376)) (node (lf 16308953267) (lf 9150666037728258162766) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956382669815962) (lf 8117540246923703418892) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056833) (lf 9003074076237361938520) (lf 1056833) (lf 1056833))) (node (node (lf 33537050976269) (lf 783712100156669976) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029098) (lf 1098983323848310826) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911047) (lf 7231925407792333471780) (lf 16040911047) (lf 16040911047)) (lf 3408193)) (node (node (lf 1351843) (lf 8855220867485170778140) (lf 1351843) (lf 1351843)) (node (lf 1035941177349128326) (lf 7305541231908302716936) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986913395) (lf 8707709972986590625834) (lf 7986913395) (lf 7986913395)) (lf 3506557))) (node (node (node (lf 756683911430455428) (lf 963877534318641198) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315365937) (lf 8855419035764380090414) (lf 7315365937) (lf 7315365937)) (node (lf 1761367) (lf 765688906225369100) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 129754989428796) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7748434236364146507923) (lf 819734300642705424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443023509) (lf 105012756152332) (lf 16443023509) (lf 16443023509)) (node (lf 1827031) (lf 945837291111645204) (lf 1827031) (lf 1827031)) (lf 3277077)) (node (node (lf 121506572181645) (lf 837765192095219736) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187741) (lf 990896933328093234) (lf 106115557187741) (lf 106115557187741)) (node (lf 16846266603) (lf 108862657576996) (lf 16846266603) (lf 16846266603)) (lf 3490127)) (node (node (lf 100617059377319) (lf 7600923335263932383260) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328519691862294538) (lf 738665112659066888) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13724936103172250681428) (lf 882803388063301680) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 837759150552727568)))) (node (node (node (node (lf 1597579) (lf 107215269134360) (lf 1597579) (lf 1597579)) (node (lf 57728185999399) (lf 9150368779262130241576) (lf 57728185999399) (lf 57728185999399)) (node (lf 129757137682572) (lf 1062924286098341896) (lf 129757137682572) (lf 129757137682572)) (node (lf 16577880279) (lf 15838576688) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537279629) (lf 963877535123947578) (lf 10537279629) (lf 10537279629)) (node (lf 1071961176664260750) (lf 9150666024534118629430) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 729173) (lf 9395699724) (lf 729173) (lf 729173)) (node (lf 1056879) (lf 8117540277710028996676) (lf 1056879) (lf 1056879))) (node (node (lf 14429642887) (lf 9297915697060171284496) (lf 14429642887) (lf 14429642887)) (node (lf 1107989974220062870) (lf 105013293416468) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1892515) (lf 8707836061681529323540) (lf 1892515) (lf 1892515)) (lf 3211559)) (node (node (lf 1564833) (lf 963875879145439256) (lf 1564833) (lf 1564833)) (node (lf 35738222010417) (lf 1098986074036666436) (lf 35738222010417) (lf 35738222010417)) (node (lf 7584211051) (lf 972868784883171366) (lf 7584211051) (lf 7584211051)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 864780749122306076) (lf 10000375941) (lf 10000375941)) (node (lf 11342758024) (lf 1080956277062533160) (lf 11342758024) (lf 11342758024)) (node (lf 102158438020455122562727954) (lf 8707754990291166740488) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140754200477940) (lf 945863679390810168) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 82208726765350394861289480) (lf 1135012670153392192) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7583834161) (lf 981890277923520576) (lf 7583834161) (lf 7583834161)) (node (lf 51133398278219) (lf 8707745985290935238668) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958079) (lf 120960372670546) (lf 1958079) (lf 1958079))) (node (node (lf 6107389979) (lf 9150422809263519252496) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 12819152934) (lf 1531963) (lf 1531963)) (node (lf 7852564517) (lf 765702103586127908) (lf 7852564517) (lf 7852564517)) (lf 3359031)) (node (node (lf 270361) (lf 1117024657037197336) (lf 270361) (lf 270361)) (node (lf 1663171) (lf 1062968272133914712) (lf 1663171) (lf 1663171)) (node (lf 62129722695729) (lf 846770192461004842) (lf 62129722695729) (lf 62129722695729)) (lf 3342709))) (node (node (node (lf 13355901063) (lf 927848736896958504) (lf 13355901063) (lf 13355901063)) (node (lf 3288686605) (lf 9150422825756193669166) (lf 3288686605) (lf 3288686605)) (node (lf 64327135158341) (lf 7231862344203410636812) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315739) (lf 107764756545596) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 981902379597906006) (lf 3422724115) (lf 3422724115)) (node (lf 102816619585683) (lf 9150666042126304673878) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241869853) (lf 1062926485121990668) (lf 6241869853) (lf 6241869853)) (lf 17249018097)) (node (node (lf 85837127663781805736280084) (lf 981870486713761816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 108864469516336) (lf 1548349) (lf 1548349)) (node (lf 15503777959) (lf 90166933258276) (lf 15503777959) (lf 15503777959)) (lf 3522881)) (node (node (lf 1351717) (lf 7084369465202851627036) (lf 1351717) (lf 1351717)) (node (lf 7047012421) (lf 666607514862911496) (lf 7047012421) (lf 7047012421)) (node (lf 7718199347) (lf 8707746001783609655338) (lf 7718199347) (lf 7718199347)) (lf 3506559))) (node (node (node (lf 5033271307) (lf 1116988376039227438) (lf 5033271307) (lf 5033271307)) (node (lf 7315169293) (lf 7084387493895012302902) (lf 7315169293) (lf 7315169293)) (node (lf 135804250415315) (lf 93467883945996) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245805) (lf 1062952873401057340) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 46731190542357) (lf 1080943082922508304) (lf 46731190542357) (lf 46731190542357)) (node (lf 134152365310100) (lf 909832137485139980) (lf 134152365310100) (lf 134152365310100)) (node (lf 1585337443753328672) (lf 7231970434992514236436) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3424537)) (node (node (lf 8117288054694580748428) (lf 1116988373152940056) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100906021021) (lf 1564728) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040943787) (lf 115459727441956) (lf 16040943787) (lf 16040943787)) (lf 3293523)) (node (node (lf 127005875314855) (lf 9150449837458353291292) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772377291) (lf 747672311913824264) (lf 15772377291) (lf 15772377291)) (node (lf 139104933028083) (lf 458800) (lf 139104933028083) (lf 139104933028083)) (lf 878307490117713936))))) (node (node (node (node (node (lf 1106053) (lf 1080953530431176720) (lf 1106053) (lf 1106053)) (node (lf 8486322021408760414342) (lf 8855419025868775440412) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13624713357) (lf 7305676339897124077576) (lf 13624713357) (lf 13624713357)) (node (lf 16712114405) (lf 990895278289027120) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624254603) (lf 927841589735833654) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349415) (lf 9297996782744185028662) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798002144061571222) (lf 76969572433932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224653533) (lf 8707755023276515573828) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10182981046451145187332) (lf 6715317483540607893520) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 65424767508519) (lf 1062954524816015372) (lf 65424767508519) (lf 65424767508519)) (node (lf 942183) (lf 8117450179329202356244) (lf 942183) (lf 942183)) (lf 3359007)) (node (node (lf 270363) (lf 981884780365135896) (lf 270363) (lf 270363)) (node (lf 1135012671898730652) (lf 129755190755384) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68727060930667) (lf 134151425392676) (lf 68727060930667) (lf 68727060930667)) (lf 3359067))) (node (node (node (lf 2483101701) (lf 131952334995480) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 9297978760649094119464) (lf 31338833158153) (lf 31338833158153)) (node (lf 1504262753983479822) (lf 8117414143935113560072) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 9150697582724241866934) (lf 1098999263142838320) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301985295) (lf 927847087293972544) (lf 5301985295) (lf 5301985295)) (node (lf 3288719377) (lf 7896071256936496496698) (lf 3288719377) (lf 3288719377)) (node (lf 66526426865689) (lf 1098955282677432332) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105591) (lf 115462009143366) (lf 2105591) (lf 2105591))) (node (node (lf 48929945329673) (lf 8855220860888101011472) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772715033) (lf 860290893927120932) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990819) (lf 6936723459416915230756) (lf 1990819) (lf 1990819)) (lf 3391789)) (node (node (lf 1237135) (lf 113255335444504) (lf 1237135) (lf 1237135)) (node (lf 106115624304800) (lf 14094426194) (lf 106115624304800) (lf 106115624304800)) (node (lf 16175194347) (lf 118758396592166) (lf 16175194347) (lf 16175194347)) (lf 3260777))) (node (node (node (lf 13221798021) (lf 981874339434151964) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 9150666016837537234984) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1089990970954113218) (lf 9002956938666584981512) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2056315) (lf 14496235576) (lf 2056315) (lf 2056315))) (node (node (lf 79724190736521) (lf 981897981551394894) (lf 79724190736521) (lf 79724190736521)) (node (lf 91882494649641645491159056) (lf 9150548936441364922432) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 12765696388745191374874) (lf 9002902897670079692812) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1056893) (lf 16375513192) (lf 1056893) (lf 1056893))) (node (node (lf 12550627475) (lf 9150512881256066826256) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 882810541734133802) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443547845) (lf 882795691481890852) (lf 16443547845) (lf 16443547845)) (lf 3359035)) (node (node (lf 12953329821) (lf 756690504942682140) (lf 12953329821) (lf 12953329821)) (node (lf 125357547602052) (lf 129755190755432) (lf 125357547602052) (lf 125357547602052)) (node (lf 13577380161132188991536) (lf 93465468141610) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3473785))) (node (node (node (lf 1677860873) (lf 1080971124227833896) (lf 1677860873) (lf 1677860873)) (node (lf 4093992973) (lf 8855301942174068244526) (lf 4093992973) (lf 4093992973)) (node (lf 64327403610181) (lf 8707601870102859120652) (lf 64327403610181) (lf 64327403610181)) (node (lf 2072701) (lf 9002893916859104002108) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 1135026965952036954) (lf 12013707411) (lf 12013707411)) (node (lf 16443220147) (lf 12818907144) (lf 16443220147) (lf 16443220147)) (node (lf 6241820701) (lf 882786895388868628) (lf 6241820701) (lf 6241820701)) (lf 3219847)) (node (node (lf 121506572230805) (lf 819747494782369816) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389107771) (lf 120959097602096) (lf 8389107771) (lf 8389107771)) (node (lf 66528037642281) (lf 8707709969688055742500) (lf 66528037642281) (lf 66528037642281)) (lf 3342661)) (node (node (lf 1026913085091496068) (lf 9297978754052024352796) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047159877) (lf 6125057697579801018376) (lf 7047159877) (lf 7047159877)) (node (lf 16846315731) (lf 9002902914162754109482) (lf 16846315731) (lf 16846315731)) (lf 878287698908119056)))) (node (node (node (node (lf 1597573) (lf 1135014318145765392) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 9298275991627431346204) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906611397) (lf 74770549178376) (lf 15906611397) (lf 15906611397)) (node (lf 8121147479) (lf 990899676335603760) (lf 8121147479) (lf 8121147479))) (node (node (lf 7453250302387237781643) (lf 1080971125167358006) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 9150449851752004452406) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5973401685) (lf 972854491231944716) (lf 5973401685) (lf 5973401685)) (node (lf 139104664395965) (lf 13154189380) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237015) (lf 9297861653864642740240) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 105013292957716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925349) (lf 118757188632596) (lf 1925349) (lf 1925349)) (lf 3522847)) (node (node (lf 221199) (lf 102260219002904) (lf 221199) (lf 221199)) (node (lf 516151) (lf 105015977771068) (lf 516151) (lf 516151)) (node (lf 16980484331) (lf 9003074047650059616292) (lf 16980484331) (lf 16980484331)) (lf 3539291))) (node (node (node (lf 2483200005) (lf 138549404860440) (lf 2483200005) (lf 2483200005)) (node (lf 57728186064937) (lf 864783493069537320) (lf 57728186064937) (lf 57728186064937)) (node (lf 1071978770998050958) (lf 107761266884616) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528305946681) (lf 129754318340146) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13892722831) (lf 963877535526600768) (lf 13892722831) (lf 13892722831)) (node (lf 35737416622097) (lf 9150666026733141884986) (lf 35737416622097) (lf 35737416622097)) (node (lf 8120901657) (lf 8707709956493916209164) (lf 8120901657) (lf 8120901657)) (node (lf 2056439) (lf 129755660517446) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252200188107210772) (lf 7084369458605781860368) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524816023593) (lf 12819136548) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852597349) (lf 765702099828031524) (lf 7852597349) (lf 7852597349)) (lf 3506479)) (node (node (lf 1318945) (lf 131948912214040) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 15839256684) (lf 1597507) (lf 1597507)) (node (lf 16040943823) (lf 93462246850602) (lf 16040943823) (lf 16040943823)) (lf 3457393))) (node (node (node (lf 9597689991) (lf 1134996726765027356) (lf 9597689991) (lf 9597689991)) (node (lf 837765199679471754) (lf 819750795330633774) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206034056095482002) (lf 6272559594774731063308) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332443) (lf 118754235842616) (lf 8255332443) (lf 8255332443))) (node (node (lf 79724123619464) (lf 1135020366734786638) (lf 79724123619464) (lf 79724123619464)) (node (lf 11289920815357025861650) (lf 9150666030031676768320) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191345281055680184474) (lf 9396092940) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034753) (lf 990910672257384536) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698373275) (lf 9150666003643397701648) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393259) (lf 990896932791222314) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892455) (lf 90166933192740) (lf 1892455) (lf 1892455)) (lf 3522875)) (node (node (lf 319523) (lf 6715398554930970476572) (lf 319523) (lf 319523)) (node (lf 127008023109831) (lf 630578718380752904) (lf 127008023109831) (lf 127008023109831)) (node (lf 17181843694) (lf 7969840210036866383914) (lf 17181843694) (lf 17181843694)) (lf 3375485))) (node (node (node (lf 92918464454789) (lf 878307492130979886) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288637453) (lf 1080959575597416494) (lf 3288637453) (lf 3288637453)) (node (lf 51132995510293) (lf 8707610877302113878028) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329366077) (lf 115461338054716) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013756563) (lf 702640708586242064) (lf 12013756563) (lf 12013756563)) (node (lf 12684927125) (lf 860277698176778252) (lf 12684927125) (lf 12684927125)) (node (lf 16980353181) (lf 1098959680723877908) (lf 16980353181) (lf 16980353181)) (lf 3490065)) (node (node (lf 103914654638221) (lf 1116985074618007576) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311901) (lf 105015306289202) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315742795) (lf 7969876235535350530084) (lf 7315742795) (lf 7315742795)) (lf 3359055)) (node (node (lf 88859811120685952419553314) (lf 8855274910680699322396) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1477237858288320520) (lf 7231862342004387381256) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 68727597867109) (lf 8707836073776157229098) (lf 68727597867109) (lf 68727597867109)) (lf 878297594512916496)))) (node (node (node (node (lf 1597575) (lf 107214061027352) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 7600842277067709333544) (lf 26940786663433) (lf 26940786663433)) (node (lf 129757137682628) (lf 846751500763332616) (lf 129757137682628) (lf 129757137682628)) (node (lf 16712130791) (lf 14496235568) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940491) (lf 927843788759089210) (lf 9731940491) (lf 9731940491)) (node (lf 131403384971407) (lf 1135007169977679926) (lf 131403384971407) (lf 131403384971407)) (node (lf 5973401625) (lf 846753699786588172) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345000124) (lf 8117513256112264724548) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282159251) (lf 7084306408210998558736) (lf 12282159251) (lf 12282159251)) (node (lf 855784546461073558) (lf 882810540257738772) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925351) (lf 7969939277134040809492) (lf 1925351) (lf 1925351)) (lf 3309861)) (node (node (lf 1319067) (lf 1135009369000722456) (lf 1319067) (lf 1319067)) (node (lf 1564855) (lf 990899676335603775) (lf 1564855) (lf 1564855)) (node (lf 16980484325) (lf 11140464678) (lf 16980484325) (lf 16980484325)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 878297595318222876) (lf 10000343173) (lf 10000343173)) (node (lf 92919873962120) (lf 9150449844055423057960) (lf 92919873962120) (lf 92919873962120)) (node (lf 50033618231379) (lf 9002893888271801679880) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775554777) (lf 103361072824376) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13892968591) (lf 1080971125838446656) (lf 13892968591) (lf 13892968591)) (node (lf 3288670225) (lf 9150512907644345892928) (lf 3288670225) (lf 3288670225)) (node (lf 16644776150) (lf 7969876222341210996748) (lf 16644776150) (lf 16644776150)) (node (lf 2023663) (lf 8707854103567829532742) (lf 2023663) (lf 2023663))) (node (node (lf 1946378259) (lf 7084387473004291375120) (lf 1946378259) (lf 1946378259)) (node (lf 11511308769138242404392) (lf 105014367158308) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 7315693637) (lf 7305676355290286866468) (lf 7315693637) (lf 7315693637)) (lf 3277107)) (node (node (lf 270365) (lf 1117010363385823256) (lf 270365) (lf 270365)) (node (lf 680003) (lf 1098993770618060882) (lf 680003) (lf 680003)) (node (lf 16040714415) (lf 972870983906361386) (lf 16040714415) (lf 16040714415)) (lf 3178869))) (node (node (node (lf 11208351879) (lf 837761900606865448) (lf 11208351879) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 7084387489496965791790) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995625029) (lf 738667307924226060) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599019) (lf 129749620686904) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 131954482479188) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 1080983764853276756) (lf 12550824083) (lf 12550824083)) (node (lf 1810525) (lf 972854492306014220) (lf 1810525) (lf 1810525)) (node (lf 17249050873) (lf 1099008059235991656) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237020685) (lf 819740897712504856) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150620029082) (lf 12818251824) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911015) (lf 97867541135396) (lf 16040911015) (lf 16040911015)) (lf 3440961)) (node (node (lf 1368227) (lf 9150368772665060474908) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 76974940848136) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852679251) (lf 7305793452179133595690) (lf 7852679251) (lf 7852679251)) (lf 3539325))) (node (node (node (lf 92368171745412) (lf 981891932828155950) (lf 92368171745412) (lf 92368171745412)) (node (lf 7315267597) (lf 9150666020136072118318) (lf 7315267597) (lf 7315267597)) (node (lf 12618104419557713788950) (lf 6936741460621285212172) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 114852675792889672658288700) (lf 134153036005436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1220629) (lf 837748699420622864) (lf 1220629) (lf 1220629)) (node (lf 103366039732372) (lf 860290892316508172) (lf 103366039732372) (lf 103366039732372)) (node (lf 1827023) (lf 990873288056438804) (lf 1827023) (lf 1827023)) (lf 3293461)) (node (node (lf 121508719730837) (lf 864786790262095896) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472891) (lf 1098983324385181746) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906726091) (lf 7969885242734605287460) (lf 15906726091) (lf 15906726091)) (lf 3539279)) (node (node (lf 96218610196615) (lf 864776895999770652) (lf 96218610196615) (lf 96218610196615)) (node (lf 99740291233317385788735498) (lf 8707601867903835865096) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13724918087124272316500) (lf 11945787440) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 837748700024881168)))) (node (node (node (node (lf 1335443) (lf 10939432984) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 9297942731852075089960) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970471896088716) (lf 7231970428395444469768) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577880247) (lf 16375513136) (lf 16577880247) (lf 16577880247))) (node (node (lf 702640716170477700) (lf 981886984287633466) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664227982) (lf 9298239977124063477814) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120901717) (lf 972854491232010252) (lf 8120901717) (lf 8120901717)) (node (lf 1007735) (lf 972885278631592004) (lf 1007735) (lf 1007735))) (node (node (lf 14429905047) (lf 6715398548333900709904) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 860280998322323492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 9002983966861419020308) (lf 1990891) (lf 1990891)) (lf 3227943)) (node (node (lf 1826977) (lf 981890277923356696) (lf 1826977) (lf 1826977)) (node (lf 96716463925156082222497824) (lf 13289119814) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7584211047) (lf 91266444886054) (lf 7584211047) (lf 7584211047)) (lf 3539297))) (node (node (node (lf 11074117765) (lf 878307490923020316) (lf 11074117765) (lf 11074117765)) (node (lf 11342741640) (lf 1116985074618368040) (lf 11342741640) (lf 11342741640)) (node (lf 133605361377491) (lf 118756383326216) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153058410315284696) (lf 990899676335603768) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10035172900632860393480) (lf 1135014321366990912) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7583703057) (lf 1080969471202066496) (lf 7583703057) (lf 7583703057)) (node (lf 67626206978123) (lf 9002893890470824935436) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445859000902036996286) (lf 14496366680) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 864770298930003984) (lf 10537361555) (lf 10537361555)) (node (lf 33539064487979) (lf 105014769352746) (lf 33539064487979) (lf 33539064487979)) (node (lf 6778560549) (lf 8707628904894762926116) (lf 6778560549) (lf 6778560549)) (lf 3424567)) (node (node (lf 4362346513) (lf 1135039055815114776) (lf 4362346513) (lf 4362346513)) (node (lf 1728707) (lf 1098997069152944216) (lf 1728707) (lf 1728707)) (node (lf 13577380161132323242088) (lf 882798990016839722) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3252619))) (node (node (node (lf 13356032135) (lf 107213658685480) (lf 13356032135) (lf 13356032135)) (node (lf 7315267627) (lf 7600923345159537033262) (lf 7315267627) (lf 7315267627)) (node (lf 46734814781461) (lf 7305649320498383061004) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315707) (lf 7969876248729490063420) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570207763) (lf 1080981569252753494) (lf 5570207763) (lf 5570207763)) (node (lf 133603213598867) (lf 9298276037806919712880) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718605909) (lf 1098955282677825548) (lf 68725718605909) (lf 68725718605909)) (lf 17249018049)) (node (node (lf 85837127663781805736280076) (lf 1080949679992307736) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575931) (lf 516144) (lf 4362575931) (lf 4362575931)) (node (lf 1108016365720617126) (lf 1062939679261130788) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3547567)) (node (node (lf 10773348921001831055364) (lf 819740899725983772) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4765294601) (lf 7231790284410349322248) (lf 4765294601) (lf 4765294601)) (node (lf 16577896691) (lf 9002893906963499352106) (lf 16577896691) (lf 16577896691)) (lf 3539327))) (node (node (node (lf 5033517067) (lf 1116999921649516590) (lf 5033517067) (lf 5033517067)) (node (lf 7315365901) (lf 837769591886659638) (lf 7315365901) (lf 7315365901)) (node (lf 135804250415303) (lf 7969759128750899150860) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067180253) (lf 9003074060844199149628) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10182728842672787832836) (lf 1116971880478343184) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1098981675118133396) (lf 945860934504169484) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 193522637176864) (lf 7969840197942238478356) (lf 193522637176864) (lf 193522637176864)) (lf 3490073)) (node (node (lf 8117414157133615939732) (lf 1135002771930857496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953559197) (lf 115461539381304) (lf 12953559197) (lf 12953559197)) (node (lf 16846250155) (lf 118758262374436) (lf 16846250155) (lf 16846250155)) (lf 3359063)) (node (node (lf 100617059360903) (lf 9298023790048298139676) (lf 100617059360903) (lf 100617059360903)) (node (lf 14698504331) (lf 8707610875103090622472) (lf 14698504331) (lf 14698504331)) (node (lf 16712114419) (lf 118753161838640) (lf 16712114419) (lf 16712114419)) (lf 927848735286345744))))))
set_option maxRecDepth 524288 in
private def p25203 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1de2351c7df0d451e863ee86a28e1f1f64351450b8f42142a386c7a30a15065638681948e171c2c0ca47078e1e0652372c707032900163728004868f0e341a34349871a0d221fac3b507e910f61db843c9d2b070c74a4f81846a3e027bac3951ee90f1e1dc83c69ecf075c7b34f5d872a3d727abc09d1ead3cfe0e08f3e9e471b547914f9583923d1a78ac3b11e293c1e1cc8f0685370e6414d42a187320a82219c4f70865093e0ec824e84a70764129425183b20942266c4f3099910061de8400885b13dc216442b89ee10aa218c4f708610c661cb8318863b0e5c18e431f872e0c7a223c3bf088d0d6e1ca835a86ab0e541aa4353872a0d4a103c1d7040d08260eb820884ab076412a444f877e113a224c3bf0891080e0eb820287af0eec1eb448b89ea122a244c4f50911121e27a8486862f0e5c18b431b872e0c6a779c3951de50b860ed82e084af076412b43d587760f521e8c3bb07a10f4e1dd83d2889b0efc226448589ea12121d4c39307510e9e1c983a69deb16ac77a44d589e61352268c4f309a1133e27984ce89a713cc26943d987760f627b6c5451e613d560ec8f548a5314a47b64f45838e3d1278cc3971e311ede3db85f69f2704bc7c8c7970dfb1f1437e4f8f848634ba14ec203040e155c14e4f8d815a01c2384c70903291e163ce87848e7f1f1439f4f8b838e0eaa7c4c6f70f753e1e2ad863c8b17162c2c8852a87b3017c2ae83d89f0b02d405880229d2b1b5427e4d17856e0ae44a04d059a0a114c23584671a05341668b846108ba341268bcd1708e63a52225c3bf08953e0e1cc80ad1e0d3e060ea80391ece14340f34f7f8d9a127c2738967036e3df63cf815d0e0b1d7c3824f6f83863dba7bdc2bb057a24627bcc13d0ca63dde21b84c69eeb196c1aa43c780760f1a7b9c5a90b4e14aa7a6c7970f871f143e14967836e139c27e432986523d344b4832512cd3d36198832b14410ca61998329065e260a750cabf158a10dc5654e9b8a963d3222acd0b1d42115474d4f6b8d4e1abc349444b8bd2112a512ca251ed53dc67b189fd06be27c2677ce1119de117c711444b81e6112a7b7c6d509fa3c941d14f6d8a36005c1034357872a0d5a512cf6d065a0c8c5124f6d946e0c9c5474f6b931625bc19089a29ed33d947b3c053040d3d962ad85570d7d0b360e982cc9ec70d941b58aaa9ec309d413f8c569ebf0efc074844a9ebb196c1ab4f5b877e112a3b6c03700ed1ca63b687289eaf07141be84ef1ead0d661ca83589eb30e5432d83589eaf050c0c04f558b02023412a429f87320a7a772c393038e0e9a76ecee51dba31dc12f8cae9dbb3b7412d8c829dcb31c4644826919253ad61398ee49d3f16d42d8852a9d073ad474f83e51d053ad61f583df1d693d4e4b0809311fd314e629812b024e3142629cc9f024a314a7a8c1d506360822671cce3181e049c6ff4f4f8d5e1a943214765805a14dc1e146fb8f221d9237bc7910ded055e1d881571e2a1bec3b386f98ea21be27a6c04703cd3bde2ae8ef69e97127c27e4f498b460e4415980a3051d3d1e05680d09e8b0e0c7a1c6db07553d0636483a09e7f1b4427f4f3d83920eaa379c5d908d6037408182cd01aa1bca399c6570dae1afa06ac7cb0e65033e06a819b019d3cee05780cc861b0e3c1864f2387163c8a79cc3bb00b202dc1ec4f31807e079a6cdcf31044e08446cd4f3789ea0474011813f03593cd63ed87289e671e54380c7d30e013cc65f98d290436356a32bc6570caa14aa797c1c9015a034a0f3c1d503cd08160eb82049def075c77b43ad87261b7c1d64f2d87260eb2795c13b099110be27b80b7085d3ca60e18f231e4f13fc792c75b0f371e743cd4f2383860e92790c03d01c6008a0c2c0ad0392032a0c1c183032e061237dc47301ba0412322c53303bd17362d685cc8c831914353864082d71dfc3ed86fa82cb027c0b2816b03593c7e028804f000e3c741a681ac9e3b05bc064809e9e3719bc2fc46e98dd21ee42fc4f198c4a047c18d4f17802200240394f158a7600c423983c29e27118406f81049e2306dc0ca84fd0e0e1f6c3c94f0f8e2a1bd63d486f49e1b044c30781310c6a1f2637f879d0f913c2e2d585cc9e13066c0cc829f0d6e0c72783c5ad053d3c161c781110c220c3c31a873d0fb61f022e8c5d104e209bc5ed45d1979609dc5fb407b810a027a03cc07b000e01e22e5c5cb0d521742678ccf105e233ea071c0e501c606b2781c7330f961eda217c5b7085d3c061cc829c8f4b13dc2db84328ef713dc217476d8fb61eaa3b5c7cb0ed51c963e587248dcf1b9c3d247378dd21cda39ac76d0f7e1dea38ec71d0f9a1cd214cc39905311c6e3e5871a9dff0ee41e34efd8f321bb63d886ec823b046408e80229df7046c08b802287570e4c1d54ef981460abc0614ef780be081a77ac4f307f210ba779c375038e0eaa0c9c193031e19341a486791de31d1c3ed87ce87470e2c1d14eef80da01bc01140bd812602f2776ceeb18e209f46dc4eeb84e209bc12c8c829dd3315c6a8826b1a5d3b9e6c58d4d04ee318a634cd8f1aa609dc6344ee584ee09746ea4c3b87ba0fac1f38c3a9dc71ab4352814306ad3b8677088b70ffa0acc4374ee19dc221ec15788089dc30ac416287ee9dbf015c02d81ac9dbb09fc13a826918e13b6e134827504f634ba76cc1c30741) (q (ReplayFast.packedGroup 6 0x76426a808b029209542908022a15316247e250978956425a773cee7215209f41388c8ea15338941378cd8a14f162433d50a5823e122a7f5c1bd1fd5428e26d8962a143192c7e2509f837a04c284bc4a9092a26da078c111212d03b607880ed035942765168a492002272a84dc03b00ed4266004801100ed425e36681bd095a3faa84ac1c921271b84796509187023d0a847cf671e5d42360e480ad21173c043548f2ca1130e041d45087872a050c0d6508582860d621fec14507fa134a812c0672049420e4e084db1371420636885890c96136c33c503b84a616bc81d507f8b6e02dc2184c899a8a32241318db09f930d7c1218fc8a0fb0d241d1907b8e921d5283cc08520ef15e4129507584a6022404280d0a03f0df480f4fb183863ec2839c4ef0d3141c615b809318ad3f2e09c865309ba0d247e5815ea0431c3c810506f814a06cc802906d9dfa0302782c6d103823c120ffc0b503fe0a7a385c70b018141ae01a809ea09f16dc82750698532069c18f506780ce04c2832c57f04a9418e3258678a0c300dc039505f8532092477d505d9e1a01ca82dc2dd1f091dce3b98798a0af13940de9056a0b3047c2445057894219de27e8f410ced41560fb8fe68327090c0c94fc58d8e3f12829cf85053d41461df83bd099d413e05b829ea04710bc7aa8f9687ff0ffc0a684d29fdb168437586ef0ede1ecc81147719fda1dc2826c1490359411e79686a70d52411a3ebc7d702bd3f2e381874c9e9704e43268fcb02bd28962c482bf0d8e3cfc7a587990d422892825c03d00f5412601e809ea08b07d414d82990d6e4112823c1f5053e41160d3831ca087157402f83d69f2f02dc7cb504180c207a411e4f3b813a3cea73dc0371e1a008a67fce7b19fe11cc72f503f9e8213f281ec1a301a540ee2c0877a826706dc25080fd0266259a7d4c1c31f513f36129824f0b023f3281cc7830f2d40de07e815aa06b1e243ca50338746057c381875aa06302940604f058b420294782502f9c3a09ec6a44f3d8dc23cf2816c13f02823bba815c0950133026479b4fff82723ffa814c13f0282008a813c14703593ffe1b48ffea04b0444098502388520f842e24f4383923d0a385c6ed0e1540863d585c29df315a40348ef8a03f050c7ac501d8a0204ce7c88132a023168c05187930f323cd437687af1e924044060501b848636c280cc61d0d7d405e0e390158dc20eaa809c5a5048d404613585c2a01f1b9c389500d8eb6402e3cd8500a0130154039500786de1b241d1500589d21b1c27f50038d620d62800c1391fff19341a44ffd8af209427fdc5471dfd3fe61378c7c9fef1b247f94ff58dc2173a7f9c3a30cf21ea43aa4ff183ea0c740d38f069fdf090c1a44fed8f0611e27d0cfa10b853fae2808f9102613d2e3688f4b1e7d3fa61f884269fcf0a6414f85b104a93f9603080d29f3f0e847cf81309fc73bec18e4fe1814e10a27d7c4e91f5d3f7e33284d49f5f06dc15f80931e7e3ebc3cc818f0dda03027eec4951fb70f2c3098fd9822a11e27ebc2c51f513f566308c7d04b232327e9c2af01463ed61d18fb501813f3e32f8fce9fa302ac0694fcf828e0b7c1ad4fcd829e134a7e5c6790faf1c143eb4fc9827a194c1a44fc784a60d6a7e2cf4b09fd3f0e0a284d2819b068c0664fc18c9613227d7c1b71f5d3efe04e81c51f6d3ef61fc842e8d3b027406841938c9a19e40c987cf1e6a091a2e3c14f0cca134a2e0c5c70d3a17027ddc1b51f731b4c1d14fb7815e03427dac6ef0eb53ece0568f009f631b541d14faf9e7e3eb6799815e9f5702b47cc4fa98daa3c9c1d14fa7815e3bd27d2c13902bd3e8e34d83a28f6b1d743da4fa19f3614027cfc6ff0eb50fbe1e583ee9eef04ec3258f769f3b13fc7cdc79b0f653e662d68f009f2f16dc7804ef981863be42e247b78ef21eda7b4c64b098d3d8627e8f4b8cf23d063d487949e533bf40614f1f8e1e1e4a78ec1c71e593c36027805103593c260ca87a09e0b03042e18ef98de21ed276cc01100e1366e27484fc99cf11746734d1780f6027c0588298944b1ebc2e147df8b5a0a6a3eec3490e9f1d3c3cf47db8122033a0b2c03d02c91f660088f1e853b075c14e47d383ae3da2379c1d30de51f4624d8f0c88ab341422a47cd80c2366a3e5c6cd1e951f161958f048f7f0e2c79440bd836602f23dcc2b51a2d1ec613d8f608f3b0ca4512479187163d020abc03102ad19160ce8f0887ef073432243a5806a3c72165c1d305950a3e1c583a4848f0e4414741d183a2091a1dac3b507ed1e360df8ef8861f0e3c18741f3839e07ca0f7c1cf03dd07c60e781f087e70ed41f94311871e0c42148c39105210a361c8828c83bf07340ef42cf83a60b3a3afc38b1db10e861c583a0873f0e2c1cf43c387620f0a21dc3b708751c1e3af87068ebb1d7c3ae474f8ebe1d3a378c75f0de106563ce81948e071e7438147758f3a1dd23a8c79d0f191bbe3ce86ee8dff1e7437f47198ea21c6239dc7510e751df63c8877c8f5f1ec43d747738f621dca396c7b10e591e0e3e287828f531f4c3e847898fa61e223a4c7d30e911c9e3e987268e1f1f6c38746e58fb61b923c3c7db0f0d1dfe3ed877e8edf1f6c3b747478fb61d1a39ec7db0e791e8e3d487b88e8b1ea43a247318f7e1cc23a1c7cd0e85142e3e5850a800b1f2c00247798f96) (ReplayFast.packedGroup 6 0x18b47b185f71f120412373c25b16b514d629c86e70a7614d45948ba797360b8c8648b5b17122b9612d8b468dcf14e4373853715ca2db659d8bc905c643245c98b3796da096c5aa4ae58a620bac59b46e796520bac5ce45398dce14fc29e853915f22e745cd82e715ca43f25cfc033173e077a58cc03316312e7e5cf8ae096ff11741e14b4980e608da373cb490dce2c745bf8ba70dce435486b845f1769435e570803316b93c6e1cb8393178f0cac1988a88976706ac0ce80d096ff2e9c5a48bb316fd2ede37d8f1496ff2c4c01990d516fe117c58c4bb395c208345ab4ba7974e2be25d7c20d16b52e9e5d38b5a975711842eb8f1a974f433412c8b46969343ec28f82e516922be45c48b9504c22d1a5a4cae100662d243de871903be2e7e106820f16ad2d2601982ed21aa2b845a48aff16122bd422e8b5c96930b9487d851f0ba6039c17690d5007a2d245ca8b9f0bf22e9c5a2867121f22d3a5d3c26104b22d624b9c325066225ca5d1cae1073a0a1c86b4b9f972609845aa4b95872a0e648794b5d841e2c625a4c03d169200f422e846d21f22eca5a4cbb708ae43e45e24b1995c6077a373c1dd0dce0bb458c4b3d88ba17da58cc6ad0d7218f457081e904722c62595c62d0bed2c661cb83930f3a2df2373cb190dce00cc570821307ee43545d387170df6117c1e14ae3a1ba1c5a373caf915c2084c37383f7005e2c5c86682e521f91b9e57c87130dce2cac5cd90f515c2154410981dd03d21af435683930ada2b8c5ce82e717122dec2e48b5b04720e7451a4b2b95ca2d1c12c8b5a95d70a1c5ad4ae5872a0e642bc90f295c718b45bd4ae1967a44045708b4904b22d82570cb3d16562b845718aeb16ba2b945cc4b5d88262eba575cb2908262ce2571cb3d21da2bac5ae90ff15c62da25aecb2115d72cf40d5819d165e43fc0698bab0d7a1ab42c285c90b7a2bac1cc8393160b0a9c15d8a6695d70e641c98ae792820a944934ae195ce2cbc5708b69178e09dc5824ae1967a43fc5708b3d21da2e8c1f28aea95c32cf487f90ed15c209ac13b9101167d2b8e5ae83e515c52b9e57390c916912b9e5978ae716d209745824ae7967a43fc8768ae707ca2e7a570cae107ca2bea595cb3d21da2e5487f8b3707ba2caa881c5e31eb52e565738b3d21da0f7c5cf4b2381ba037c59190d516612b968768b9521fe0f945725101872a0e5c1cc90e984a243a412750ff846a080a87ecb4704c22e2287dc395072e039c17050f982ea043287bc4cb088d403e807856ca1eb16f45ad50f3810a095a878c581011a095a3c2c7850f4143be01383f6a017402c3a048f591ea0c9447c50ed872e0e64875c55d00be0822874c51700220822873c40b01a1439623d90e380aa0f5a870c69121bf05e41c350dd8df60f0a86dc179072a0e4c86cc68f070d17ce38a87a30be5435e1cb8399072629341958976a1ab0e541cb80f381e617a417050d395220cac4d250d1959e0cac54650cf86460a944be50cd872a0e648614047808e432e2a58efea1930e541cc8ffca18f040c7c485f6a18b01147fd50c3810a093a860c02f02063c3c0ef4f5f88f63d7a85fc5dd01c210ea85ec0451dfd42ee2a383c6a17317642fb4203872e0e640298202a16f0e34326870ea16b1cf43a94d359a6a0f7469b508f8a320f5484750a983b2075c14d508f8886122a845c6dd0b9140c63268678a0030b6c07a85e305f93f2e04e81c503013eb60a7866509a119de36386769f0302a40558022868f04e432683469e971b1c26d84fe9e4307048184ef383821402762c1c90759357614f8fe70d523bca56dc37104864002294c1c9015a14a48454aa189d2057a54dc5ed05fd2a161138d4e950313a41b48f4a941f283c5408d5d04463802540c2310456350a507cc0f183608945f649e18e9e13f2294c1c9015a3e5404289e1052a076429481ff1e5a0e9c353837304aa148404d89f19df6008c169831a93c30a7c35483ab0d570dcc7f345298d563e5404281d9015a07244f083ab0d4a1aa414f85291e5e00d40298f670046145c12a814713cf0b5c1ab49e18d563e5404280ad06e63f9c12a8517211d1aae3558f2e92c702140ec8f208d57072479686a5015a1aa414f81f71f2a00d41d3837307261aac04282550a42076477780ed2156411c7c0857903d20dfc1ae86e10dbe1b04048909113e201841208962932306dc09d84dd1f5a13f24b1c963037a12b407885010f261e543a387010f5226444f08a9b14122a1a4f0c4e92002057c09d8a809323279c4f0908113c5258e4b1899112be15942c48ec4932306dc27490050f261e543a387012002057c09d899092c726ec4b18997141306dc7e540f1865603c24f8c9f1132a25844de89c10c9a06dc27490a893e33d541208061037a27c45078aa10956044428087970dfa04b407e8ada93e306f454289f1141612ac32685890a023f143c984d709b61d1c5048349026a134a542c1bd09d240143cb87930f2a1bf439f87470f5240045578a85095616248538111025a3f142f680f70d3e42ce17e82c906211f7632681390fb942c619581110c220c3a648cc9104fa09dc6a74c91992209c463250afa15e321c1388c58a15f09f413b8d429daf32941378d5e9c533634714826f19b918c63188e570c5e3b5a318c62b0c623962856c4ab095212744d850ab9eaa))) (q (ReplayFast.packedGroup 6 0x2e860e280ca973f037458547c18f8218ca5cac295040a00441294b93852a0942211c6b10d52108a5c8cb9104ea096c6f64b919cea097c6e64b8f813a3dec7c58a3517170afc48b4b87837a40725c2c2bf20212cae0df8fb48a5f14bc59546fb8d861bea5bfc4db21412dde6488e2896eb1b148534aa1836e2a825b7c6c720ad2db60dc90248fa706fc7e9420384061f4a5a8c2a716a10ace0e082b2962313745884b6b805e077a5b4c3711f5d2cbe0e08fd689c313847bb411b82362cba58fc36b163d0d1e1b4834687fb13b41fe4b67836a401a5b1c1b720091d961d887648ebf1b543af4b5d832e068c0684b5784da2d5612c8dcc96a70a94151885896a30a8c3f447d9801a003c7b9404f810a013c02987d9169f3f9c1274b4b87f602cc2164b458c4a416237dc49f0df52d0e308830c968302140408f009677172c20980ce89a30514268443f8cba10fa59cc05d07a510fe0a2843f09da134259bc0130232423a2bdc57b08012cd6276844c966315541ea4b2f83f60c72542c22d04662a12592c49d095626ca412cb2f104a2c941f28e8e904b20946174b2f965e20946164b2f964a3a02596c3dd1ae92c9e75883dd1d8d07c62a881f0964b0fac1ef8eac904b310c1ee8c3889ef13dc05781ac9047208c412852a85670acc051906d1e7d1efe36a87be9647162436285c2963f0af47dd4b1d810a095258bc6a90d621a4a58ac4f320992c4e0e28f3a962304ec587c1b702bd2c363cf875d1e452c2e2ec82cc961305cc8254b0780a601ca581c34b06352bfe366899095fb05cc8244afb80a608d401c807695eb3c041044af380721e9a115c22b21dd2bc604282528efb014c84d456d8bee1df42b646a38e0a1a8a577c0e1059d2ba62bc825488732e845278ae8879b10e41e680048983130425f8f0895db0114575c5431dfd2a1e2bc859894ff08a41fb4a7d9e9a18d23e8c3330fa1293e27a84f70e61276e0468581080126ee27a84b083fb07f429546098c12137427489ba92bb029c80947cb89fe3e6c2e247a780a601da3bec7a30f4d1cc602a83d28cf71b1c33d471f8d92192c7f9470d83ae075411c46fb89ca17c43e58f4d0c651a3e1bd8f5c8c13428c4ae45718dba190a066c1970199141e3be87388a07196426644cb8972111c36e86be888f12e430c84b087e701f42b783f28847182434a43c38c4a4292122c7310e3d035e38b86fb006614fc1e1404d8a7e2e7a024c3950726438200ccb2f00fe2b8400c8b7115f22c5c866802f01ba2d1c02480d715d6013206bcbaf15c10136026871103be141428182cd0e3a07ba026c71b01aa035a024c07f16e22b841828b7a8033276c597807f15c20e5c019853f0ae22bcc57680dd048a2bc457a8305041e077c388871b01aa0b3428385d30bba07cc57f8049009a2bec00c8b0108d204a44c24019872a0e6423d83d71eb6145c00c8256848b091457a8ae1076b0c1453f424581ba14fc019845f08de11a42398aff16062c0458485e315ea2b84182820f03be1c4438d80d50ed60b3416585090a0e07bc0f982450092013457d847b07a6111c21184bb09960ed457e4571872a0e4c2b8868f162211bc2398b75149e2dda347c571150e1a3c386846f16391c362b88a870d1e2f0486d82fc8d1f1a3c5708551042614fc0198b13060a077c388871b0e1a07ba347cae1042614fc019846f08e6077c388871b0d1e05e45708551170a0c1453e81ee8d1f0e541c9838715de1a3c346826517852bde0da903295df0e4c1ca8387178a1a441328bc8950f43341ca8393161a11bc2398b4f16aa293e0bc90d88ae315c48668b4116862b841cb839907260c145278a89054a2cfa2b8c2fd0ae22c445708a7f060a2c4a2b8c53f00662b841ca839304ca2a1c06e8a7f060a2e1c346857094ff0e541cb839914fe090c5274a878a7e00cc5708b5d16dd29f61438b6693b701fc17b4735a19a2d1a386c287161d1b9e167873b0e1915c61c38153020a1bd43b183c28a7303a408645358a1e12f628f860a887b0e541cb839314fa2a1c1b789da81af07bc28382cc80ff14e43738aef00fe2cec1738b27219a2c7c12d8b2080ff14e43738b290a6a2bbc03f90fb161600c41ca839705c2035c86a8b3108ba175c5a885f71e2a1d9c37c81031e362c9203fd0d5166211742eb851f172a2c7c57b8b39160e10542068b35165a01fc2b884bd087a1cd41fa4b078a3e2e5458f90d5166211742eb800116462c2c1728b25164e2c543b187a3160d2c565bf8b30960f17dc5d18b2095ef147c5ca8b1f15ee2c2c1728269164d2bde86a8b3108ba175c5db87bb0bf2199c1ca83930cde19b459390df16691b9e59b82e3160e0ba429a90d515ee2be45c490cd0dce2d1a57bcaf715da2c548668b0d04b62c3a57bcb4b168a2d4c57b4b45a19a2d5c5a28275167d2d5e5a9825f16b12d4e5d58b51976e1eea5a5caff171643345b1825b16952cde17182eb16122e4c8668b36960f0bac29c8b6d174e2d4458382e3172243345a9825b16d52d4629a90c90bda43541ca86ad0d720e4c17482e316ae2c345a58b43168a00c45b48f130c7a2d443168f6296d31bd43b18f1496af2da45bc825b16ad2da65b48b5915c20a1c2f686ad072e1ae41cc83930c7a2e3c3168a69219e294a5b4c5ed072a1ab435c839304b62c3c5b1803108e6175c06f863d16d2) (q (ReplayFast.packedGroup 6 0x41b469582b5134227ec366813382662afa695ca35144625b43678111095a3e7a027c91301ce1aa40278b05806a3cb46968ed90749013e0738913160a00d4289850f05f23ebc0648f13009e40445e48f1b163a3f4c72b822f042a34aa027c0350d7a1aec6af825f1a62013c03b4b058a1a1aa435b8b051e5a34b41bf90a11715355635886bb0d521adc101805313e12c1617c80c9018e3ebc01a877f05f21adc35480350a261ac435d820300a6025c4f8491381ce2c148478912978729dc153894e92271aa46aa8d2d122617445bb90a5045a3c8c48d862d18d2151c5e190d700ce25b25e1c5bd1ae5246e48d82bf148d244e2a585490d6e1aa46968f2d033218f44898ca506e62f0a489c91321ae0adc4b68a47065642d451150d79232253c867c33311f9244e15f82b9123623c41958913216b0b8c18d4ca5a01a329412e8dc8a14f329c13b8e58a14b42bc6af4c6798ce09dc851cbcf19460fac64c500d84ee097c63a4d55819e0be4573823d052a078c1634b0581ce2c148478d549d8f392c12f8dc29aab1adc28686a91e5a34b40e38b8b2142143c7898b8b1e5e356c5f98d83187640343228ec71a521f341f5834b144601041828d54a143066401f809f1d8e0b8c008831b040d2c168478b0495cf2b9c15e82bf0552248a847c1e3047d41b672585bd1c91417e4fd8aff1595401e6cf82b5066626826cfc96d066228d202dc05b040d085e10b8c1b04322fea10bc231042e367a72bc96d146a0c8c5114e41800e004c08682fc960b039c5828d5b1e461e7417c8faf015a034c8088644960b152c2a482e3160935d66ba82b505722b3a633ce411cad2c1635b86a90c7a0be47d780ad0b6e1434069882503320f5418d801100be1e747f3837b1c96319c25c8e4720660ad45824c67857a0ae42c48a38858f401c633424583e209141634d8f8a1e14347ca8d8f01a141764da83cb13513e7e0dd8f9e9e77020c79d505b963a0dd403d5059929e0aec56750579e2e00d479d8f170d7a1aec01a83a520b941362b28a1ca00b06f45bf4b8ba00a0afc15482b912210be617c87b9057a2e2a825cd8504ee318253ecacf151a18443668a7c9f5f3ebc15e82a905722852819c4ab12d940961f28c5ea03b053c1ad4faf9f5e28d41528a1aa027017c10250118a1e3cba6b9c3eb1ae5362e6c5825f1a75319e69f825d18cd40366c28c3b04ee2c746304ed581623b52803c27704be3152797cd85187609dc14a8af118c1312636781bb1e5d30ee61d8d848ed31da461dc25f1a712a660898111153130ce6248c3b18653c6e0d18f1b0531401680289190546249a802c2a7056e286a7f9c8fd054e25ea7ebc05d09020f5a7e9cfd3034e417a7e9c6bd0d761adc0d6905b063d3eee55f8acb09be2b427dac5f10c962dba582c4a9159d2b9e5828ae69f5f0ad41518a669ab3356451a4f9b9f5e24641518f9b124d3ebe15382b714363e6e2db83d510490be617c87b912313a462de8e909d8312b457f4d159d7e16f47604d139a2a16f46894c39838a027461c4f7b9a5a01e27bbd09904a53d8e0dd84ab1ab13d360298051063d3cee0b4809e9b5b12ac7f54d8d8a1e14346d6477f80ee1af435d80111e1a1dfc5e44bf7838635623bfc34d1fcd1da66c68bb517ed0fbe1e583ef08f21dfc3b44f2fa16242d41d04f238d521adc303863c9e273c4c6c14f1b869a022c7f34f15840e0a62789c5bd1b0939fe0dd8e7e9dab021414c4ec7833605bc03d82989d630f2c23c4e87838612a46ac4e7f895a356261ccc391c73069c0654dad9e5e034c6c7c0af0b7135ee1f283eb1d0d35a674a8f250ebd356636a900d0ebd34b60e48f2c83cb18b476a40e783ca039c13a8e7294fb12a453e85009873143c28686bd019a032c27b80ad0b712eae3088634971f053c26a42f985760adc51a416582860d5a073c1e50a26143c73e8c39171e2eac12d8baf1a7e02141298297052a08f401a86bd0d760c0417c80e71dde008c02881649757079473e8c39171e357c1ce86a907521ac434a825b1a7e2e546968215175628d25c7c1e31cae0e7435483a90d621a54139825b19ba37c45ca8dad042a2e3c5d34c398a9236325e4c0ad05312eae5d786a905722e3c5d54bc18f320ca63d785be83cb079413a83290a92358a194c1e504be09d42de850f0d521adc31e8329175e35a46ac8d33010a18b41178253148e0a5411c432983c61adc354863d0b7a0ea4194822f146a291c198896c865309d471941e583ca15246c241e58d520ea435b863d03ca359c6af8d8f04b608bc1ce862d1a7e28dc5678239052a35ea0f2c1e31c72096c35886a90d2a0ea40f28bc1045e30e45ca8dc883cb152c35b86a90c7a1ac434a83a90a261af435d82bd057e0aa415c8bc91756245c50a8a37028642140e280ad06ae09240d680eb03ca0b4401180510652390672083eb183938e635b86a90c7a0ea473f8e390c5a08bc0f18d749c532b3c1528a769af70af41548a689aeb291c15e8a3699230a542dc4c39843208bc6d04c2f838a034a3e0c6110e7a1f02616c1c502f52f2615e8bab1f1628e41b38a28978b01541ea4bc39eaa106a5e0ca4906da28d25dbc5b716612ed61f28d7a975f2ebc13a827318cd2ebe62d82771acd2e56287850d17292eae15e82bf174e0eac0e4891d06e2240a5d3ca3906e227125d1c3eb1979) (ReplayFast.packedGroup 6 0xd1c1688aa89873044c61c8ea582d604c24ccc4e906de35a20c4c2bd03122664027499d838a3f4c0684999857215044b486a90d6e437c226c5850b36266208cc1190899062602785410b0a1aa435b8189133a18f4489499d857e0af42cd88f9133306f466c418997e6013c2a086a90d6e18f4037806d00c216142868e830b6e02b45e28188897f15141f7c1f5047106262c28e830b6e1b4415e85450a2a144c35e86b10b3608e414a81f51d4a260c4cc89a3071e18442b284a919b216fc0c58189035e06dc3d987ab07de25643cd87750e1e267479b8fe5084e12fc0a084d707e2134c4cf4ea58b0a3cbc2a185451d272cb412c8de19bc20f746ec4e8393223a92593cb271d252cb65968d6c989b0f7471d4c39895e044c82d4bf397e642d46268e8305f2013c15a8c389b3f1aa435b8d9f21bf18f46ba4c39815a150c2868c3913960dac35b80d3104a25b40cc8bb71ec60c7472b50db85a21a3a5f9d0b51d0628d402785450447088c118822517e543660d0831ea1af04445a150b5857a013c2a086a90d6e18f485a4fa5836e0d947d242239b06088c62150b59d060be402785850b3630e415c8d75138a159425481b71781429649882bb15193c9e36a8f270ebd42863668eaea11f4044546505b879640ae3078478a0232a744c489e306d639fa757c1bd1d5d402e36885009fcb1b4427c4f1581fa0d9478a4cd98aca33627e9c5150a2640aa757d0b1095a402a741c04f0a8631342a2823b03ee16dc598882498673a0c61947c58aca12bc3e24c4d853a3eba581c3eb07ca35aa510cbf31ada0fac6c149919e363cba14ec04f0a8a08fa027c5150d522884696829d0a2a2644027429d8a1a313428a8a21053a3f4c2db8bc5015a01bc581804f04b209c4289850f0d7a1aec0648ded010a2c747778147035a04741388fe513523abc4da4fe5857a26644ce8eaf87963aba7e9c51514422c0c6378d559aaa3a9615482bd12ed35564d082a512f5313628a804f04b209c414e8d55189933662548bc0989b1454510804f04b209c47e94b038a2a013c12c827103ba0a745818c4d04712c0e28a8a21009e09bc12c827104da077414e850d09563f4c036823904123a946578eeb19b22c0c08f84b09d4b143c0648ea515e237ba7e9c50f1bda2bc40674f7b87ca37927a0c09b1df53cbe0de859b09562f0231ac611065618d278dc2bd055215945344bc18da22f042804eb98daa36b2752c0c700de01b428a85130a1e143435e86bb0d6e16e41048ea51dde3bec18d80ef03593a960578083010e13dc7eb842c9c5f12ac36a8f9e9443013c510899184e226426eec11f063931ee5e68c7b07ca3202662c3df19891f1636587c49b5700cc0ef4da1802601ca510c29d009e2884287827104b236845788dec9b432ffc6aac1dd046e313614a8dec97ff1aa482b8f171f1641aa5cac4ab1de52c566268ea507be3ae2510c29d009e07745738a2103ba08fa540cdf1181a0fac6ee4a43838212a42808a319dfa02fa510c03500e607dc11c429d809e09c414e804f132309bc668429d932231bc14e47d782761f5c8314991809e0964138829d1322088410682231442025c01a8da10a263552510cc0d172a2ffa4c8c04f053a3ebc5408f2f1322096413689cb144228d436a80ad0a261af435d8097013628c478d8fe71fa606b4087811d148625b472b84971fca3e7a518c09b012e024428986bd0d621aec35480d30406014c77d8023035a2c540a38a45141228b2510c96d03323ebc51a8f2f015a0964138826d0d6e025c5108bc91fce0d2c18f8e571ec528865ca8dec93230964138826d057a0ae44e286d11c5e06dc05680910a261af435886bb012e026c6d581e91e363f9c7e981ad1442043c08e89691462125c30989910a0228cc3cb878308ee10d426a840b1f5936ae6f68b951b5538be28786b7033237b45ca8b1d069636ac18f8e2f14420c147254f2f84e209b473a4c6f8d5234b2540c09d053905860b0818702c51a8e3518aa0853b013c14e8a81041a09c4775826f172a31ba78ac1391efd2a0617c86a907523cb40d781c706ba0be41b983811e2a3c8c138826f057e245448e86d115013b1e138826f195d0a7614e804e960b13a45b18f4116e90cd62748b631e66058a14ecb8b05f2143c35486b707523cb41b9819903362c7414e831b05ce0be435483a91e5a0dcc1bf81af07020d7458283351d8e3c565248a2d139609c419bc64d09d23f1219ac2f90d520ea479681990d6e2e2c0cd850f06e62c7414e831b05ca0c0c582839b1d8e14b435486b70c7a41b468984b916d61c5419b87450aca0cd4621812b1d7d0a7614c86bd1e2a001c14e4ec78442088c60c43378e2a1d1419b8ec69e470ae415f89029e2b143c2868f2306fe416c04f801101623c52791c6bd0d520eac7c5819b00f6027c14c801105393b662868bb70a1e14342dc83d5016a0a625dbd01300be2eda581c50f0a1a1adc029829517262c0c104404f809e078c2878f2f047135ce15e82bf127d244e15e82bf12851dfe12f8d3081cf051c777404f9226039c354804f1ef61dfa695c34b05f91dfe7d782f90efe0b1c5bb90a5172a08bc0568f1301a2191472b477f8d521adc2a480390c7a0b8c3bf87a706321e723bfc6b70d52152431e8d7500720b8c17c8faf015a0d746528b9506321dfc17c8061038a)))) (q (q (ReplayFast.packedGroup 6 0x76c18c50419a5a3eba81fc6b71e5a066479b503380c230ba808c2d906ad3f961878e9e9f23139c07e84fb1f2204b2775c1f51fca0c6238ec5b70d6e3a7c59b8eee8743050c3474341812a3d1a187c6b7061b07d480842cf807a043207dc61102220cc40dd838b0f2e1e4c3cf86fd0e7e1f0c387875d025e04c4187830d1dd60e8407d804b068207c438e82cea0230b5418c4485877e0eec2424fe585aa0b4474f801d1fcd17a60ed83bf0bd214aa7e9c09108351aae1d48f2d0332066c3558f9f897212227cdd0471f2707d432246ab87aa00440fb86aa9efb3abc82080f09e6f0b5418d4eeb864a2eaa76cc03500ed3ae635486b70bfe18f2758c4a1037a03f47c989669d2735e41ef8d709d0f07640eb8bc89cff04742444da986e60ea26c5cda914d5286650c82a3054a28ba61dcd8b1875391627584d29a6312740db84e71a6104662448119090937be0448252965b3a4c59682591bd5376675f8e8b07ba3aa26c5c2711bb131366268d8a942b06f40888a149bdb1c047d243d7822a0f5a6d4cda914d1286653082b514311c2656d81390e1137666f682591b091c263a487089b5b0db45fb479186da0cc43c84da98be229826cfd03f206134a61b68a37866239fa4b2c965056a0a8c4bb496592ca0a944b443d78796184c1eb4a1d943a0ad41518a68943b28741528a36989b09641388dee83d719240f586e6843339246268e44841b08646c1820d1b51086611282191a51363e09c81111e210b1e77582c68df706f437d85f10d3e2dba6c6c8f3054a23e2027cd35009d357625686cd0a0134d62c985ca9a633df427d4a159f2613ea48bca15122e0ad41518922922f285448882a5122d285615b82bb054e2852667c2d11e3132ce6f583eb1bb1316608f831e88470e0421142e186fe405a0c8c1b10d8613a42568189a07e19ea027c2e10322062402785450a821aa44ce89bd1a5a1aa42cd88fd1fe60adc4b683ef075226241ae837307020dfc1c78611132626fc4af86cd0272193404986a285c306440c4804f0a8a150428886a91a5a30e411f82390752014c0398373001600dc17e82a9057e0b841f788f298730ae415f88f097ff045423b4bf39daa3f9a5a2cb4513952f5e52482b712a12e4e54f8a83066e278a118c1110dfa1f0c1188130970f06f436684ad0a021e5c3e182b7126203c4118c23117552d1615b890a92370ae448d444d9e6613f214eca47056e253a0c8c1910312013c2a285410a221aa4226829d075208fc11c805300e6002c01b837305c20bf214ec04f0a8a062414e8191089a15044ce850f0d520ea411f823920ae3c5c0fa82530ee22f0c53e826f04ba34e253ecccf0c5a334a3b8c77118b2096463a477184de097469845b992160a9c4ea444d83220a740c4804f0a8615142868b8b00f216dc11189191f3620945108067000e004405a8ed9176e09bc6ae807b17ad0a76226829d171616dc03c8189009e150c2a2850d104a288476c8bb707aa0a5c00380111aba01ec1378bd7199e0fac659444d809e062414e81c90a1e143429485b9015e36346c78035081a01dc02a842c853b062402785430a8a1504286829d03222ffc226899d0d9e16dc5e286cf04720a545968e9304de333a367c2a9057e24a2226c44d009d0bfe15482bf123d06463548d2d03131b3c0c882ff03120ad44b646cf85fe06244d0469d838a1a7217fc19103122fcc030804f0a8a150436782b51b3e40cc36a8f631d722e1c1ae835f022203dc5168a2305a20bfa367c18903223ebc2db8ab5009e150435b86a917e614345e2863d146a35d42b59007095e01840de8c3914fa2b1425c8b448323013c2a086a90d6e18f40c844bf8d9e26821ebc771085106460278bf303120f5c2868d550b6e2f1403085430a8a064482c8b2d04de12fc367c2bb11f912fe55a89410d9a029452141918a1a35542db8bc50b3626844d489bd0d9e070c25485010f2e1e4c3c1876f097e41744da84290c1e064475844bf83861b3c25485010f2e1f0c056806f00da150c2a285150a261af425f8989064a2eac743835f06d609b412d899312be34d412481c51e6d0f5e02783d70a82267635b86a90c790f5e25583d68c770cc41918a9c87af26742db83d703122fcc030804f0a8a1adc25c863b17262b7436a81131fd60c8c1f78a9c97271adc0278bf303120f5c4ce85b7097218ec030854506621b3c1f78a991f3e09b46bf463b8a1a2f1403084bf0912043c31d8a9d06463ae25a5c3311cfe3ae4078835f021e404454181c5210d26761eb82a5031229dc25c863b8662391a1ebc189009e150435486b707ae1234257863b159d0f5e0c48bf300c2013c2a185450a1a06f41eb8ae7128216dc5e28ab5014a2cb413780bf0dda1e644ce8ef2965b2cb46c143d7809e150435486b70c7a0f5a4cec6c70b2e2b421ebc18917e601840278acf07ae03c425f8a8c87af062456786cd17e6018402784b907ae267456281131b592676287850d0b7202bc56786cd00da06f403086bd13390f5e0c48a670a1e14342dc8acf17e601bc036804f0a8a145428986b7065608e454689f117260f5c5a54b938a1e3c641688b9315523cbe1218de8933b3cbc546811102621bf44ce879713f6165c27e84e915a13cbe287850d0b7202bc03686bd133a27ec56786cd037a3c64164859715a213a427e87930e8e) (q (ReplayFast.packedGroup 6 0xb6c2df8a61057a0aa41958a4d0d9621bc43685bb1f5e056c88d89d082b712b40de84e712ce03f43ca87010d562e4c139815a8d5704d409c90db14ad16fe031833705520af42df89d107ae0b6c04e8f570ac63c6c4c882770ba7097c64045bf857a0aa4031833714d21b2c1878a608ac715f412843378d52018c19b43d780c60aa415e83d714d6162474143d78d520cde69682db8d9e16ec57382db06531aa4844430f895a06f4273911901fa259c75882730f2a0634380815a85b712b40de82bf055224ac2dd8ae7057e0aa435482db1e3a241216dc5890d9616ec57382bf05521aa41b884e909fa1e541d487a906e640c44904245802202d47f340f186ce2c1449b40638b5a018c0788245137a0a7615e89a2848b03c4031804f0b5a09144148827134212a415d82b511fa25b414e8989064a2fdc6d6836b137e446c4af429d8b5a209c4148fe4848b03c4031804f0d7a1ac435d86a90b360ae415e82bf12d2207440d88f91d3e02b448e89830c220914194829d12b207146178b0500da01bc18782db00463f9c071823505ed0ca62b282bd0d9a1ac42cd835d065225645828385131a26942c490b70f5616fa194c4a9057a166c0db832919b226942c282770c022bfc58b84eb133d0c3e15e856509520afc47c829d12b2025425c8e7904e6335a14ec1b7065233644d285851db909162b284a903e312e472740f18a52018c2d680f1137a03ee15f88fe81e316dc2d680630b6a1aa42cd86b701e223f44d482b7014a12a44b68f9b13120f5c35589b481e316dc03185b50d521adc61c84a90aca3afc35584b680c7013c2d6806301e223a447584ab1d3e03ec82c8acf1aea0c3c31d8f631b5a0dac56f911b141503ee03180f10a5216dc2d68ad5095616d4354859b0d6e0a744a78f9b014a2a741eb86ab15b903c62d685b700c606f402785b50d6e0af436880f101f622e488a8913156e12ac74f80ad0a021e5c3c1891d151e3f7456381f1178a1c747cf8199221d07c62db86b7166e02b411f823d03c207dc59880231f3e066404b80ca81f714a403180f11f361b4415f85b7037a16d435486b7128e24cc25585010f2e1e0c7ee86ab129903c62d6891b0a5235d2031c04f066e21943dc80f1041603ec2d681331d0e02b414286bb0b3628dc03185d31d3d04ce19583311519018e05c806281f72db4078c7b910ca0cdc05684ad037a16b435d90071ab2288c02783371d0e16b43dc885b1d3e219480380ad095a06f435b8d5905aa04cc7a681c500ee00d4068406380c62a3484790331695018e0de8d5d0f2e1f0c25686cd0c2203c47578bab0c66018c0f88563048a1c8469480fb0dd128de45b8a3716960dac0308c2f10952db6027891d066d288e0308b4b01e22a32099c6cd02660ad48578a36826728d44fd806b0265247674380ad0d6e3baa432c4ad10c91ee62948337895a06f42d686b71aba1e5c37e83370f720be46528865061a42941958b6d222e2502432c56509723afa3eec03f00f50cde2db85ad095a1b340de85b50d521adc19b88651f361aac79683a9096e071c1ae83730702391c19587dd1261219619b85ad009e2474199832b20d22194511903f1d3d24762d681bd1aba0cdc3cb86fd095a24745c3891916da288a48ec4ad009e40fc7239111096d0cde2db84ad037a16d435486b7057e24747cd86ab1e5a0ea425b81c706ba0dcc1c08e4706560cda48ec2bf0572166c2b28cd90b1209d448e83811ce50b6e293852505b60b6482a80229dbb180434a4eb59d6a3b726acc04f01a6033c0e28f31044628d46ac90af86d6272a322c2950c893b5e8578ed69eff1ac43548695082a1a5a582c3791efd0ca62c486d106e22d8c58287990c5a0ca288ec2e3047d446e1c2910aa2333ac40c68b929eff0b640b24b9381fa3dfa3eec9e317262a0c54f8ef304be1f7281fc6a9207d0cde483892d126a162419b5117895a06f436685d30b5a0a142cd8d5d01f6252288ac8bb057a23aa652c5ad009e1aa488a91171d3e44646529113057e223c1958828a2271fc419587e2994b003c00e85ad22261aa479681c7013e0ea42d8804f06e60e0412a905b1949446647582bf1015445e0ec81d70532066c7969117100e0aec45a5117857a0afc3fd51158b5a1adc7cd8f231d3e444e88988b705762022889c2bd057e1ff242dc85b116e0ad4433485b85720af442d50698fd60afc4334f2383b2075c0ed9068968b3c8c5a2491b92360a72888c6b7023e44441e183bb1d3e075c0ed831ea22316c42da86b7077e17a474f81d7063d2f5e5eb82b9057e2472887c09701a11dce1e587730a0144361de84168ee71dcc7f050fb802a0f52839c0a707ad2d0e6b484d720e51cf61bd81eb8b4e1ac416c90fa826f184408883910d8606c439e86e50e1e42c45a1813703d5442e04e84ef1f96050409f8eef019944262ca85caa20b13bc88251079e62079c01c80cea20b165458b51018b2a105a87fc11f1e6d43f679b8199034e045c06980d1012e3bba85ac14306f242d287dd0b506aa43e60a58252a1eb41d41ad50f3834e034a118c4e904621e5c27e50ef834e03427bec6cd1ef943b679b8f72a1c31aa41b990b521bf065c1d550b58b4e1ac41ab835903b60b64129801d1ee5421e087848aa0e71654349505d8d621aa4839505b8ae6166282bc14306f20b441ab504783ae) (ReplayFast.packedGroup 6 0x4dc1b3827304b60d7411882a5095a04b42d380f100c6013c0f581c5013a41d425c8c7e83d720f441f89e903d63dca09bc5b9025a16ac11882a501e2013c09b830f038a027406880cf01520f1c2bd8418861f27dc7da89f8826f16e411884ad025a03c403186b107fe3f3409b833d048612e46e78387038a02740a28c7f02fa09bc1778d3a826f12ec36185ab054a013c358859b061e04dc21f8f73095a0f5c35d443f89761ac418781371ee60f5c21f89e88b7303c4361812d0b4e16a42d58231054a018c027859b0d6e16e427881c5216a027483a80d1019e069c25c8bc5091212b479786bb95462a9c0de87728b73169c35886b709da27dc41e883f0df617c47b9832b0bde27744f48f3707ae066483a43d785b2407209bc3bf077a22cc5c78894825b013c0318231054a04dc148812c861f07640ed88b1203a224a148c5a70b520d741b28371117e22f455681eb0a5504b607881370462018c0d885a70b560a9402786b10b361adc36684ad025a2acc45588ad1586029c7b985db09d22a9427e87970f261e5418786fd1e6a1ea41eb82d9157a053c1ad824115e204c414880cf033207a4030831f213e0444544430f8d621adc1958a8905aa3cdc0d0819921e904b625686cd036203f44b384e717261e5c3ca818d0dfa1c0409686bb02c508c607885b900c6056c18789d510f621e453b823114ce3ebc25683310d7a29e4885835d17ed1af6198836d0df629ba35dc0610fb50c3e0ad80630b7229dc118830f0662299a2dcc0f118de44240788063009e1adc2dc8a1d10fe21f453d8a691ee60db47b1887d10fe0c8c87e8a528d57066487745b981e216e42d38063095a1aac53589d90662071483a84b917ee096c6f446ab895a16e4031804f0d560cc46d646ab8d6221b44378d8b14c227447b985ef160a295a2f7c64d06ce2dba2dcc063095a16e4535833106d62fda2dcc1b10d9a12b427484fd0f3e1d743c887950e020dc46c58a61032203f413b816081e3018c35480f1065242242dc80f1054e0aa447e80630652240417088ef01e216e415388ff0d860aa447e804f00c60ca42ed90e111ed176e2748adb0d561d3413b87031f4916e603180f1009e23cc15f897b06521aa4844897f0b720b844aa45b9812613a45b187950e023e9487089748653363415382bb12ed03c6194806301e216e42ed82a702b62f0c2f782e1121917be194806301e216e42ed82a712a6056c2f78bc28d570dc456d86339de240c22f7c04f054e2d8c3c9874715b6438449e45db80c6056c19480f10b722f0c4948063009e29ec2ed82e113ad176e04984e916c61e5487087011f4a2972078c5bf0bb6013c15382a50ff62b9c3fe8f73128a1ac40de84ad0bde2424078893f09ca17c433b864d216a24da2f7c4ad037a1b0c15282a706e213a427e87950e021ea449f80fd0be2058413b867a8bb716fc2ed892312560db419886fb1249176e2df859b15ce0aec53586c3095a3bcc3c987950e02013c436886f1ee61adc2ed89d1216a295c85b860f0c22298c87f8a4c8bb706e41b8809309d2058c07e8a608653018c027832915ce16fc2ed85ef057621b44378f730d9a12b477987950e02180439e8a570b2a441458b89d109ae024c7d245ef8bb6018c19485bf15ce013c35886a90fde248c3f68f73066212b4300873d12420d7c5a145db80c60ca42ed85be8bd300441ea45db809e0a9415387fb15ce1ff47b986010e7a24dc2ed91051211176e09c8365172624fa2dfc5bf12520aec53445bf854e0a944a145b9865204de11882a70546056c031804f0d5204dc2dc8d2d0d523c7435b87e512061f9c7b98f2d03323cdc7be89068b733c7469685b8826f08c40ad80630d5234b425686cd037a0a9c02786a90b7e438409b832b1e5a06642ed8935125a13a44f08ada8bb71adc79b831b208e3dcc164880f0ff20d1c27489e0826f013c87085ab054e166c16d86ab129612b436681bd072213a427e87970f261cfc3e1874715b61fcc3fb892d1272184486b80a70e1e18cc2ed85ef026d16fe15386a912a213a427e83a90f260dcc3a38adb1275113626e813b1e2104c635e86bb04a6021405481ad0196043c030813087af13a43668aff04ee418a118c6a921121aa46968230866f0274877423182b6018c02786a90d6e08c41958f2d0332071c19b89cf0b7220dc41a90ec866f1aa41d4835d1e5a06640cb81af009e0cdc1eb891f14aa1b34256809321c2113409c8a4a87af169c1ae86bd0d621aec35486b7208e0c6c18e8f650bd23cdc7b983bd0fde13540498ec110ed0cde1ae8a79124e1b34256809306e6113409c8a5a8463056c03186a90b7e08c419b82e1139e3df41eb42318b7e013c354859b0dd216ac87081b10d9a12b411883a906ba1c74495891f124213a4326838f0c223c7c27e471d895a1b340d880930e3a04e42268f7d14a91136274844d15411c767be8a4a846312b436681b10e3a24444958231123d1c7615b8a1f142e284450984e9014a0e3c6c746e997163df452845bf8d5216fc19b86ab85c21aaa2dfc1530b7e1aae02786a90d6e43842b18f2d0752411c0cc831b1e6e0b8c3ec8f73003a027c3b845bf83621aa453c89270d9a12b4274809309fa0ea41b987951bda296a1ebc905056e270a19bcf1d13a90c3e53782db8d9a0c3a0adc2bd00c60aa419b8a6907ae))) (q (q (ReplayFast.packedGroup 6 0x23d25c3c113093640aa5b7c1b920cd2db63688ef296af1b5c3494b4b84b62d925a1c44509a90fa61f48e16880315dc2004b378ab21afa1e8d043053e16dc1e84b17a152008c7c28053053d0a860eb82a0929306fc1d1491d8d96247207fc02f03be3c3c07f45278a4a149c8008022897b150425e8598927f24fc15d8b16927f252449f494f8576253a4a4c2bd12912c5e6b98abe960f244c56747498a3a43ea395c50d0a2e16622e2c1b306e2024c3eb43498aea1662160c2c10b4217120c5c2a506be090c36985a30692091c0c5818f20f90d263958f350e921d4c1a481871f71041e36e85ce820314fc22f80df218100060838001020128ee849819b1e0d1f2e36881b70f9527264e48a4109b628ea506c36314192c1636886c715a127e627384d913f1281e27384d9140d272627389c8954b15a42e04a11858e2a922bec57d14211fde0dc87f695df1b6c844430d8c3e0c3256ec32b21ad187630e8b368dcf18946ee43fd8aba404a1e6c66107f90ece1d983cc83a7074c3734ac79c022b1c6fc4ad5a15a3762564c557176d2b1e1ee8dfa9573150c1e3432f865a0cbc4d84ab78d9a13f2555c00b002601da553c039146d24b654e892c954b3ba44f08eed04c6324a54eca9d04fe09a413d8c54953b276462d826518ed276613e89d8951f2a3c74083e11d1d2a3e1f383db1d59084e106821294f7003400a807694bb015484d4a5580aa2cc2228c4551a0a11a42288d1a949727dc26e8abc936b3d5420c497f80a626d2474c97f11d233ba51bc54503cd084e6a48e1b0426365a518c0ad0195288e0de881c942f1b447ce85c29423155c648421f981e380410f8d9493cb09e464149e19dd2099477649d984d609fc69944bb88f603d221fc4bb087d1ed63da8fb893af2f541ee8bd891df181425c47b58f6a23ba4e7c2611799272626c89c8935333cc67d845d19e91f363e689a917ea2f9c10e8bec935326a4114820f17f926a64d48c1a936b155c10249a984262fea4c8c99108e6117c72649919c86118471e498993122f7c5f0845d17c926264c4847308be311a4c4cc3708c230c24c1cdb704ca38924c0cc1504522faa4bfccef08c211cc70645f98bae17e24bbcbf917d6083c60743e998220fa470549759822386c1f58e0a92cf058c16d80d309ee0162499c3611265259671d8c1907d639224abc4a9095625ba4aaccb31811254e6118e7307d63972098c2950261253673e83eb1cc9252e825827119a209bc82549479a9224e613e8c8c926b24e449a49439c3a36d41328d48927b382c70983dd1c3524e676d8db904c2354249acdb11c1209946a2493382722bda491c1d503c2008a41ac923106924b66578dd504c6359a494c0ed089124961b5835f13dd248e19886fa923b15942e249119a321174683490d8776209243ec87d00c6241e25c90ad1c2d240e6478d4d04c636da480c47b096123de152832314a123d6369828e91df1b4c2e148e999ce33aa45cc3df198522ae3688fa090ff070c36a85011e4a3ec243ec6a90d6e21e6302863c8c7f181431f486d8a7217aa432c0971e8107f6823811f1bba3cdc0fe485b9eea43e47ae483593ca0c8c4b0474f96c61d3c7ff449f8be2127c272867690371b0c2568d9a8c6718cc7ff47f7837606c448447f39c8e3b0c3168ebe8fdb136c4fc47db821a0bda3ecc1c30a011ee601a8b068f2328c427f419185a206441ab4769806a01ca39ec73d11ea0cc4195892e8e7b250c47f832312651c762ec8aee8dfb0ee421046fb92b20c944ab46e9931a0c944c046bd877a0ee420d46bb89d2367a073c14b01cd18ee11a831c8bdf076c0778eee8b7b310c2de8c44885b02bc21645b993120c944d045a78c7643422bdc1c3036e06f44ac411b823627c225dc4bb07ce0fb460f44bb9cc60fa4614443f9cf2397c1f58c2484af15f412b43d7987e3afc1f28ea887a315541e84337833238e2187cad113f60da45544231890a39fa0b1c19921e5056e04180810359016602c83d4826315f4129412d8ed209641388df11bca0f9460640f1811606b2031c063025a04c435480f11a5a3552098c063025a04c40788c6f12c904c6098812d00c616ac0ad85a70b52013c25484b9061e3afc0f08eff1d160fac1ee8c3f178a3aa20adc97d054a268a099c3dd1d5504c63548d2d01e104b607880630d5204b4820812d04620a940ad80f10d5234b445a88b702c6446c0788163025a08c4152815b00c61aa46968acf15a21b0c0e286b1157e129c2f881bd09ca17bc27e8aa90f2e050c1bc908520ae1bf42be813302610b6e0cb903c82c704b411882a50d5203c4696815b159e27ec35b8abf05b604cc0b18ad105223c54554429185a21a3c0c8c1a10635058e25686cd12ce1e5438084e701fa06c41b885f1032209dc0b1412d852204b411882a500c6013c17090b51556158c12184ab097237a2148c12d04620a940788063009e1aa469689fd117622e456080fd1ee60a4439e8aab1ee204e46984291809e018c11882a5025a1aa40788d2d13fa0a4456084a501fa169c25c830f1a1e0bbc738412da21204b2187cd7f04de09646658af11bd107ae5ab8d6304b634e2096c0f10d5234b4096413783460d6a096c12d04620a94078813713fe071456184a70b562ae42cd86b709721b340de8773159235743c9876f1fc20f2419b8488826f) (ReplayFast.packedGroup 6 0xb6002847316360bbc13f8b8c800b14dc1d8839507320a745a690f1174a15bc8668b01005a1d9403e87610ece1d8c3b586f90f460fd41f9833516361de42b78ae1039e0e240028b7321aa2ec42eb80df087617e426183b30a1617dc081860f170e19ac2a98784800b03540e785d901ba142c00281ed16150cd657081cf04fa2ccc1748b730bb2142c2a88bba853b097c5b2415f8eb61dd42d080a51fd202943ad87590dde1ebc0608b930122161420e40fb82be26f407d815f137a14a414e428389ea40620afc15f035f1b642ca85cc82bf0e0c4d1815f057623fa0afc15f12c20636056869c82bf06340af89bc831b0e0c14e415f884627041c189a3038613444d1836f02be033c04881af015a0a7c0fa898b09d23c0412081e90d8e2d8c19a87970f2a03dc39f87010e4e1ea4587818d09e619e4141867b0d3e07742f690b289e716142e544d18706268c15a896e82bf06640d780ad1e02090414f882d105607d44c585cf0b961a9c2c28b7f13722d8c3a78797132a057c3c1824913562f9c7778fdd136e1104245442393820e0c4d1836f09d206bc0568f010482070c3638399105a20ac268899504920af415a89bd12de034c77784231372034404885cb0b0a1f5a268cfff02721d3438180d101222a82211c4f301da3eb48738c4687070e0c29488fe87070afc4de838305c225821c1c9c102a62d8c79989c112c213a405c8f530dc23e946d48994835f16b44de85b713561ac42cd86d100c60e0c4e081af0846135c274908312c205147e18fcb07e223fc05284270eee1dbc37887ab1e42170c048867303021c140e389a2835f0e0c4e080630b5a26f4368859b06ba1c144d18b230b121ecc3d6879b0f522d8c4b08375132a06bc81844238706270403185ad137a1aa42cd84230b12285a211c1b7038625847c589a28707018c2d689bd0b360e0c26884230b0a285c0e081c311fe3d0c4d14423884625841c1905c89a30e0c21189610d621aa4416882b09ae1a6434b85411d3e26c426884d913710e0e211896100c60d741c187051345108e21184e71361108e0db80630b5a26f4368859b142e13fc3cf875d163e268c1c085850d621aa4416882b0d2a18042118e9e94771d1c27481391ffe0da4818826b15411c162d689bd03863ec43ad879b215a402a0d7c4e51361057e0e2896109d207244d1836b0daa06bc057877b07e20fe44dc813b0c963f043c787870e0a1d743e7815f16ce09dc33c48fb8bae037c863481f8b4e26f22eec0370bb90b560d08356833f1b2409d84e315ed064e30f82d5063d03160c988fb033e25ac15b8b4712b6024c0d98069018a1bb43cc8b631731067e5b489af171226c4083819311f6208440f8b8913622da44d7819f12f20a9c5a3895b012616ac4ce89a720de26cc30185fd1ee5067e1d6819f0dbe0e4c2d685cd1476164c2c681f9176e14ac2ef863c973b1b7c1d44b6983262da447d4b89832623ec5c489af16d32d1c4ad8b6917332bbc4d94b898dc2064c47d8b4712b6024c31481b31732269c0528b8901822e6e03185ce97132d1c4ad819311f606cc376879917112e66370819311f62d1c4ad809303661b345c487990dda2e644bc8fbd1e1626b42c2859509ba17144d94b99854e028c0604b898d9a18a4856850096f71b841d44b718cbe40425adc6810d7d064e0c990911365064e84a89af03260aa42948978832742544d78589168e256c1b886c5039214a44bc83a70b460dcc2748193131d2d1e1bf8ee481e3093c04480f09653186c32149a9895614024c8c99113510b36152893c81c30384166497f92fe0c72200c41908021082150c1d905412be630d831a95cb0b4c18b473595ca2e6c5ad827704be1cd457c4ae596b62ca48648ae496532ca45ad8b89219232945a3825d15c207a411c807f16e22e6457086ad072e1ae41cc82f116f618f45ce83050c5a294a594cb5b21922d1c6578af91eda09645944caf96b6432412e8b46994b2b841438b4683131b1c0c44c918dc2172233bc4e9036e19da5c7cb6d1e4a2e3a3c4c1991e591e063c4878099070e642da86be98df3dcc2e74c5585ce3c620a6c14d18a9021e01a808695170bc41758356933f1b7436c860a930f07241d345e18bc20cc419289868bc3267c1958a8a89a317842f184d0879f16cc1e78430984b0ef42a08c2498ab05240114c47829e3f7a330c4eb0999197632e86610a55310e2d5877a987f02bc2184c39801a007c0864c37807e027a618cf5f0a324392617c037201130962bb852a810f021c0114c1b82b603243b440818102021c3bd4c1984522daa2eec0e900450b362ee82cc88f3402c81c8478981f070c79345638ac643c43bd4c05872e186c35f47d1837201943e84bfb8b5a041a5fac4af0c692f9e02f8be697e3186431e4bef809e173a5f6cedf04112fae6eb8ddb07ca30125f2ccb719820f7466b4b0397ca2c0c7494be78aba0f525f2cbf517de0f745f84be1869e41925ecc5ad1e0e2f6414d45e785363c0405a82068bcb179c2f286be97bf3424751845b1d312f6605882548bbf17842ef86be97ab06cc1b8809302bd2e0e32584df0ce92e061b683a2892704240858f8488ef06fc15d835f074505ae5c18b81035904be07e8493025e05ac23b4bb78c2e18542954bab8dbe3c722c5c6dd0b1618542fe863c972716842e14b8f858a)) (q (ReplayFast.packedGroup 6 0x1eae41f836311521ff43c281c1014a00741dc800f07760ef41df809f0126422c45d86cd148613fc3ca87990e021bb47d28f21112a311c4598b1104ea331465e47a5803a0ee400783bd013e10623c2c8b70ffa1dde15f87768ef31c0481b881c8eef1ff43bb806710391dde45b86d10ffa22dc1b188a9014a070406186ed0f323fb45b6476b916619861de83bf0cb219821b1c5b706c51a6644a864b188e22ca23bc8b3028a20fa1b1c3bb077a02dc219411982320d8c23b8699093a0ee41dd84b11d663a741ee8ece8d33125c1dd83bf0d32186424581a107760ee44128017001e3f2c039470b8dba18f234cc49d08ee149428983b9077e182c25c8ec91d3a117476844978b2a0ee48864477828a0ee41de849d09ca136447386d90b2a107c34c809d0cb6201445084771e8a22ca23bc6d508ed0d8e08c83b9077a0d8c272910110a10d8e010800f021a0ee474683bf1a22117c75e4145828a4142170c3b90776398473583df184d0abe3fe82a710dd046642287790232050c44d81a306c622b417086d501220abc15d835f16550d8e80b81190346027440082af0286226c1c6813511ae070404882bf0e160d8c06242af87760ef405180a50ed5046641081bd02320abc24b889b21b61a3c4458f45115a1e143d286d50eed1e9632d86970db2235c5c78f5710011dde2f6860511b21f043d644978232125c7a288ac892f208415786d51f96200423bc4770eb61e6c77942af895a125c15788d90c32234a1b1c3bb077e0444089877685c3027440042af891a125c24288d28233208482888d50a4a0eec46d84db0f56226c17088d9175622b43d2836310020abc246849711a6186408c42af965e235c6b48f6f06460cb4157888b10be21cc30d8ff085c31eac44d905111aa236c26d8821037a12b455b879f0eba0b84456836306621d7a170c7950f521eac44d905111aa236c1b3908105c2235a3d5d05111aa236c26d8821037a1eac4568bab11b212b455b87970e7e1eb47718f8a8f5b0b241688add11151eae46d87a520a2235426d864b1002070c1dc83bd06da0aec7fb8585082d1e9604e87788f0b1de4290833106460cb446c888b10be186c168831906a607d4578477987720ef420c477791160f0c469476b91821e94439417f8c360c6c0cc83ac827f04fc084817e841b34ac180404d809a1d9c1068be71dee333c8114767a086413c3984765a09e2cc414f47618c821b8a33fc6870cfe1afa39ac4090ef51a7e2a085cc889f0b4457c43cf837a070c4d0420d809a01548278b31053e02b403c404d809a01e20c9c7630639013634f83fd009a180c2e58761213241dc1fe869f009a180c106806300aa01dc01c803b006e29ec5558ed9077602bc0b58fb70aee1aac2e781c5079e1cd40c98764879f1b644ab850d0a320f3c25b8ef50812113c4cf89c9143234147684761a13241dc1fe869f009a015403b80391db21cc437387358f3a1dc2026c69f00c6015476c83930392013439a85590ec101360e483930d3e08344ab805500ee00e484c8ed9142201347738253049e12dc2408517178a13dc1a68ec7175d1d9669a852a8ec7156431290e28e6b072452787630e6a14343b047638392145c3b0cfb717891cd639a8ff50b311cd636d8b5b1e851c162cc8a10841b015403b803907fa083237cce8b1d8611cc68746f189d206dc7e246b58ab21864871469f8d3e3b147d7469f8dba173c339c5ab14a919ae2b985750d7d180e3018fae8c8712b4088832b213d180e17c8063033917e6149902715d1178e1b5890e8b9b3a7c29585791e0115be2a085e3133d0d862b985791f650c3e187836113de0dbc558436186c228322b1c61302263a947ec45538d6e1aa432145378bfa180c29544f583363c02279ce911d1d13466ad82711c9507960f28ed2887b2d04835443b8dbe2ca2211cb071226253a1faccff07ea33f42338d0087eb11a42358e6687e742b468a43b584a6093c2bf835687670bc432043b19da60e2613b8cd687071b746374335853e3c1c14ec04f20b506a62bc81a884d336741438dc483db1b642e741cf818a266a0d5c6a70d6e173a0d4cae904a2022414f419d815a0a7a0bac073007208e20b5c0af188502ce0db84dd09fd01fe2bc8b1c80fb0e3c30887a0809b0d74026826d175d01363d88d5104f2324a024c62518b100ce2a481e6805b138c3eb4019849e02cc2b14005800a1cd400c8b01219a2d3414e8413177900660168b4d21922ef413b8b64800b00145de90c9169a0064016c25d16c900660028bbd21922d3400c8b4b171900661e0807f16e600640028bbd21922d3457081a9035606740d282f105de2efc58d816b08e60ed200cc3c1005a00cc02482f3003101260028bbd21922d341318b3280672ccc5c6827916662e340028bbd073201f4580402d96662efc0168b33006614fc0028bbd160205d45c68049177201342368ae282eb00145de839900fb41e41308b4c805b00145de90c904c62d32002c02d169a00145df807d166609a41788b8c80fb00b41328b4c805b00b45c690cd04fe2c02016c005177e4334580827d05e22cca002c005166600b45a690cd04fa2c02016c00504ca2cca002c00508ba2ec486a8b7308e62c6c2368bb90bda161457081a90d6a06ac356819d034a0bbc34a8b8d005a2c048668175169a0cfc0b583050879) (ReplayFast.packedGroup 6 0x8445f817308ee22cc099809100fa046477088b710de1ff4051801d0a42070415980c109ba1bac41f8f351e92094c1218144826704cc0b9c7fd00fa046445b81c110de135c3688b851e7d051680f889482671ff40e0807d10de046445b85a31dc21bf42c287ad1155046601088bf07720ef42ca841b004222fc007801d023213bc04f41198042125c45f40fd891a1142010c0fd004220fc26b84db0f5503f6363807d10de04643fe80a3038213fc3cc86ed01fa02440994119823203f607e85850d7904ce15780c08233008404e883e81fb22b4010883f03a6051445984db01fa1b1c099807d10de0e4408c87a10e1e1e6c3a887cf09fe13e433a818708a6131a08cc021107e074c0a288b309b605cc45b86c7026618340e384f90f2a1ea433c835d0231074e07e8173116e1b1c010883f026601f4437839109ae074c2f88675117617b416187930e1e183438542c389ae04cc36381d30cea22b41dc83bf09f2119c2298e8883a722b426b80fd0d8e04cc03e886f07221f543e7879b0e1e13e430681c7891a123c24288ae82e70ee41de8021107e074c26b8173013a0eec21688a900fa21bc2d186c7077e1aac3d6881d037a1dcc6ec81c7115d074e5118021107e051445984db00fa21bc2d182a9142d05ce03e886f0b4616ec3fe8ee10382285a0aec3c3110a044440e4133877a0efc3268698804303f401088bb0d8605cc03e886f07220ef41df81b709d21eb427e87930f361e8485b869881fb01f443783bb077a166c2d2842b115100861de83bf115a0084623889506d20efc1de8c47112a04e440e80fd1a61008645684e9036e054c33380210772003c1dd83bf116613c409988af078618644428485103a0434088848d01fa343468383df1f2104ce27481b70d8e123c270903509f901f6099807d02ba14a445f838d0586074c45b85130a420e1c2cc85891ce90e36161813300fa057429488bf03a622dc362883f0a2614841dc83bd077e311c45984e30b32162420d80910fae06c440e42c380fa05740998529117e0dc441f41d3826601f40ae8529117e20fc1b8815d00fa04cc294883f036e3eac12088bf07720ef41df8b630e9e1e5444a8701188e22cc5bf8b110b0a3f4a099c07d21221dac161807d07720eec1df81330f5a105435581d31bb104ce0ae883f05860d8c454813b09ba06dc2c283b907760efc3d684fb0f261e7c1c68595116e16843688bc102663a5c5cb8e85098610941e5870f0e0e22bc3069086826713741dd8132871b13741de8eba858722b435e809107720ef420b815d107e13ac459813b09ce06dc3d887790f29074e25881c7888e122a0aec18d00f902fe43e8fb280fb02fc2e2815d038e127c577807d09ae0d8c1c68b471086214442586c503a60b0c41941d39efa213436f81d307510e365a3881283a70d7451241c782ba02fc2e2807d09ae0ebc1c686db0702074c7cd8363093e071c1d5438d87760efc2b083c31f36127c1c6884b10ce23845d58f1d00ca044c47586c109360ccc7f5438d86c60e342b38843118621745d584d91199159e1c682c3168e20ca161c1b905850e3636086c51e3a2142161c2c3014a168477c41c78372071c42188331096029403286d1071a13fa24fc01d0a4216b45bd909306e6066c24f4561968e20e21d7c15d10262d1c05f41d39e8a20e20aec0bf02ba074a1c6c2c31e51074e0e983778b5a3fd20e9c153003a003c04f85130a42166435e415d95de02fa03ec07d10121b8400e852102ba09547cc819b1e59057603e880906e62dea03ecb470fce06dc26b86d109fe1e54380807d10161b7c0e987f902ba0d741d4415d877e0ef46238805027606dc26b815c83a706dc26b813906ca05760ae880101fa1f8a07cc589206101f603e87f9071a1b4426b8b470fce06dc1b187ff09fe1e543d487010f361e4c2d081d30fd63e6c3f88a3b0c22203c3d084eb0ca6201203ec6d109ae2d1c3f381b706c61ffc27f879b0b4203e40e987eb1f3601f43f841d38ace0ae43e540f9877e0ef46238805067a135c32586510c9e203c36d837701f2437c86d40f98fe21b440db84ff0f2e1f0c39f83af0fc6444c2568a151d5e18d456e80f90aa215840e945c5817e2d1c3d2450397a2273c5e544d98ace1f4224fc2551e0111de1de83bf0a050b862d088aa817f1ff405f85ad0eee22da13fc619090905ce1dd83bf0c22183c44283c3115d02fe3c283bd07721bc43fe8363115217143d6841f0122007400783bf013e054c0a288b308ee22fc456811909b205cc05f8bdf1a42117c76640bf8382029427d87990dda02fc13f8061070a0b8223bc145116602441b188a903820294363847709b6192c3c887990dda422c45d87b304fe127c45647b387720eec75b83df1d4517160e083b9077e16142ca88bf0d8e11dc3ca87a90b8a20fc0a288b309b6192c33a8e8d1d7a117445645c589d2171223bcb631e9611da3d5c14511651bc63fe87850382135c3d585850b2a22fc36384ff0f2a1ea42e2883f0be2041c45d45c583821b1c27f87950e020ef41df837117aa171437881351166191c26a45f189da22cc45685f117051eae3d58785211613bc45f87fd038213b44598f4b0f2a1ea432586c7115a149428988bb0c1617c424f87b3170509fe13f82751e411ece13a8e1e8f57135c3d547b189ae13ec3d6c49d1159))))) (q (q (q (ReplayFast.packedGroup 6 0x75c0ec90a90fbe0a64354819b014a21641d581d50a2a006c29181d9001a3c741c0809f0e0902960eb80b903aa0ef411b40a18382109422681d703b21b5409b80a5058a0a847d48fb102be42a414c86b70b36028479181bf110d0a862128137014a0b140ed81d9022b37dc19f8db4814b0cf41cd8309091e114c05281c103ae076485482990d6e166c35881a3034e3c8c44681150646209a08ac6d507161d7c6078bf70eb6135c24687750852109c1e483f10912134c46f88e50c2604542604137884a0a840ed81d703b242a43ef82990d6204dc4514309889a075c0ec87df11910a8636a81c1089a076c16282a11f523ec40af8897029e231426e84db10820e84467415f89ae0b140af42a1889a0d74150889703aa07641848edb1e090c260ea81d904ce09e469c41bf871e076c0eb81d9058a1b4c0df8df71b6a365c1a1834506120c2c784448f83ae07643ef448586be0dac41d406b80d201ac3f04455917a0d9c4494453916a0d7c45142a183b607641a9835503461ac4150444d816e16dc15044378f023de2219cc8d04c63522215c1d503b210ac2168c5b04ba34ca216c25904de31da215c1d503b23222212c1d503ae0f8c11c885288030c6418b86a70f110f8e0ea81d704250e367a28c3881f31b1407c414f829e0e321e5c1db03b20dec7ba43c3801e02bc1cb811f0c4a0c6c27b85ef010603421dfc6af0d4e0dcc86f8356877b003400a8072877711ec82143b986ae0d4c2bf8af0875f18dc31c86be823314fc2988d4e81fb341422a80fd02310ea6434806910190e8e62083e31d550e360ed81d90cca0d6a0d9c1b503661fea0e3c9c7145e26645204145824a04a460940218042307c1f28e6280430f7c1ee8c28801f0eec00780208187028c15380c2821f169483940a78eb20e7a03ec6d5090900861dc8218803b184c24d400f88a6003c0e3801d00fa008436f8d2d0fc60a9c40b401d838e003c15e82a510522fec40b4017878612c2007c10f028a071c76280210646029c1c6800f002e01dc00e852104aa071c762802108a60af4152888f208a21ea1c6c1c7028a029c00e852104aa3eac76280210646041c2a9802107720eec2588475127a0a9420043638dae21e2166c093048631c2158c6df07520b8c0bf428d8e861c4a13fc3eb1bc5063e639830518d5051600b800f00e6043e1dc890c814f125c19180a7021e05143f8818f10d61b542478b951dfa1e320c7c1c7031e2fec447418f8fe206ec13f86d3058a3bcc3cc86ed091e030a0a2c4970646043c0a2818f111e06ec158414587720eec166886a821f071c053849707160efc1de8c470776113c168810f0342069c0e9836303ea0e3436a828d086605141d1428d838e113c0d082d1003a148414643a384fe231c2268842871b125c0538363038e0b440e981f507760efc1e181bb077a311c19e827f0daa0e3443b8451075d051600e852102890e360e386d5089e043c1c5827f089a1f640e382d103a607d422781a10f3e1d7400e852104a60d4c1ae83791f620a9441b4363838e0b440e983b9001e0eec3d38824828b0de41298352814f125c19681bb0646071c0538363028a0294444885d03ea0b440e94145828a125c19181bb014e1fc40c7888f05631b4c4d4879f0eba063458f8838831f2fec0e34145892e0c8c0dd832d014e071c007844f05a2074c0fa87eb0f4e058a053c1c70946186c0a28291014d051605081c7003a14841dd83bd01460294438844f05a20ac2053c1c709460eec1df83c3071a029c2588144814f128c05081c7003a14841dd83bd031e1fbc4048499089e0b4405382b1834210cc146c6b11f8d063e25183bf077a311c1dd842d084a029c4388877080221cc1e584371d4d029e36481c7031e0efc1de8c47014e231c21588cb089e0b4415881a103a623040f484df086e3da43c5878f0e5a1d7414683a304820d741a9438d838e0074440880f014e113c16888d10342074c1c686b102620d6a251c86b0146029c3f8842d1111127e30d831c892f00841b98b9d038d0ebe1de83bf075d109624b842510e1071e25c81c6893710dc5ff44998b42168c3ff83630fdd125e2d085a510f5124615f85c2891f019c3f84485961a1f621c6c3bb077a0e3223bc375030d119e3b88daf1a86098c643445387720eec49e44518b4a1dca216c3bb077a10b2215c3bb077e22241e188c288030eec1df886b078621d20e3c27f038d0e36057843284ff114424685250a26148428d838d04fe10ac469438d8802128c1c688e288a312642488820871b0e342288820871b123413f838d08a31294246827f094620b2215c4a5104510962d188ca81671e6c3a880b2880323642578820875f227462388dc868f41ec1a3438d895e236216acc4d13063532161c2c318fe09bc6db42c384b2098c64742b38a7e36aa157c53b0bb2038439d87bd1679074e30d831882e705cc6b741c787720eec6ec418782860d4a0b9cd7707ba36220aec2d106320c5c35782d4828b186c2b841338dae18fa08ccd1f08be3b2a060c58513c100861dd80c1077a10b4454807d10de029c2d287ad004222fc1c883bf0cc2046409988b3107e13740db84fb0f261dbc37284290796057445741338cc200741dc84ef013a100208cc021117e198445980c1026a04ec09e883f112a13bc1be8fca81673cac34d80b28183) (q (ReplayFast.packedGroup 6 0x3c7b94345801e1cca1a1c00f0cad0cfe0078efa823b003c08e430b801e3bba011c00f00450c26007852a858b1b3c5e142ab855609647fc42ab9a72097463042a198d209bc1388ce085171e7423341b78d62173a0b0c1b702c102ce26e80b2815f02bc39a419f86de067a087c495021d0a1e36a87d885031964722426b8a663062132c11715c905260a48b42846f1b5458241c196a202820d8cb530141062e0428be0830f003c14280a11f09058636386ba82bf0e6c41a413d892a114209dc6c70bb504d60d8881a81f30c8c62440b983aa07644a140a583aa07642198db480d334bc11b8d90803f03e400f80a500d1007e034801f1e8a02e407c80a103b204d480d40b981f2076c0ec801f1eea028409e87f50276228c05c889308561b4c04887d2827702840ed81d9003e3dd409e87f5054e04ea09ec069013a10ac07cc06901f2027407c8069003e13bc5ae8fca822702bc3bd404983b6075c088811310aa0124430413b83aa165449a413798e2098462b40f980d2007c7a2813701f201d600a81d500e903e607c8858826f00540ea81d7001a2d240ed81d9003e3dd407c835f10ad03e600a81d503ae003403887cc8187224c09c883c8173007c0ed81d5071a0bda034c0b900d2076c0ec801f1eea0284121883b03aa006c0068e0306d6098413388932122027c62b40b980d2096c12c82a080d3076c0ec801f1eea01a406180b91125030e0ed81d9003e3dd4050801b001a03e404f87f5037e0a9c6384069803e030c7a181d903aa01a41b28d33003e028409b82a5055209c445a85951ba904de0ec806906ca36c207ccf43003d01a6061801f00d20d7c848883c80d302840348849055207646d8406983b6076400f8f7501423cf4034883c8187076400f80a103aa006c006809f153a030c3f280f9109204dc2ca81d503b2279469f4137803e07540ec8595125903e62d186d11e921ca424840c386ca10aa05cc1db03b2007c7ba80a100d30a942428db0803f03e405c80c3003e01a4050813b027a090c09b413d89d220ea09dc4e9107904de0af80a103b20a946d840f982be029405080f9048607640af80691b6204d605082a5054e1fea07cc0c3003e02e427288988173030c03480a103aa076407c8893054a0b140508069018603e444982a50172057c00f8e0709da227c0e1871e81f3057c05081d90486374407c81371ba903e60ec81d502be02841218d3304e20b1205cc0c302be01a405081d9017220f441d82a5203502e605c80c302be007c03480a103aa076409a8893048604e456d8d331ba21d343a587470e061cb43e78bd501f21fec45a8fa7114e2574138842d082a375209ac0c302be007c05081d503b20a945b3875b0ea61d543818f350e8e1c9c56d8135027609ac54e826502c2359420888991ac211a47b7413b81420a9400f8b670ea63cd43aa87270e8e2b6c09a87a90eb61c0c09d815f003e07546b28263038104ee05082a503aa076449a815f026f105421541358172030c0af80a10a2a148c0ec8dd112ba225c09a8dd5050216647d381be826b030c00f81d5003607640068589153a228c04f840b02d502e6061815f003e01a405081d503b204ec09b8069003e057c061813b0142076409a8893048602e46e88187082a0a1a09dc0a1107a211c41d82a50c96090c7e4813d03161d343a5874710921d4439687530992257415583f102d6210209bc8b1113e1b2415282430c6624cc13e8d32826b04ec0af801f014207540ec86c9054a06d457b89d90e3d030e0ed81d906a6050c0a7801f018613a409b40c383b607641a98143030e024405080c3054a007c364813506aa191c0af81d515ee0a2c162c58512690a2e7fb81bb102104de26d8846818707640af81d503ae061c09b80c3050f057c0ea81d9050e34cc6ea827112690a1e05081d503b20a1c49a413783b607641a98143012201a441e801f029e22c42718137110604d41aa864702be02841c881d7082a38ac6e88da306160a2c36386a2830f10ac0afc01f00d2076c0ec836d06e211540c3883c803f01a40ed81d9117a007c1af836b114a061c427401f83b60764050815f048622941a98143003e075400687da82bf01a445e81db03ae07646c98dbb1b7a0c14448815f11da0cc441742ab8d9225245b387e4854302840ea81d703b2351469982871a4d07060ed81d502c2070433d4237842201c460041c181ee2a6a0cbc2ab036a3fda0afc1db03ae074a09bc1db03ae07641aa83530d5e4362061cd931a4e09946d240b98142075c0ec824306ce364a034c98700d1029604e842a80d30754034801500eb075c0068b4880d706641d540698142075428a852303b22d440348599126901a609b807500d601a405c80a480d701ac3f44075826e003400a807503b6075400d81d902be030c04f8503037e0d4c0cb9014837f20ec04987f48187076c0ec8477001a005403a815f0fea02840e080c31dfa1b1c4d4881882bf02840ec83670486300a09bc00d002a01d405081db03b20ea409b8477114a090c6044137901a075400d81d9001a027c42780930a0502e60ed81d906e20d9c42b84771061029600d800d202e027c21540a1884a02840ed81d703b23a1c85487df0532166c35486b1100e068c0cd835b1e5a1fd40ea81d90ff6070c15e835f1b6a352413287b48143028405c83e3084a) (ReplayFast.packedGroup 6 0x3612136c26d09c60bdc29b852b04da104c0f58a2085ef09b4271859105ee014c3b48fab01920c3217bc59100a609b4271852105ee1da22d0c6af0d4a18f217bcb4100a63ecc03f82f71db11646136841309c61034217858b97ce2092292c525056a0adc2b345718ae20db41b58a048ae70db42f14537815a14da2b8cac306e227da2b3c90906e22512290c01f009e018c2b98520861b16b45a08035089a0e6403f830d028e03ac1ab85618d4a173a2aac6b70d52013c031857320b6121431e45538d6a0d8a29fc05517ce1d92292cba706d60db44e6448f8732123a136c1eb04da09cc630448f8a82123c107859884db358c0f5c26d03d609c473a40f981f224c2291ce6d07d630820f5c4e30a4a02b429181eb0a6f007c29b43f589720fd20f5c26d03d61494291853f0826254c03f808505ed14fe209895300a63b6229dc3eb1951149613684e30a46104c29289530a57007c2958537866a0a7c2cb8063071a17f47bf452b816a1da20c8c42b0321149629187b9082609b44a9452384de09b4655420f8d0a083a290d05b0aae12147bf451b8b962b9a27fc1c901a1138e2718d6304e213fc271851b20f239d228dc26f09c632aa289c03500a60b72281cf1720ed0b7657880850a2e0b7412743c397ce0f0c87544ff89fe138c6b144ff89c62d5227dcbef00e9138e12d826d09c634e227cc093133913ae0cf820889cf01543b4442d8dba196c2c8842b02ea16a421644e389c641e4139826d18c1139653482a9159d138e13a826d1b090b7600f80230412051c16e83b889c334d488344df8b26003a26ed095070d136678b809e8997252c4a38e1c893704a424d443781160eaa0afc15f086d13262d385b9103d131e29e8b6a898703ac0b742d5a15a0b52260c87d070d129661d894289473f5404882ab1a92098c6da413d94ce2ad409e8ac489370c14379449981a22d7407a83a888cf051c0114439951e37621e5c93d14aa25d21c7c35f10fd05fe36f817f05ce0e3a035c2d106e601aa1dfc2490296400c7804033807200ca1d7c3af077e346c2368d02877f115c22c8d0a875f2444691439f8b561dec2178dee872312b436686350f92190a1c7c61b0c790e2e32683690ced095e14a8256817b1adc2ac811307a9006e05e801a870702f41c14345817a0eba186c0bd0bf10b3605e866a856702f433f40f1817a03c2156c0bd1905091e05e8c1a848702f4494415b817a056a108c0bd0bc9083e05e85de840702f45f641c1817a30120dfc0bd099506e605e838e81db02f407641b3817a0e2a0d6c0bd1e19067e05e8f64832f02f41014191817a0d12071c0bd01c505d605e86be82df02f40d64153950a088c4c0414f817a075c33e86850b1e3d94184413986960b4457a40bd93762ea405e8bac81af17641828b9f1e0614ba061cb710611029e2a080a68183027457340bd87c20fb421c40a78af21a342cc40a581ae0aca051c3ef03ea0c340f081e304ca0e3423b406b877e064418d86a500d5024e30385ff061101d60838eb906dd01a684a879c80cb05bc03d404982ea01e200dc0350ed2008c064815a802b1edc85f400d8092028403482ad001a0244052400d802a01d402480a100d20ab400f81d50036075c0ec800d10320de404f8c5718da083c23340158092028403482ad041600540ea81d7001a0194038897680eb0124034807501420ab40ea81d9012608447c740938142075c0ec82431b2101d602480a100d20ab4105801503b200340388243180101a60348075101a012410581c1003e0d7405081d50036076400682430fea053c1bc837310061f9404f87fb0c96138c060819680d3012410581c1002a07540eb81d9001a01a203ac0490416070403a80490416007c050801503aa075c0ec800d07960e14051883a80eb0124105801f06ba075400d81d7001a054c1c083cb0382027c0d980750272030c3fa81bf012641c463686ed041e029a03ac0490416028400a81d503ae076400683cb038201d43fa80a3848601a203ac01f07020f2c03a86ef0036054c006809f0092082c0e080a103b20b34049c0a10146006c0a9800d013e012410581c103aa075c0df9071017a084463640758036054c006809f0092082c0e0801f06ba02840ea81d70eb6067c0519071012601d46368893041e0e7a0cfc75b0e9a012410581c1003e0d7405087fb0fea3e8c7f740758142090c00f835d0e5e1d3412386a11fdd012603a819f009221a20cfc1c10fd2028400f801b03b200341e5838510ae027c1668830809320540e080a1003e0764024883106f2215c1218db480931fa40dc8049038202840518391003e024c0cf83730e12215a0cfc1530cce007c42c8387033e053c431449787b6330a24ac08d0b02094a249c3fd085e2f9a21bc9dd12b23df44fe42f7803e0e54073830b0192031c16b82f706ae1acc07143838aaa2cda00ec4370039003e00783828923003c2e6448f801e1a7a242c00f0a6d11de007905288ab003c2ee4087801e021a229c00f0cb90536007814c88a3003c637444d801e2c5a04cc00f013110ce0079028885b003c2c5442b801e2eda214c00f0925109e0078fe2884b003c43241fd801e07f21f1c00f1245039e00780e6877b003c816411b801e046a1d5c00f0bdd0ea60078f808743003c4f8438f801e258a1c6c00f1d3d0e2e0078e7a86df))) (q (ReplayFast.packedGroup 6 0x22c0fe808d07be2b9c0f581e103c6125483b8579011209445b88eff03c6007c1b785e5047907f604180ce834b129c06083eb02a1056e5e68c7907d632020a8cca904ba372a060ccad04ba374a041c08d03d6078404181510182146c5a384d882a3020c04681eb05ba030208dc6110c1e25341f586428183030404681eb0c9e07f411e40838182020c0ad841309ce1122072c3e71ce1020e20980c103d607840f1801f02b603240638449010619cc2e786ad012e103405e830b02d605bc07280ef178a0bec28c899e817b025c206816b0235020e06084130892056c06380c900da07ac11a8987011a07840f1801f081a0b4c05e83b900c606840d283bd01ce020c0a681510226038c07683ab178a1cc424382fb11de1caa1dcc0630826112406380c902261cc437380970771112672e8e7307ba39a21dcc01f00c6044c1a9821916f2046c0b743538bb635520adc41312a60306060808d07be2b9c2e580c104b602340f581e3003e41e41ef8ae71b8601d41ce80630b9e1a9436c84d5210a18da060c0c1011a07ac0ad82dd972201b400f808515e2093c2bf80e70c69046e08e8b388183023483c8413130e096c0f581e103c6007c060807500c6173c35386a50db225546e1839d06a6025c04e811b05b90d4e00f80e706b10b767b890d30a560dc44ee40c184b6104c046907903d6056c6e189871aaa01b406081e3003e025c206830b04ca16941698de11bd50b4e05e83630e56416c0898bc482b708f4060c08d02b603041ef851a8183056c2e580c083f72c546bd8c3507ba30f2060c1eb130e056c11a808d05b6025c06082d303f60b7417483b906a50b766aa82751c9616f42dc839d0b450b4e0f581e105ba0f8c22482d706a507f60f190eb20862f9c02f8f190c4a07f42d7808105a60f8a0adc1e915c207ac11a825b011a078400f841320f2056c20683df15ce09fc875904317ce017c08f85ab033617921efcb4715de2dec2ee415b83d608d40f1801f09ea056a13fcbeb07be09fc60343df87ba0f7c60544f5827e01d4031415b83d608d4290813f88261034089858a811b023400f81eb03c6164414f80b5033a0784039823c811b07ac023808d027e07ac11a815b077f17e44a682770a7632b2187cbdb1746337209fc1f703d6007c0f1859116820f8c11a81e102b60efc7d98f971e02027c5f3819b027e1044010415b83d608d4046825b04ea0efc6f88f97181a2f9c7bd408d811a007c0f581e30b220a7c14d81a30352078423b82d706ae158418740bb8b1a15ca046c1eb046a0c3c1df8f990a6e05ec0ad84f516f607d40d78bfb011a1cf425380bb19550efe0f58047077d15ce36e80930a4710ac31e43bf803e07ac0f181f9052607dc1df82350b223d542f244f5846a14dc067430f803e07ac0f1859103c2159c0f5801f0aaa0c3c1ffcaef074e138c27a430f803e07ac2aa81f703ea07e411a85370732078c2b98fb31f2e3c040ad83ff17ce068c2fe85e30be2011c2c7830f004300842918e5a8ae7007c0f5855503ee07e411a85370732078c1498579077e123c2f88f550ae6108c3bd8be70c9a09cc327ce7318460f94734464d94fa32722f2c77b0b1515ce0f58235019d14de0f0801f0b8a15cc29b829f08ee19342f24573968207840fc81f70ae60f8c7d98f01013e19360cd8415027d191e00f80ad053e013c1c681e7001200e47f380cd16e1190e12f8dd28c7328b450d89cb0276292231bc6370c7118fe00f817b053e3c1c2aa45a799f230740938e508b4b0e742d285a68c7324dc1b389448c6f0aec1538a5706ce29aa126c24d018518d61f189e7049d18ce485893b12a204ec49345dd8bba18cc1538a7906e22752319c90b06e22542308cc2b04be300a307cdcb04be39922fec3590cc6030a2fccc2b04ee2f422f2c03f1a2d173649883231281168e4fd837106ca2b44554865b0b990ee604283b9049d15be2aa8567853e11dc0d1829b09c606a416b868e8aab16d42aa44a7980609745e8435386a611262d182bd124910a64ce908a87ff007c0f5854502f6124477285551e02138c2bc820f0caa13bc0c881830d2e108c1748109097e178c3538573127e17ac1ff84a7089210a41398c171c6e38d423d83e51c6110a66518bcf193e11ec1f28c9a82f7007c0d1819b085205ea271c545150d0efe1df84e307c513562b382bb054e29ac1b889d0811b007c0f581e300ea018c2e7825b04e60e7463e81f703f21a9400f81e300ea172c5bd82930ae60efc046808b1ee229f42b7857109aa27e42788ccc8ae717941f145678ae6159a187c39d0ace0afc18745f1832216620adc15b04b609cc63a45e595d2138e0a384e2897f179415e84be8bdf04ac0928d1c875f0ebc09289888bcb23e415f89a08bc7132415f873c8bbf1cf4198832b054e29322eec2bf055224141b8892a82b7325c12e8dbc823f189408f815b0741176e26482bd0b49168e2d182a90bb5168e2d189fa8bb7295c1b289d08b4b139415485a4840707a4570816f067e080a2e6c6050dae1a522e2c04f0b2116f62de81251a2516e62e58d550b7213222e1ce591ca611c467c45b9857a0aa48368a690b4b0cac52645a386e20d945688f59155116460318eb9071914ae19586fb06ca1ba2271c24b0187007c0f180c285ef081c219833f02dd09b6009844c83d709b40f58d6304ea) (q (ReplayFast.packedGroup 6 0x7e414280a103c616440f0815b16820f8c1d7808c8833058c07a43af80421064178864105c60bbc023842309610e761d7839c88470a14050811d01ea11ec220841720fe276a20cc34d0831023601082e305de1b8c046441982d20e1a0dcc1b905760af44a843618c6239420bcc5c304ee329c6288471194105260c58285014205e420584f1070e05241b043f5957e26bc1918a92873b0e741fa846f08e2390a1face3f08e639521ceccf119e611b467b408d850a02841cc809d05b6058c1c380f5049602320adc015050a02841ce815b07ea3e5c2aa823d1e022f9c1ffc19b075a42b425c83d687eb2bbc27143df993209746df43bf9b8e097465143b99b8a097464f438387060f520adc015073a151414280a103c216442b3815b1f2e2f9c77f88248757163c1c3415b850a028400a81e10a8a16442b381f903d2028c0ad80f9002a0e7401084e306f601fc067439d850a028401c82350add0dbe1ad837b0691032e311861f0611005600a80cb047208fc0fb876912950c3e229814d09a50b761d281ad0ed106e64a282bf15a1032e06580151295032e065823f00da01bc056828501420e6406482dd03720214185830f1ff60bf21b0c24b0611032e29480150196252a187c4370985032e06582dd850a0284161c5c51f65032e11f80cb031a01b41cc80ad019206e4010823903f209d41c386d70c0a1904155cbf1096109d614280a10696092c04982fc819700544a58063047e01bc00a819d03ea12e4065840b085e2f9c21c40cb80c63ecc01084170b020fcc26480ca825b3e5c5f3812c84e72c0c13881fa849b143c58e41278c56049c07d41fd95b228044d78ec115ad05465038d68802b0a14050823f002a07f411c855503ee07e40108b4702a210f415541fd8a52005600a823903ee07e414280a10aaa08fc010815103d71da42514151850a02842bc8293091e3c5c0398ae9006e34aa00ac2850142155400a823903f20e640f583610b2e17c200ac1eb050a02842aa823903f202b41b0848f0c820e642f885430a5a008411f862903fa02b40108399047207e40fb8fb3027201bc1058285014209241a5844709620bf423a811d08aa122c5f380af02a200541378cc9049a117458c40159b0235b46ab80151af9096e64e826f1ab5093664a8cb9196a093465f401588da176400a424d8bb2116400a41eb847207d40f481eb01f3108c25f85e301f1032e7d980ad01922d0410c80cb0ecd07ae25c81ea83fb06341c3417397ca09bc0b941eb80420e6411f82850142155411c81f9015a0d8424781f71f6604e485681a59afe09bc66541119f2e2f9c581825904fd03e625780f902f61f14858811112821d0437f8b6e8273032403f81b902720bf20d0cd3d04ba31920c1c2c318c6097469d417b925e0afc546415d9ab609646e1415b850a02841cc8579052a17c207cc02106ba0aec15e80f882a3334c1378d86823724c485088fc81970a14050839904aa047406540f181e22b2c3258ad081e33eec56883cf1f89022e1a6808b15d1032e1a6816e811b084418440838346069c0c384bb1e71010e340868902e90086010804303d6020c046803903ce143c84c825317210236010804303d6020c74d808d0236032c1df408d8042010c0f580831d36023407880cb95e2143c7984021803e07ac041815102b6032c0218e9b077e007c0f5808302a2056c82780cb1d363cc4286804f053e0164010415183d6020c57980cb03d6020c74d8952819707ac041801f019605440adc03903ce013c23b829f00263e320a8c0cb209e09d402181eb01063a6c07881fb1e6214340278059053d032e0f5808315e609d402181eb01063a6c07881fb1e622e4477b90430a1e333c58e404383d6020c51b8009154e3db474d804320ee069412d827302b5010e06585ad1fea07ac0418aa71d36254c06585ad073207ac0418aa71eda3a6c00f82732146010c31f829b0c8e06a42bc852502ba10b43ce4043819607ac041859509c2032c2d681eb010628dc0218aa71eda3a6c292817b030610242f240cb83d6020c51b8009154e3db474d815120ee2e2c7d78337019a07247a18393019613dc39580590042096c13f415183d6020c2a2801f0aaa0ffc88382f881e309d4139830e811b096c13a8a80811321f482d40838112020c04681eb008e3ad424a841a8183068407380f08113020c04480c102a1023e18583a9011d0546655825d1b9903964fd836515510306041825b011209cc63e40898182023483b8f17011203040f5808d20ee022c2bc82510186153c11a8b710022125404181e30416007c0a885bb02d616a403a84510d4e1a942af8a8b06ae0f4c174804701c9057e152897314a60c8c4be40e587ea39cc7198e5d01ca14c473b847b0c5a39bc2eb856c82a307ac24a90c909c621f4023841908921564159408983d6023483b808b0af2094406181e30106030411a898702a202240ae8b71003e01d40688451038a16543528a8b04e632741ce864d02be0dc456941518af209440f584952192138c43e865b1aaa09cc0f5804708321a1c1598383088e12ac5f240c1811a07f4060851b011a020c06081fd03d60f7c02383be8183020c04682dd018241dc045824c818307ac25380c107d6011c0a8424d83d6023483b857904a2093416e864f0aba08f216ec083011a096c1398c7d20ee) (ReplayFast.packedGroup 6 0x65c77b815a82e33a6c412415b904a152c2a38e40827f0a14050839902ea0a7c065855b040d03ee47882bf12d902c610981970445022e1918a2680e3067c103405780ae00840098a3700122ba41bd84e30b5a0dcc5538e9b05c6173c35386dd01f6015c0108013146e0024574837b09c616b45538e9b0115015e010805707020dcc57480b1066a0a5400880091eaa14a40098ff5150e150c03885e480af15e4009828501420e64010805706f61a242ca86810b2e2ba40448011035205d40cf80cb040d02ee0ad8c5c80af015c19a80ad0176004c03c4057802602ec03c813f052a0a4c02b80210d3a0e1c1a586ab0b9e1b743538013063601a412d413f8176014c14a82930026015c2bc82850142008439582f9091e03440e2838706961db417e4139996232ec1f28bd28177015c01085790026033c17c85ad0b9e1b7409c80bb080a10bc0098057019e0be42d685cf0dba1a94111839912ae2f9c0df83d68177004c02b80cf05f216b42e786dd0af2008405d8139866a2f640d3834b062e1e7412d40bb80260be42d6808b852620942f28ef72086333c7aa40578026021404585ad00ae05c476c4057811616b42e786dd0d4e104c206842f00ae008403f834b00260bf441280bb01f70c643ce896481773bdc62a83d88117104c02b802100fe0d2c543854105f9015e010807f06f20d2c042808b00260a140508399209202b419a829500ae173c35380bb074a038c0d940bb82c60c6c77b882480af0214010807f06f24124056833505e61cac02b8295015a02141cc81710271015e0568335052a04fa00acc5f04ba34da009c0150b96005400987df017603ec7cc80571f5607aa0bccc7b04b206848128bca8177008400a80130fbe07e411f854505e202ec0098f97002a1f7c5f38641215a0f5a05dc285014202ec25c401d86b60bf42a0801c82e70b5c1ad401d8aea197c1844013802a06bc00e80150b5a004c648817315d2425478b417380260dcc0104171800e09b204fc2830c420c22009c01d013e08d400a8285014216b401c847700263e0c039409f813e172c00a40f982e605c4137817919620f8465d409f813e007400a85ad0732008478b8ae917c203e436e81750472185c0fb906104e905e61f3849682e305c46b583e11ae105c61f383db1af1056e62f83dd18c903e6010801d013e3c5c574837907de00542d6843d17c2022c2bc83990b2606fc0e590ad078e06b40b98073006e08e45f3839f1f7a096c204873d0576343c6bf826f19aa32dc2378a4a813f008400a809f003902f615584b8813f02b47c181f900de01b414280a10d3a34d42e58387011612441a582490b5a173c35286a7015a1a742e58d35050a02841cc8eff037e027c29386ab017a10e204fc2f310d9020e8698ad2803b00541bb80150b96008411f801d050a02842a2823d052607e424881f705e20b8c00a85ad0b9e1a9c35285eb01063d5402385e481070e641bc8249039603b41f1401d850a028411f8545047a005427a80ce802b005400e80fb013e056c14280a100420bbc17181e303c22d1c2c882f101463ecc14d8f0103d207e407c864101063bfc093c27f04be07ea07dc285014208d42e2829a81eb0a1405080630b6212144ce409f803a056c00a82850142008417782e303c607842c882f101463ecc14d8f0103f2066c0588187013e03d41d684b9037203ec13b825f18fe313c6428bcd024e320207ac28501423c040d180cd034e03d414d81e91f660e6401080f9070e05c41b181911ed60d0c1088bf121ee160a066cfcf06b6198c184401d804200741bf80cc81f7190409780fb0bde2f8c0948c4a825f18c40f240cd819a011c00a40cd802a008400e83731eaa14a40f0807b02b6106a046cd251a120fac5f1401d802a0a14050802103c607842c8808d06f6007411a819d048a01ca00ec08d050a028400a80a303c616440f0815b047a07a40fc81f705260d0c0668021070a01ec1bd82f105de0e6400e812e82e31b5c07c401d80f6008449f81790d1605c40ba860d003a11f410880ed1eb504be32085e303710076010807b127e05e434584d7097e1fdc1ae90ab094203e45f8812f0b7a173415d817b15522b1400e8aca825f12848368d6915322b14750812f13f505e634981790dae178a0dcc14901f606e413b85a68373314c5e74149a14e052413b83608293327c3158ca2819b023400a81e3050a0284010823d03f20d0c05182f10b220e64066868b02ea011c0a48211088e19048568627090630ca0a4c01503c60a140508021047a16440fb82e305de033c5a083e305b61062066c08d002a00841bd8f5502b6011c20b408d802a0a1405081e30b220784046823508ee06740098048811b008400a82850142078c2c8823d03f207dc149808d019a06e405182f105de056c023893f03d203e425f8641075e05220b8c171039505264c4899100ce04942e685891a120fac69240cd83c60b8c177828501420524066833717420e1c125824906120f8c07a844509e105260f18b4102920f8a046c021002a0bc414280a10146023411e81e901f2190425f8047073a0ebe1dd8824873b008417882ef06ba011c1ce893e811b008400a823d052607dc0fc82f1050a02840f1859105c60bbc1cc808d019a0cdc5d083870496092418483e301ea110c10884b10ec1023600a823d03ee)))) (q (q (ReplayFast.packedGroup 6 0x337204dc25d04ee37c2035c02100ca01ac003809b171608fc178911d05623c641629097096e1fca07fca13143e05844e1409b80d6019469686a7208e072404b809b1fa20e82035c02100d6001c5c5806506fe08fc61b823d05e200440f4820901fe034c162406b80d6011c032802106e601ac2098007012e093c252408d93aa29d453b8ec112f501ae03280210702001c0358b8b0042023401f806506fe01ec61b823d002243ac104872b024d03fe36f8f8681a7034c08d82a714a242844bd40d3857e0aa447990a1123d02ae07e80fe80d70194010808d012e001c1b9824f03920e4c0b182db01a613dc055806b047a3db4883850d07aa049a07fc1fd0552274c5388aff14d90236003808d047e2e2a046c06503920e4c04680071442259c12c851715e2255207dc4b705a903d60e2817c805b1394254802c811b001c581827304b241e413f4065800e3ebc0108065223a08f40468f19208602ee0238824811b001c7d78065047a011c035c00721d62092033c51704050196003823f1f5d0106010835d057a0aa402084e515fe299202dc0630dc605d202bc2bd095a1392020c2bd05522742016c02106ba417c2724015993e09dc7284013857a0aa453040078026001c00a802d1f5601e2016c013002a001c016908d00f100b60098007050a028416182f8802f14cc07f4015805a00841c08015005a001c00982f9002e3eca016c02d002b001c7cb87df17ce004c02b80151d363db413f825d0119005600387df00ae3e5c5f38111082605e4137825d034200541f28be8805b001c02d804100ae0a6c016806280af001c7cb801317ce015a020c01300b6001c7cb8041053a1cac0ff8f0107aa0ffa02dc00700260be47d98bc9053a2b2402bc12d1d36049a020c72b053a179a016c28501420eb40cd82991e02155c2d884f8800f004c003802d0a5201e2016c00700ae008402d817f00c63244010800700b605fc01681850482004c48d838106fe2f5c5a28041056e0ae447e81350f261d1c0358fff1275016e003802d030a015c009802100b6019474d8067029a023609c89d707d622e2033cef706e609141d6819b0ec9019602b894a80b709040318c911236019474d8c6700ce04fc02d4067856e0ae4867406596ee17442b5856501f6019c48c405b8042246c1c0804181f62f5c010835d168a04d43c9874706e63ffc84e82bf122900b600380210316016c0ad80130176015c0318c91010a2bf401680410f9a03ec07a808c8083016c00380210316056c03181ff00ae324404280bb15fa004c016828501420e641498201044603ec046804100f6019417b415b8dbe0eb432281c0827f0dfc010405b800e008405d805b01eb01041bf807a80b7004c05d805b004200b43e6800700ae03d414b8c9101f6021457e808d80ae2884138808d188a049426840f580b60084003837317e5016e010800700ae004c1cc82931dee02ec016805b008209ca02dc07b00ca016a05dc529000d016e1ba8169163a05bc28b805a80e309dc13880ba800f001c02b85ca805b1f7479883790499001e003801305f202b402b8021005a0df404e84ef1eaa2e8420f909b00a60912016c01305f2001c0568057050a028407a8f5510fa0a7c03881ff005a04fa0a8c61b06c50536137827703f63a6c5bb8bb50ba104fe067877d083500b617c802110fa3d5412080910316026c016813f029a0a0209fc02106ba04fc15e82b9145227145048a32827f00841ae813f056a2b2c4fd8acf1d82268209fc02106ba061a038c01305f202b4003802101ea21f414f8f5500ae0e6409f80cf083a014c341868b00e104fe77b80211eaa0be40c58b1d0136145c2878f6703ce024417c82db104a0a04208813f0dae1814349413f80420d743ce822302f503d6003837b004100b636b81c0802f16d407a400780260be405680570042001c7aa8387013a2e840269099155609545a78257089a145c28f8af300763d9c07c841f166a005a003c02106f2004c17c80ad000e1aa414f86a7004209241a58285014200b40ff820106360e842128337006e2bcc13a86e2805b015c010834b000e1aa400982f90dc604fc883894b0026015c010834b000e1aa417c86e3027e441c056829f0d82026c3d380910af6004c17c80ad053e3bdc010835d104a056c1118411080e12342e381511cae00841ae82bd1e2628e44e28a3304e200b20a8d06d038e054451a415b85f2033c4128411080e0f5c1d185c70956182209fc01305f202b414f8ef70a1a181c7b3820702e23902003c02106f200841a7834d04960d2c02b828501420e640ad8007019605d414a8318800f015c010834b04960d341a7815b050a0284003842b055a02c6049863c800f004c17c80ad050a02841cc802106ba018c301879d027e067c0cb8ef7000e0c240f38825042202c476b80910822101c267817ba0da061a0adc02100260be40568399009e05d414f815b0382189418a816f212e06a40bd84b305e6151c0d18ee68353189400982f9073202b4027829f062a05bc0098e9b00420bbc17c81a315e6033a0d1c01305f2425c010835d0122032441283d91f7a068c15a82b920be2b3a0d1c02106ba061c15e906d0b7a25a20c3c96d148a272c7608a4682f7004c84b82f9015a013c14f854d09660f141e887a707ad056e00982f9015a013c14f850d040e) (q (ReplayFast.packedGroup 6 0x1c00480c7006a008411b813d010240ec21886b50c7a1a9400740ab800e355454c800900c202ac5338a8d158a0f3c2b1810f079230fc55a40ab80120184010835d1c5d01661788ec5018e0324036861917e20d8c35286ad015601641c340ab818e0324036803502360214046401380420bbc2468007057a0aa48368d13149a1b440de850102461e5c3c1801314c6184c23c8fdd079230fc52f401380420bbc68982a9057a1234003835d0c320d8c023801314d613cc237858908e6062204cc70d000e016c004823900ce30ea02fc70d1d8a41e400e86890d1a02f202cc095013100b60038ae700420e041bf8373049e4034093401b8012006c02c8007004200b41c0837f06e612e4055823505e20b8c20083f300ae02442558149025e017c1c440aba15a3b9a048ca0b155e2b7c09d8a7680bf18b41958a9f13c60e2c541405792be264c4bd813b137d00b6010805f05e2001c6aa801b00b212e40168e29095605240978277026900b60038057005a0ec202fc0071aaa006c02c80211dae2ddc1a9802d1c5212bc3168ee70542315425a402d857a1594272401b8e1a016c00d800900da0164010805f046a0b8c0f1800700420dec86183811aaa0e14004809100c612ac0168659018216e425c80aa8183099418c80870b06032a055cdc504be394202fc0ab00b7002401a800700422b9c79d8f170ed20e4c1d281ac80370024055805f1a5a1a94353839300b60084178823503aa031c064806d00b2018c00382e303c60bbc20080c101ce031420581130b061cc42af83090bd603b4090801a818b12dc85684011a5a1a943538393018e032403180fb010e101c07680fd14de2b6454980c5065609a207dc0c7019200d408985830e62157c184830f048617aa073c00900da02ac0ea805f072634b435380c7019200d425c80fb01ce121a07dc0ed012e0f8a060c007055241b468980c109723452060c129095225f202fc05b004202ac1718091013a00841c3805f0059016e00480ab03aa031c0648035000e00840c590cd01822bc4042816f0a2e147c127833f023a189c1b9805a815700240648059000e1c3411c8067015603ec1e18009006a34b435384b901f6025c11840e7812e0472055c059000e0024386823900ce051c0f48ae1019201b401a85b9023e03ea033c1e915c2031c064803501822bc40428066811b039c08e816e80d7028415288b4805b001c6aa84ab0059017e332901c80b3001c010805915ce0e040038059058a2b9c2c2802100d60dfc1b984af024d0166004806f15d6001c01080590d1234b4340805f001201b45d986ab011a08d417184b906f60c5c7fe83530259023603181750012001c11c819f04120c4c78c876301550166004808d0a8a0f1c02c408f9bd209746654059811a151404785990aee1cac02f805881f303e40a583dd19be09746f9414b9bbe097465f40f9998e09746f340cd87be0efc1ee8c9b04ba370202cc06309fe044c02c84b915a9023e010808d001201b4037854509c60d2408d85990aee0bbc11a872b0e1a017c0038387077a07147df817d011e2f14207826506a60862046c0070e560024036823904121c3402f806f011a34b435383a1015213fa046c00900da08e402f806f15d6001c3958209004202341c38ccf208602ae25b80f8811b00247df8bc5097203e2020ca8706dd00b6010835d00820234152802c80bf0024037806d01220324063841300be0e4c3868d2d0d4a1b6c20a840d013a025c01180e301da42b426684bd000e00841ae84b90155017e0108009000e41e4386801d0d121a04209806d00c61034089805f04720b8c0668353084a0c5a066c21916fa0e0a02fc0210d021a24003841300c607a45f38ae1043205d402f8352803b031c064806f00da1cac04e8097070e008c1ca80e701c60b5c06685450039051e0a38dc904b2357a0a3c2710efd04e619485df0b7d046e171835b0296051c1f140ff8a822a1a00ac639002a0aa42c48a1e80bf165c2c780ca802b00841ae8639055203fa007c097013a008c1c3814702e5002600a85cb0042046c178805f001e001c08d8541002a245c370800d08a2146409c84131dfe002409fd077094504e600a8007001e017c48b86e10b9e16ac4128a2107aa0964008907712a9046e003800f00be245c08d80150dc200342c9858d0a4504b685683b88237017c0318015000e003c7fa8916817743ac78c904280bf001c007823f0a8a003400a807500c6173c35381e1004208f488e80bb03d22b8402f855d21d60e847a88f19034e0f641fd877a801f033c04e80150b96033c00a800f03920eb40318ff4801f046c0d8800720f23db400a80211a6a165416d80d3070e0d6c16c82d1001e01a40ae411b8042001c00a85cb019e0b6c83c859501a6137488e835a81a71a940db406585fe04b200ac06500420dfc032802107020052035cff3057e0aa44794015800e046c5c5806b00ca00841b9823f223a0bc406982b11e320b1484b84b7024e161413b8015026b335c3168cda81a7001c08d8b8b00ca08f4010823f06e601ac87590e901a60ecc246812704ee097c63d40d3800e046c5c5823d058a07a4069412d92620a9c528412780420d740938633054e29e44ea816114b5049e010835d057e0aa4482892b02c2248208dc06b019d044611786390552413204dc09b0ba6) (ReplayFast.packedGroup 6 0x7c1d44081842e087a02fc0811349015e04589708077027c0ba403386d20582011c1090216008a010cae1033d006e00d84e10b96165401085cb0826015c010805f1e7a007c2e58007006a034c0198413011a027404b804f127a0d6402a846680670084064805f0b9641e40198f828043033c884808d0b96017c01085791e7a006c0038b5d01a6020c02783571eee3e0c3d382d100763bdc49e408d80be001c7014083831a37bc34e4071872e0cfc011816f01de0c7a035c61b059a02c202fc05f0dba34b4038835d0036001c03581d70f9a205442c84ab10fd01ae2e5805f0b1a1b742c9806a810328e41938a9080eb1b1c7b0407180be1b742e585930b1a006c53d806b8a4617fc26f4069935a136c4d9406782a6283a02fc05f000e2cec4ba405f80ce172c20980350356006c0038a7b1db2017c02a8069158d019e035803b0d5606ac2e5801b21322aac53d87a707523e0c27f907700cd01ae35581ab003601c403585ad12fd01ae038801b14f606ac02f803700361aac0d5831d0b96001c49e83fd20862f9c7d580af20460d2c62a806a80e3006c03480071bf901ae6468e0b1c3e33a46fb81571c31019e18e828a80cb322c6a382631b65018e00f84850d29017e3d3805e80c3143428c860a80bf426421340599a92380c13d8e1c809f013c02c89e906ce27fa02cc35f06da27ca02bc00712e9013e1b5837106ca2ab2020c251049e145c2f44033861a144a016c007167e09845904021800e0084016827904ce34ba016c007026d00860038c8880370084083870d00362672004c0091c1900860038906803b35046a580091aa500566a48b191c15004e06480c701c60c2a007c1250201002638e8507217d001e004800f00f2004c0078007003a172c7d7801500420dcc86184a4802b008400980090192003c003801d0b963ebc1c98ed9035a05a402880350f4e01340308e9b2122086476282e306e60c5c856801505720a8c117809100ae0e44528401d801e002455380130826001c83c804d1659004e004800f00f2004c0078009000e008484c801d058e093c01683731f5d00b600985ca803b00240079099002601340038021006600e474d81e70a1e013c129809b003a3ebc762909106fe0dcc08880cc803b004c04d8009001e013400390950b921b740168a1c8027003c0048aa7000e426409f400f8026002400e8021001e010403185cf0d5a00d479d8f1705b9010600686dd09f50076007801d0b9500b6066862d01f100760098009000e007428184a2803b00242a283c70026003c0048545001a01d40318ff500420b8c11a8009000e3c5c024907700a2015406683170271004e00990ad00420024007802d003a172c00980630b9e1ab436c804108263762020c0c7019201bc206809d012e05ac26e87310e92023200ec00f0026018c0f6800f0b96004c856801d005a0104353800f0d5601942448007030612540b58058803b004c85680410d4e1a94007802100be1374355802d0012001c03686e10236125431d82e305de0bc411a86c10b0a004c00e802d081e38b475f86f91c8e369c76180d71a1d01960168013215a06940098009001e00b4856802100be010437086a509ba1a9c35586c10b0a01b4003863b023612540b5873100ca00762e3801d1c8d0196207843880bf001c0e280d1015241dc0168013215a023a02ccbe7047101060078013173500b600984b8803b15ec0af801d010613a43f6401d80420d740af808309fa1e543d490630bc22b32009c00f0e1a001c004806d0dba004c11c801d0037181c03a4013801e00840ea82f108521c2c30a84de801f006c00480070042004c57383930dbe003c320843b1e9e0bc411c805309d5003e00d800700262b9c5d586df0012003c246802d0472014c00e90bb000e2b9c010838106e605fc09390eb00e100b600d800700262b9c1d681991756002478b800f004208d424f802d00ca0e041b982e3024e093c13b825f031d004e007801b0012001c010806d1d8a355400984ab0c820bc411c8ee70306020407f40138082003c4a5800f003600245ae8041000e3b14036802105e20bbc2d08059002603d41c3811b092a107202cc6d70179004e023801b00420bc42d08ec5000e3554020800f0d56002411a849f133a004c17781e305c601bc0368059038a0e1c20d84950235016626b80071aaa06f4246823709fa1e4c3c386ab00b200240688499075210d41e384b1088211ec10c8b27083623dc02f83f115962b4433484c48083006c762800900da003c02082390d562d7401080070102019c03540818d121a3400e406b8e56082457c844f05ca03d41c34067800e0084348872b0412113c02dcffd094501062c2801b1d8a001c6aa800900da003c010835d046a151417181d316ba016c20786910812138c02082d3019a0e1c276805f057a0aa4532900514d5017e6aa802106ba23dc078405b96ba006c01082e30a8a0bbc76280f500b60d8c020838680b700242a2801b1d8a016403680210d5e10ac2bc811b0755016605082a900d500767c3863d0c360822007c70d0036016c7628009000e0084007864105e208e404c80670d1a0072007c01b0042001c004805b00be0264178899d046a12343868ec51aaa031c03682e303a6004c02c80ab079e23dc5338a8d158a043c0078ab506c61ad4218400f933a))) (q (q (ReplayFast.packedGroup 6 0xbac042803505ea0bc411e8b9d026201842bf8345007e007c12583cd01d6104400380e501ce02747038e0508ca01a201fc08505e20bac01f807b009e0b6c1da404f80fe00d4042823d026201842bf834505e22e74125804f008e10fa030c1d904a607e40494035810a07640308535163a094c11f81e303c20bc40618351006a08f2053c38d1f65029600d85b70afa08e2040c20b002a029c05280af17fa085404040af814a08bc04040a7814a08b404040a5814a0204119821b1b3102965fc8c15043a020204ec00719c9026e04d8bc7130a0c940e7409b81e226c204bc26b0e2a1e8c31684710cda034a044d0bd0a223d7a03fc00716c1017e23980d680a311ec88140138bae14ba002c0050025010e002809a8013006c004403b81de0c02010c09d162630fc52e842080230fe408940098012008432090ad00a100260038008801b11fc05a40098012165c0088009001a104c20a840d085e00ec1e5819c807707642bc808900fe196c008839900420a54021805f097100360088009073200ec24685851f2a15ec00682492046033470186810d1213042238174801b0044004859702420764067830b15d22d7405683990af2022404b84b901fe003430e84b0812f196c1cc85b70192010c04b80ae801300445438543001202b470c84150812033c217853f12790026543854309ae002403f89b480132a1c2a1872b09c6004401081d904920cf426b8975127a005418580b521ca082c23a82d70011015e0528e0a8023015c83c80cf0af21aac12980111ffa1cac271812f0412113c25c405789723ff402b80210cb60dec02f408981ea10ac25b40578962432402b86870af2076435b862101e500ee0c69079038a15e46f780d08043150454385410af207640108601061100862a085190d0a19f4010800d0076029c08a82eb025d00ee2a08a870c0a0224342867d219215042bc81d9041e00ec05884b7047a01e2006c0ad001903ce2cb83430075038e2ae812e8197012411e40c9a09e157483f40c585fa083407940bd8416005205bce0b014a352203ac64b09b601d2016ca9706462b0a002c02d019600b435680bd215a0012016c2f5219a0bcc003802c807b00f408680c9016d002606280088193032406380e301f604ba039c073013a07141e38515006e04241d480d080e700dc0398053008e04ba007c227001d04d623281590001047629e8027044e077a080c76306310316080811d018904be11c8014825b14f42f981de824712ac143403583ee07e401a830882430054067410b868e2d9a02ec48100b9033606682e10245007e129824f0afe059200ec1c503020424085801e801300740528df50012384202ec05d024104ae608812787ca384a091c12313d60d7c4fa412386ca0dac55140f98aa207ca00fc177003e03e208fc6a90d621a52047c4e913bd021e871808f0a3a021a08ac115150d02e670580b91c2d00b60168b58823b11b422b8e22817311a4674406b823a02e4035411d9c3635241148dfc818b388422e8e26801b003406240a3801a028a060c6c90181018e36b8062806b0b6401a411b8b3a167c285411986be27b208ac57910b63ff2088c1151c0503d635380f4821f3e24069406580ca3862083ce1f1c32116470a40b78016368203bce1700ee382a05ac3d1016a02dc1e941019c1a384422c8e0e81ff07640fc8295032103f623d844a81f707a457040f982da059c0b740f58d5e1adc35c803a81e32a541918ac081df0bec04583e281cf039c4d2836713190246048832f039e0ccc56040ed86760a340ef40e599c603946ff814519d901e603c805081d7001c1f440e786da0d7c4cb4079800e01e474d83e881cb04ac0948bdc80f3019c03c40e381c60b3a069c5fb0a0a17d2060c007170101e6255849d12d501363ac87af009901460038e16809b001c2c485c0806b0d541ab824908cd00560698e9b000e005403c80c101a63b642098051006a1e9c762849f042642ec2d08dfd0822387470f8b571c3219b402640c18972005400380350f4e034c74d80c11c2d034e00a8ed900aa001c49e408b81d6022a066c92501c9032e35c86ad0c7902e611782211b05023e39890e30b66044a03bc3e71c3501ae0478d5a80bf1b5c34b405790fa0aca026c05700bd0056003804d1d360052026c04d002b0054265406599d211c470f405b89d2256a026c03900ee015449e4015800e426453d8079009a016c30281510dae0d8c2d08617032e019400a85430b1e148a02dc079009a1aac5d9909914f602e4395805b00ca2ae400a40658af241dc049899d0339005603c86ab009a29ec84c8bb300b62a9c10980b900ca24f402a8077006e005403585410bfe3094169406b8c82439447440158232005202dc0531ece0814035844f0d522ba47d9404d809a01e44c38aa70a520dcc02d40c5871a0a7a026c4b9009a03143ce8e9b0efa084c4ab8e46818b013474d804d00f242b4355854301721df418b831d03b6032c2bc8603120503061098956809b42b470b804d087102e600d80788163165c0a740af801a1242055c007071d022600d80888153001c05c40998da60262006ce87001900860f48020813f118447d409b8022091a04cc5690581025e16f8356812328fc517833112d5023e1128e48811b2b0c4d98323152d022e077816e81070cb41908984803f) (ReplayFast.packedGroup 6 0x2bb40058d491c3614cc0048e171c3a004470f862b002637dc85c87bd0e3209f41158c8d182202a400f84a5002a380c04280051611004e172805880234314007c06b016e002e00480770012385c0078e1908c6002a007cd49081e104449c8e1c8017431470f4009802e0024007801904760eec0094009802200246748013002e002c70f806508e6382c207802880170064007805100163fec4ba40099c36003c00c8c11002e00247058089024d005e00c80348027386c00c812a8023006c023801119d2006c0228e1b1a9237f40098ffb1c3d004e299800f0032304408e862d0e2a1e8c85c83e5002637da008c019182200440928dfc802703f4709401180320044033896a8023011c00c8012801f385400780170022365c70d8e1f1a92175c00c8c111bfa002411f811d1c161c543d1852f07ca041c70984030925004600c80671c36387c6a4853d1822009c0e685d7076e2d7c2a8804b1bfa047431680110e2204b408d86c50e36142c07c86490b0e0c1c8104017801e387c00c80471c2a382c22e80138026386a007ce15003a003c17a804119d1003e0078ce900124314705400f803230446a480671bfa007470a80f701be049422d800f1c32104470d823f191a09ac00b871102aa035470183e505ce384c6fb80e108060c142498d96803b007467490c50035007670a80df003230440128dfd024a040c37a87151c360fac1158e0b008e352200dc9750033006c85d8e1f003a352400c8ce91bfa386c1e385431c3a025c70c80298822132a00ec047003737f400c8ce91c16002470d801b1bee007470f805f00432bec6cb401d803233a470580091c3600547058031041600cc006401b9c16002400d82eb1c3d006e705801919d2386c0188473017a003200cc0190012382c5768073007a132a00cc0370032387c70d8afb008e365c6fe8e0b127a18b41748df7060a0abc6188e1480333fec70582f5001335241e0801900360054097870d00a624f4830855d1fae007464682631b6a0024265401d8086001200dc3c112e90066035803f19d1004e7058c11005237f4010800d9c160034674897507d624f40098e1f1bfa00fc0ea81dd0072005400d8d97009e00640268e0300aa00540248987003a026c2a98570803b10cc0e28c2d012a00b2009c00d19d225d46fe803f03ba0bac00a801b0032365a006c97500ee24f461780131c3e0bb417a800d025e0a1405d893c8027005403680371c1637f4386862d127a004c6a4801b05de0ba46cb8df702020c141578e1501d2115429c805d0086050400e40139bfa07741fb812f0e2a0eec3d180131c29013e6088e0b07ba384c02a86e7002a064c0658117010e1aaa026ce0b00be0b8c6fb404188be011c705403f92ea00fc6a48e0b1c360f9c70b805708be3854872893c807f038c49e403b847e00d60238974803307a411e81e9047237dc01c8e1b003200d41788e1e806b017c8658e0a803303dc17d81e9047a08e40198e030aa237dc18280dd041642ec705853100620f74709803503de0a1401d873905960cf40888019008100ee01890dc806b037439187210dee1cdc0828365059500ce2a480332176382c22f8e15120224f2019c0f7078e02e2016c30b018e00fa011c46b026a19c408740219c3608cc608400f9bfa30446748e0b001e385200fc007205d006e11a8d48802318b48078a7e801b007c00680110042290400d836b06be271c7ab8a2a8037006c51e896b0376001c0198fb8804325ac0dd80330181004600d800d000e00444d7832d095601f2008c00d03860044041832f065a15a401089b3009a0302010c61b02660a4424680ab131d0046006801f000e23d43ad87590f5e00b44bc80230b6e1efc55284d70b0a00440898021135a0fc4059895a805b0034003803311e9008e04c89a6803f003405080350046001c6fe839b003e028c04d836d0c0a023200fc02d003e013c518401f81460e6c04d85ff0c0e181400f80a6805b013c00d8f4700760634016404f803607147c9802d8bda0e6c1fa809b1f6218143ad8755005a1e6c3d48e9516ea2c92011c035001a0e6c0508023031a001c6fe80a30136190424684471ede0d8c016403b815a07d40ce8ed50d6e013a011c39b06ba008c0ce80610b6a16c42b8803b0286030c02d403b873615c40e280ad17e63d1a011c35d015a07a40fc81f503ee018c0e28341038a008c01d406386d60e6c2b880690cb60d7400d8a0112b6277c36981bb000e0c8c14780bf0eae0024125873f00c642c4501406986d60462030c0ad033a0a64004811e80b702b40ce80a50531013e036806f00e100b61cd804f0646023c016404f80b626ca01ac00712f20034255887f01560db41b58a5914e63d5c4e940338eb61e6c091400d8066013c0e78ec514c2018400d8abf037a001c0068ab305c2402c2c4879715861e0c0a88a891fb62aec30c8362801b001c03080690dae16dc0308c3f1c2e408c006865b006901a62db8fbf00362afc5618589039e06f42b8807500222af2030c4ab039d00ce0e78061003614a453781c9168e42441d389d314e60dcc256858900662962030c629039e006c5308abf0d961594257806101462a245fa87c50f8e07a43d7819d0b36001c48e4061812207c2027cac10a5229c200ec07f003900ee03f803a807f01fc045403580fe05d200fc23f00fe)) (q (ReplayFast.packedGroup 3 0x14674800d1a9200bc0048e171bfa04a429e862f013e38542f682fd059211ac5af84c701da430438887170e2a000c06d80d90e4a1bdc3d187450002034c2fb8339021606d45b385090baa0c0c3ab875b018a1cfc0ca8db506220a240e8400d801a002401d8078801b00840028ce90012385c6fe81290c5e11ac00680310056382c6468e1b01ae37dc1718e030046104470c400d83d202040048e17000a33a46fe81290c5e126c6fb82e31c06008c70c846b001e00040aa8c8d0822003470d400f8012385c0028ce91bfa04a431780231c3211ac37b87bb01a619bc70e840f00ed002e0048076800b002403b8047001e) (ReplayFast.packedGroup 0 0x38e1b0012385c00180011c3e42ec005400387da3042000c00d00d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25203 : (runProg 6 (evenMask 217) (s25203,get4 s25203 0) p25203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h40 h48 h76 h86 h88 h90 h92 h100 h102 h104 h106 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s25203 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4024 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,(R Z5175 u106 106),Z961,Z961⟩,⟨Z1923,(R Z6779 u88 88),Z1923,Z1923⟩,⟨(R u90 Z2998 90),(R (R (R Z7509 u88 88) u92 92) u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z221 65),Z4368,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1100 22),Z5593,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2224,(R Z6943 u116 116),Z2224,Z2224⟩,⟨Z3212,(R (R Z7734 u40 40) u104 104),Z3212,Z3212⟩⟩,⟨⟨(R Z482 u26 26),(R Z4750 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R u90 Z1340 90) u92 92),Z6082,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z7127,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,Z3452⟩,⟨⟨Z721,(R Z4979 u76 76),Z721,Z721⟩,⟨(R u90 Z1539 90),(R Z6474 u92 92),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2745 113),(R (R Z7274 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4096 u76 76) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z981,Z5236,Z981,Z981⟩,⟨(R (R u102 Z1976 102) u104 104),Z6830,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z3061 127),(R Z7553 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z300,Z4496,Z300,Z300⟩,⟨Z1181,Z5652,Z1181,Z1181⟩,⟨(R u48 Z2255 48),(R Z6978 u92 92),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u63 Z3238 63),Z7762,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4801,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1399,(R Z6178 u88 88),Z1399,Z1399⟩,⟨(R u113 Z2535 113),Z7168,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3503⟩,⟨⟨(R u79 Z747 79),(R Z5009 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1629,(R (R Z6576 u40 40) u104 104),Z1629,Z1629⟩,⟨(R u63 Z2814 63),(R Z7341 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4158,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z5297 u106 106),Z1023,Z1023⟩,⟨Z2122,(R (R Z6865 u40 40) u104 104),Z2122,Z2122⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7650 u92 92),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4624 u106 106),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1200,(R Z5736 u106 106),Z1200,Z1200⟩,⟨Z2304,Z7004,Z2304,Z2304⟩,⟨Z3264,(R (R Z7825 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z646 79),Z4856,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1454,Z6298,Z1454,Z1454⟩,⟨(R u113 Z2572 113),(R Z7202 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3578⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5056 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1712,(R Z6690 u116 116),Z1712,Z1712⟩,⟨(R Z2882 u40 40),(R Z7425 u92 92),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3858⟩⟩,⟨⟨⟨Z141,Z4230,Z141,Z141⟩,⟨(R u22 Z1081 22),(R Z5457 u106 106),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2146,(R (R Z6910 u40 40) u104 104),Z2146,Z2146⟩,⟨(R u127 Z3164 127),Z7693,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4684,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1287,Z5954,Z1287,Z1287⟩,⟨Z2355,Z7036,Z2355,Z2355⟩,(R u127 Z3299 127)⟩,⟨⟨Z696,(R Z4919 u76 76),Z696,Z696⟩,⟨Z1503,(R (R (R Z6374 u40 40) u88 88) u104 104),Z1503,Z1503⟩,⟨Z2658,Z7238,Z2658,Z2658⟩,Z3632⟩,⟨⟨(R u90 Z904 90),Z5122,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u36 Z1826 36),Z6742,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2943 113),(R (R Z7454 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4040,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,Z5185,Z969,Z969⟩,⟨(R u102 Z1958 102),(R (R Z6786 u40 40) u104 104),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u90 Z3009 90),(R Z7520 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z232 65),Z4440,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1141,(R Z5601 u106 106),Z1141,Z1141⟩,⟨Z2240,(R Z6948 u88 88),Z2240,Z2240⟩,⟨Z3218,(R (R Z7748 u40 40) u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u90 Z491 90),Z4757,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1355,Z6098,Z1355,Z1355⟩,⟨(R u49 Z2518 49),Z7135,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3462⟩,⟨⟨(R u15 Z727 15),(R Z4988 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1553,Z6494,Z1553,Z1553⟩,⟨(R u22 Z2768 22),(R Z7284 u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4112 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,Z5247,Z985,Z985⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z6836 u116 116),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z3071,(R (R Z7564 u88 88) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z328 79),Z4524,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u22 Z1186 22),Z5660,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u48 (R u36 Z2259 36) 48),Z6982,(R u48 (R u36 Z2259 36) 48),(R u48 (R u36 Z2259 36) 48)⟩,⟨(R u127 Z3250 127),(R (R Z7777 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z581,Z4811,Z581,Z581⟩,⟨Z1403,Z6194,Z1403,Z1403⟩,⟨(R u113 Z2539 113),(R (R Z7181 u40 40) u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3536⟩,⟨⟨(R u79 Z752 79),(R Z5033 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z6636 u40 40) u104 104),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u127 Z2837 127),(R (R (R Z7380 u40 40) u104 104) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3823⟩⟩,⟨⟨⟨Z88,Z4178,Z88,Z88⟩,⟨Z1063,Z5311,Z1063,Z1063⟩,⟨(R Z2131 u106 106),(R Z6875 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3126 63),(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z390,Z4638,Z390,Z390⟩,⟨Z1235,Z5742,Z1235,Z1235⟩,⟨(R Z2319 u47 47),(R (R Z7016 u40 40) u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3268 63),Z7833,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4886 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1471,(R (R Z6322 u40 40) u104 104),Z1471,Z1471⟩,⟨(R u113 Z2576 113),(R (R (R Z7208 u40 40) u88 88) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3591⟩,⟨⟨(R u79 Z792 79),Z5068,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1765,Z6710,Z1765,Z1765⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7432 u92 92),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3863⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4250,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u22 Z1085 22),Z5462,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2151,Z6916,Z2151,Z2151⟩,⟨Z3182,(R (R Z7698 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z441 65),Z4722,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1322 90),(R (R Z6004 u40 40) u104 104),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u48 Z2364 48),(R (R (R Z7088 u40 40) u88 88) u104 104),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3324⟩,⟨⟨Z705,(R Z4926 u76 76),Z705,Z705⟩,⟨Z1510,(R (R Z6390 u88 88) u116 116),Z1510,Z1510⟩,⟨(R u36 Z2666 36),Z7247,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3652⟩,⟨⟨Z917,Z5127,Z917,Z917⟩,⟨(R u36 Z1833 36),Z6749,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2958 113),(R (R Z7469 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4050 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z973,Z5209,Z973,Z973⟩,⟨(R u102 Z1968 102),(R (R (R Z6799 u40 40) u88 88) u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z3025 63),(R Z7530 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z247,Z4466,Z247,Z247⟩,⟨Z1155,Z5607,Z1155,Z1155⟩,⟨(R u36 Z2244 36),(R (R Z6956 u88 88) u116 116),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3223,(R (R Z7752 u40 40) u104 104),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z518 15),Z4769,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1367,Z6118,Z1367,Z1367⟩,⟨(R u113 Z2527 113),(R (R Z7154 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3488⟩,⟨⟨(R u15 Z735 15),(R Z4997 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6526,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2790,(R Z7293 u88 88),Z2790,Z2790⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4122,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,Z5262,Z989,Z989⟩,⟨(R Z2028 u104 104),Z6842,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3091,(R Z7634 u92 92),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z340 79),Z4534,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1191,Z5706,Z1191,Z1191⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),Z6992,(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3254 127),(R (R Z7781 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z590,Z4835,Z590,Z590⟩,⟨Z1413,Z6210,Z1413,Z1413⟩,⟨(R u49 Z2544 49),(R Z7190 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3547⟩,⟨⟨(R u15 Z759 15),(R (R Z5040 u76 76) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6654,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2847 127),(R Z7400 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4188,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1071 u86 86),Z5440,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2138,(R Z6889 u92 92),Z2138,Z2138⟩,⟨(R u63 Z3138 63),(R Z7680 u92 92),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4648,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1262 90),Z5751,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2344,(R (R Z7020 u40 40) u104 104),Z2344,Z2344⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7845,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z669,Z4902,Z669,Z669⟩,⟨Z1493,(R Z6338 u116 116),Z1493,Z1493⟩,⟨(R u49 Z2598 49),(R Z7213 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5091,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1812 u100 100),Z6720,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z7440,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,Z3874⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4340,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1089 22),(R Z5492 u106 106),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2155,(R Z6932 u88 88),Z2155,Z2155⟩,⟨Z3196,(R (R Z7713 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z450 65),(R Z4734 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1332 90),Z6042,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7107 u92 92),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3399⟩,⟨⟨Z713,(R Z4936 u76 76),Z713,Z713⟩,⟨(R u22 Z1520 22),Z6410,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2719 49),(R Z7254 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3683⟩,⟨⟨Z940,Z5136,Z940,Z940⟩,⟨Z1871,Z6755,Z1871,Z1871⟩,⟨Z2977,(R Z7486 u116 116),Z2977,Z2977⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4074 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z977,(R Z5215 u106 106),Z977,Z977⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R (R Z6822 u40 40) u92 92) u104 104),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z3050 127),(R (R (R Z7548 u40 40) u88 88) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z284,(R Z4486 u106 106),Z284,Z284⟩,⟨(R Z1176 u88 88),Z5640,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2251 36),(R Z6972 u92 92),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3227,Z7757,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z551 79),Z4781,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1389 u92 92),(R (R Z6142 u40 40) u104 104),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2531 113),Z7159,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3496⟩,⟨⟨(R u79 Z743 79),(R Z5004 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6558 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2801 u86 86),(R (R Z7317 u88 88) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4140,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z5267,(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z2096,(R (R Z6849 u40 40) u104 104),Z2096,Z2096⟩,⟨Z3109,(R Z7641 u92 92),Z3109,Z3109⟩⟩,⟨⟨Z353,Z4546,Z353,Z353⟩,⟨(R u22 Z1195 22),Z5731,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),Z6997,(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3259 127),(R Z7794 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4841,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1418 u26 26),Z6226,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2548 49),(R (R Z7195 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3560⟩,⟨⟨(R u15 Z763 15),(R Z5049 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6674,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2855,(R Z7409 u88 88),Z2855,Z2855⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4210,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1077 22),(R Z5447 u106 106),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2142,(R Z6905 u92 92),Z2142,Z2142⟩,⟨(R u127 Z3153 127),(R Z7687 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4668 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1268 90),(R Z5850 u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u48 Z2349 48),Z7029,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u127 Z3292 127)⟩,⟨⟨Z690,(R Z4910 u76 76),Z690,Z690⟩,⟨Z1497,(R Z6358 u88 88),Z1497,Z1497⟩,⟨(R u113 Z2634 113),(R Z7227 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5101,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,(R Z6728 u116 116),Z1817,Z1817⟩,⟨(R u49 Z2921 49),(R (R Z7446 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4358,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1093 22),Z5507,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2214 u47 47),Z6936,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3201,(R Z7724 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z460,(R Z4740 u76 76),Z460,Z460⟩,⟨(R (R u90 Z1336 90) u92 92),Z6062,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R Z7116 u92 92),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,Z3420⟩,⟨⟨Z717,(R (R Z4959 u76 76) u106 106),Z717,Z717⟩,⟨(R u90 Z1532 90),(R Z6450 u92 92),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2733 113),(R Z7262 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3697⟩,⟨⟨Z950,Z5143,Z950,Z950⟩,⟨(R u102 Z1899 102),(R Z6765 u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2990 u26 26),(R (R Z7502 u88 88) u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4030,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z964,(R Z5176 u106 106),Z964,Z964⟩,⟨(R u102 Z1955 102),Z6782,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3002,(R (R (R Z7515 u40 40) u88 88) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z225 65),Z4426,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1101 22),Z5595,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2229,Z6944,Z2229,Z2229⟩,⟨Z3213,Z7736,Z3213,Z3213⟩⟩,⟨⟨(R Z483 u26 26),Z4751,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1341,Z6086,Z1341,Z1341⟩,⟨(R u49 Z2509 49),Z7131,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3456⟩,⟨⟨Z722,(R Z4980 u76 76),Z722,Z722⟩,⟨Z1542,(R Z6476 u92 92),Z1542,Z1542⟩,⟨Z2750,(R (R (R Z7275 u40 40) u104 104) u116 116),Z2750,Z2750⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4098 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,Z5244,Z982,Z982⟩,⟨Z1977,(R (R Z6832 u40 40) u104 104),Z1977,Z1977⟩,⟨(R u127 Z3062 127),(R Z7556 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4502,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u22 Z1183 22),Z5655,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u36 Z2256 36),(R (R Z6979 u92 92) u116 116),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7764,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z568,Z4802,Z568,Z568⟩,⟨Z1400,Z6182,Z1400,Z1400⟩,⟨(R u113 Z2536 113),Z7169,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3505⟩,⟨⟨(R u79 Z748 79),(R Z5010 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1630,Z6594,Z1630,Z1630⟩,⟨(R u63 Z2815 63),Z7349,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4160,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1025 22),Z5300,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2125,(R (R (R Z6866 u40 40) u104 104) u116 116),Z2125,Z2125⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7651 u92 92),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R Z378 u40 40),Z4628,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1201,(R Z5737 u106 106),Z1201,Z1201⟩,⟨Z2312,(R Z7006 u116 116),Z2312,Z2312⟩,⟨(R u63 Z3265 63),(R (R Z7826 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4857,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1464,(R Z6302 u92 92),Z1464,Z1464⟩,⟨(R u113 Z2573 113),(R (R Z7203 u88 88) u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3582⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5058,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1737 u38 38),Z6694,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2883 u40 40),(R (R (R Z7427 u40 40) u92 92) u104 104),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3860⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4234,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u22 Z1082 22),Z5458,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2148,Z6912,Z2148,Z2148⟩,⟨(R u127 Z3165 127),(R Z7694 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4688,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1319 90),(R Z5974 u88 88),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2358,(R (R Z7083 u88 88) u92 92),Z2358,Z2358⟩,(R Z3316 u112 112)⟩,⟨⟨Z697,(R Z4920 u76 76),Z697,Z697⟩,⟨Z1504,(R Z6378 u88 88),Z1504,Z1504⟩,⟨(R u36 Z2661 36),(R (R Z7241 u40 40) u104 104),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3637⟩,⟨⟨(R u90 Z905 90),Z5124,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u36 Z1827 36),Z6746,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2946 113),(R Z7458 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4044,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,Z5190,Z970,Z970⟩,⟨(R u102 Z1959 102),(R Z6790 u116 116),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z3012 u106 106),(R (R (R Z7524 u40 40) u88 88) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4444 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1142,Z5603,Z1142,Z1142⟩,⟨Z2241,(R Z6949 u88 88),Z2241,Z2241⟩,⟨Z3219,(R (R Z7749 u40 40) u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u90 Z502 90),Z4765,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1356,Z6102,Z1356,Z1356⟩,⟨(R u49 Z2524 49),Z7136,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3464⟩,⟨⟨(R u15 Z728 15),(R Z4989 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6510,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2781,Z7285,Z2781,Z2781⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4114 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,(R Z5251 u106 106),Z986,Z986⟩,⟨(R Z2024 u104 104),Z6837,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3085,Z7584,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z331 79),(R Z4526 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1187,Z5661,Z1187,Z1187⟩,⟨(R u48 (R u36 Z2260 36) 48),(R (R Z6985 u40 40) u104 104),(R u48 (R u36 Z2260 36) 48),(R u48 (R u36 Z2260 36) 48)⟩,⟨(R u127 Z3251 127),(R (R Z7778 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z585,Z4812,Z585,Z585⟩,⟨Z1404,Z6198,Z1404,Z1404⟩,⟨(R u113 Z2540 113),(R Z7185 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3538⟩,⟨⟨(R u79 Z754 79),(R Z5034 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1656 u88 88),(R (R (R Z6642 u40 40) u104 104) u116 116),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z2840 127),(R (R Z7381 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4180,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1064,Z5431,Z1064,Z1064⟩,⟨(R Z2133 u106 106),Z6876,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3127 63),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4640,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1256 u26 26),Z5744,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2326,(R (R Z7017 u40 40) u104 104),Z2326,Z2326⟩,⟨(R u63 Z3269 63),Z7836,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4888 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1478,Z6326,Z1478,Z1478⟩,⟨(R u113 Z2577 113),(R Z7209 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3594⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5070,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u36 Z1770 36),Z6714,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z7434,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4320,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u22 Z1086 22),Z5463,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2152,Z6917,Z2152,Z2152⟩,⟨Z3188,Z7701,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z446 65),Z4724,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1323 90),Z6022,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u102 Z2382 102),(R Z7089 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3392⟩,⟨⟨Z708,(R (R Z4930 u76 76) u106 106),Z708,Z708⟩,⟨(R u22 Z1514 22),(R Z6394 u88 88),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u36 Z2667 36),Z7248,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3661⟩,⟨⟨Z935,Z5130,Z935,Z935⟩,⟨(R u36 Z1834 36),(R Z6750 u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2961,(R (R (R Z7471 u40 40) u104 104) u116 116),Z2961,Z2961⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4052 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z974,Z5210,Z974,Z974⟩,⟨(R u102 Z1969 102),(R Z6801 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z3037 63),(R (R (R Z7532 u40 40) u88 88) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u22 Z261 22),Z4470,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1167,(R Z5635 u106 106),Z1167,Z1167⟩,⟨Z2246,(R Z6957 u88 88),Z2246,Z2246⟩,⟨Z3224,(R (R Z7753 u40 40) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z519 15),Z4771,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1382,(R Z6122 u92 92),Z1382,Z1382⟩,⟨(R u113 Z2528 113),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3489⟩,⟨⟨(R u15 Z738 15),(R Z4999 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6530,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u102 Z2791 102),Z7296,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4124,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z990,Z5263,Z990,Z990⟩,⟨Z2029,Z6843,Z2029,Z2029⟩,⟨Z3094,(R (R (R Z7636 u40 40) u92 92) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z341 79),Z4536,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1192,(R Z5725 u106 106),Z1192,Z1192⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z6994 u40 40) u104 104),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3255 127),Z7787,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z591,Z4836,Z591,Z591⟩,⟨Z1414,Z6214,Z1414,Z1414⟩,⟨(R u49 Z2545 49),Z7191,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3553⟩,⟨⟨(R u15 Z760 15),(R (R Z5041 u76 76) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6658,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2849 127),(R Z7401 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4194,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1072 u86 86),Z5441,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2139,Z6896,Z2139,Z2139⟩,⟨(R u63 Z3140 63),(R Z7683 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4652 u106 106),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1264 90),Z5752,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2345,(R (R Z7021 u40 40) u104 104),Z2345,Z2345⟩,⟨(R u63 Z3273 63),(R Z7846 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z671,Z4903,Z671,Z671⟩,⟨Z1494,Z6342,Z1494,Z1494⟩,⟨(R u49 Z2607 49),(R Z7214 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5095 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1813 u100 100),Z6721,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2912,(R Z7441 u116 116),Z2912,Z2912⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4344 u106 106),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1090 22),(R Z5493 u106 106),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2156,Z6933,Z2156,Z2156⟩,⟨Z3197,(R (R (R Z7715 u40 40) u104 104) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z452 65),(R Z4736 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1333 90),Z6050,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7108 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3412⟩,⟨⟨Z714,(R Z4953 u76 76),Z714,Z714⟩,⟨(R u90 Z1527 90),Z6430,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2727 113),Z7255,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3684⟩,⟨⟨Z941,Z5137,Z941,Z941⟩,⟨(R Z1894 u38 38),(R (R Z6757 u40 40) u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2987 u26 26),(R Z7487 u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4078 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z978,Z5219,Z978,Z978⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6826 u92 92) u116 116),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z3051 127),(R (R (R (R Z7549 u40 40) u88 88) u104 104) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4488 u106 106),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1177 u88 88),Z5646,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2252,(R Z6973 u92 92),Z2252,Z2252⟩,⟨(R u63 Z3232 63),Z7758,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4782,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1390 u92 92),Z6150,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2532 113),Z7162,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3498⟩,⟨⟨(R u79 Z744 79),(R (R Z5005 u76 76) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1606,Z6562,Z1606,Z1606⟩,⟨Z2806,(R (R (R Z7336 u40 40) u92 92) u104 104),Z2806,Z2806⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4142,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5293 u106 106),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2107,Z6851,Z2107,Z2107⟩,⟨(R Z3118 u116 116),(R (R (R Z7645 u40 40) u92 92) u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z365,Z4548,Z365,Z365⟩,⟨(R u22 Z1196 22),(R Z5732 u106 106),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2295,(R Z6998 u116 116),Z2295,Z2295⟩,⟨(R u127 Z3260 127),(R (R Z7799 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4846,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1420 u26 26),Z6230,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2549 49),Z7197,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3561⟩,⟨⟨(R u15 Z764 15),(R Z5050 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6678 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2859,Z7412,Z2859,Z2859⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4212,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1078 22),Z5451,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2143,Z6906,Z2143,Z2143⟩,⟨(R u127 Z3154 127),Z7688,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4672 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1271 90),(R Z5852 u106 106),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u48 Z2351 48),Z7030,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3294 127)⟩,⟨⟨Z693,(R (R Z4914 u76 76) u106 106),Z693,Z693⟩,⟨Z1499,(R Z6362 u88 88),Z1499,Z1499⟩,⟨(R u113 Z2635 113),(R (R (R Z7231 u40 40) u92 92) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5115,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1820 36),Z6729,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2930 49),(R Z7450 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4360,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1094 22),Z5508,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2217,Z6937,Z2217,Z2217⟩,⟨Z3203,Z7726,Z3203,Z3203⟩⟩,⟨⟨Z463,(R (R Z4744 u76 76) u106 106),Z463,Z463⟩,⟨(R (R u90 Z1337 90) u92 92),Z6066,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),(R Z7117 u92 92),(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,Z3432⟩,⟨⟨Z718,(R Z4963 u76 76),Z718,Z718⟩,⟨(R u90 Z1533 90),(R Z6454 u92 92),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2738 113),Z7263,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3701⟩,⟨⟨Z951,Z5145,Z951,Z951⟩,⟨(R u102 Z1901 102),(R Z6767 u92 92),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2991 u26 26),(R (R Z7503 u88 88) u92 92),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4032,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z966,(R Z5177 u106 106),Z966,Z966⟩,⟨(R u102 Z1956 102),Z6783,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u90 Z3004 90),(R Z7517 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z226 65),Z4428,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,Z5596,Z1129,Z1129⟩,⟨Z2236,Z6945,Z2236,Z2236⟩,⟨Z3214,Z7737,Z3214,Z3214⟩⟩,⟨⟨(R Z484 u26 26),Z4753,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1343,(R Z6090 u116 116),Z1343,Z1343⟩,⟨(R u49 Z2511 49),Z7132,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3458⟩,⟨⟨Z723,(R (R Z4984 u76 76) u106 106),Z723,Z723⟩,⟨(R u90 Z1545 90),(R Z6478 u92 92),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2753,(R (R Z7276 u40 40) u104 104),Z2753,Z2753⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4100 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z983,Z5245,Z983,Z983⟩,⟨Z1990,Z6834,Z1990,Z1990⟩,⟨(R u127 Z3063 127),(R Z7559 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4510,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u22 Z1184 22),(R Z5656 u106 106),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u36 Z2257 36),(R Z6980 u92 92),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u127 Z3248 127),(R Z7766 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z579,(R Z4806 u106 106),Z579,Z579⟩,⟨Z1401,(R Z6186 u92 92),Z1401,Z1401⟩,⟨(R u113 Z2537 113),(R Z7170 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3517⟩,⟨⟨(R u79 Z749 79),(R Z5011 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1631,Z6610,Z1631,Z1631⟩,⟨(R u63 Z2826 63),Z7351,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4164 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1037,Z5304,Z1037,Z1037⟩,⟨Z2128,(R (R Z6867 u40 40) u104 104),Z2128,Z2128⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R (R Z7653 u40 40) u92 92) u104 104),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R Z379 u40 40),Z4630,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1202,Z5740,Z1202,Z1202⟩,⟨(R Z2316 u47 47),Z7007,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3266 63),(R (R (R Z7830 u40 40) u104 104) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4858,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1465,Z6306,Z1465,Z1465⟩,⟨(R u113 Z2574 113),(R Z7204 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3585⟩,⟨⟨(R u79 Z786 79),Z5062,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1757 102),Z6698,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2884 u40 40),(R Z7429 u92 92),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3861⟩⟩,⟨⟨⟨Z158,Z4242,Z158,Z158⟩,⟨(R u22 Z1083 22),Z5459,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2149,(R Z6914 u116 116),Z2149,Z2149⟩,⟨(R u127 Z3166 127),Z7695,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4698,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1320 90),Z5990,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u48 Z2360 48),(R Z7084 u88 88),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3317⟩,⟨⟨Z702,(R Z4922 u76 76),Z702,Z702⟩,⟨(R u22 Z1508 22),(R Z6382 u88 88),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u36 Z2664 36),Z7244,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3639⟩,⟨⟨(R u90 Z910 90),Z5125,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u36 Z1828 36),Z6747,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2952 113),Z7459,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4046,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,Z5191,Z971,Z971⟩,⟨(R u102 Z1960 102),Z6791,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3018,(R Z7525 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z239 65),Z4458,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1151,Z5605,Z1151,Z1151⟩,⟨Z2242,(R (R (R Z6952 u40 40) u88 88) u104 104),Z2242,Z2242⟩,⟨Z3221,(R (R Z7750 u40 40) u104 104),Z3221,Z3221⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4766,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1364,Z6110,Z1364,Z1364⟩,⟨(R u113 Z2525 113),Z7141,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3465⟩,⟨⟨(R u15 Z731 15),(R Z4991 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6514,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u102 Z2782 102),(R Z7290 u116 116),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4116 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z987,Z5255,Z987,Z987⟩,⟨(R Z2025 u104 104),Z6839,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3086,(R (R Z7613 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z334 79),(R Z4528 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1188,Z5662,Z1188,Z1188⟩,⟨(R u48 Z2261 48),(R Z6989 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3252 127),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z587,Z4826,Z587,Z587⟩,⟨Z1411,Z6202,Z1411,Z1411⟩,⟨Z2541,Z7186,Z2541,Z2541⟩,Z3540⟩,⟨⟨(R u79 Z757 79),(R (R Z5037 u76 76) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R (R Z6644 u40 40) u104 104) u116 116),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u127 Z2841 127),(R Z7395 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4184,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1069,Z5432,Z1069,Z1069⟩,⟨(R Z2134 u106 106),(R Z6881 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3128 63),(R Z7677 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4644,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1259 u26 26),Z5745,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2342,(R (R Z7018 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7838,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4892,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1481,Z6330,Z1481,Z1481⟩,⟨(R Z2593 u116 116),(R Z7210 u88 88),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5072,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1783,Z6716,Z1783,Z1783⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7437 u40 40) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3868⟩⟩,⟨⟨⟨Z173,Z4326,Z173,Z173⟩,⟨(R u22 Z1087 22),(R Z5489 u106 106),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2153,(R Z6918 u88 88),Z2153,Z2153⟩,⟨Z3194,(R Z7702 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z447 65),Z4730,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1324 90),Z6030,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u102 Z2383 102),(R Z7090 u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3395⟩,⟨⟨Z710,(R Z4934 u76 76),Z710,Z710⟩,⟨(R u22 Z1515 22),(R Z6398 u88 88),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2669,(R (R Z7250 u40 40) u104 104),Z2669,Z2669⟩,Z3665⟩,⟨⟨Z937,(R Z5131 u106 106),Z937,Z937⟩,⟨(R u36 Z1838 36),(R Z6752 u92 92),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2965,(R (R Z7472 u40 40) u104 104),Z2965,Z2965⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4054 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z975,Z5211,Z975,Z975⟩,⟨(R u102 Z1970 102),(R (R Z6803 u88 88) u116 116),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z3045 127),(R (R (R Z7546 u40 40) u88 88) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z275,Z4472,Z275,Z275⟩,⟨Z1168,(R Z5636 u106 106),Z1168,Z1168⟩,⟨(R u48 (R u36 Z2247 36) 48),Z6961,(R u48 (R u36 Z2247 36) 48),(R u48 (R u36 Z2247 36) 48)⟩,⟨Z3225,Z7754,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z531 15),Z4772,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1387,Z6126,Z1387,Z1387⟩,⟨(R u113 Z2529 113),(R (R Z7156 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3493⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5000 u76 76),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6534,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u102 Z2793 102),(R (R Z7308 u88 88) u92 92),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4130,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,Z5265,Z999,Z999⟩,⟨Z2083,Z6846,Z2083,Z2083⟩,⟨Z3096,(R Z7638 u92 92),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z343 79),Z4542,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u22 Z1193 22),Z5729,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z6995,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3256 127),(R Z7788 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z618,Z4837,Z618,Z618⟩,⟨(R Z1415 u26 26),Z6218,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2546 49),Z7192,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3555⟩,⟨⟨(R u15 Z761 15),(R Z5044 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6662 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2850 127),(R (R (R Z7404 u40 40) u88 88) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4202,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1074 u86 86),Z5442,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2140,Z6902,Z2140,Z2140⟩,⟨(R u127 Z3151 127),(R Z7684 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4656 u106 106),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1265 90),Z5835,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2347,Z7027,Z2347,Z2347⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7848,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z688,(R Z4906 u76 76),Z688,Z688⟩,⟨Z1495,Z6346,Z1495,Z1495⟩,⟨(R u113 Z2632 113),Z7217,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5099,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1814 u100 100),Z6722,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2914 49),Z7442,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3878⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4348,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u22 Z1091 22),Z5500,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2189,(R Z6934 u92 92),Z2189,Z2189⟩,⟨Z3198,(R (R Z7716 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z455,(R Z4738 u76 76),Z455,Z455⟩,⟨(R u90 Z1334 90),(R Z6054 u92 92),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7112 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3417⟩,⟨⟨Z715,(R Z4954 u76 76),Z715,Z715⟩,⟨Z1529,Z6434,Z1529,Z1529⟩,⟨(R u113 Z2731 113),(R (R Z7258 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3686⟩,⟨⟨Z948,Z5140,Z948,Z948⟩,⟨(R Z1896 u38 38),(R Z6761 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2988 u26 26),(R Z7491 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4080 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,Z5220,Z979,Z979⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6827 u92 92),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z3056 127),(R (R (R Z7550 u40 40) u88 88) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4492,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1179 u88 88),Z5650,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u48 (R u36 Z2253 36) 48),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u48 (R u36 Z2253 36) 48),(R u48 (R u36 Z2253 36) 48)⟩,⟨(R u63 Z3234 63),Z7759,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4783,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1392 u92 92),(R Z6158 u116 116),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2533 113),Z7165,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3500⟩,⟨⟨(R u79 Z745 79),(R Z5006 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1617,Z6566,Z1617,Z1617⟩,⟨(R u63 Z2808 63),(R Z7338 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4146,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),(R Z5295 u106 106),(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z2108,Z6854,Z2108,Z2108⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7646 u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z374,Z4550,Z374,Z374⟩,⟨(R u22 Z1197 22),(R Z5733 u106 106),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2300,Z6999,Z2300,Z2300⟩,⟨(R u127 Z3261 127),(R (R Z7819 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4847,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1447,(R (R Z6266 u40 40) u104 104),Z1447,Z1447⟩,⟨(R u49 Z2550 49),(R Z7199 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3572⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5054 u76 76),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6682,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2872,(R Z7423 u92 92),Z2872,Z2872⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4224,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1079 22),Z5452,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2144,Z6907,Z2144,Z2144⟩,⟨(R u127 Z3162 127),(R (R Z7690 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4676,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1273,Z5860,Z1273,Z1273⟩,⟨(R u48 Z2352 48),(R Z7034 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u127 Z3295 127)⟩,⟨⟨Z694,(R Z4916 u76 76),Z694,Z694⟩,⟨Z1500,(R Z6366 u88 88),Z1500,Z1500⟩,⟨(R u113 Z2636 113),(R (R Z7235 u92 92) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3619⟩,⟨⟨Z864,Z5116,Z864,Z864⟩,⟨(R u36 Z1821 36),(R Z6734 u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2932 49),Z7451,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4362,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1095 22),Z5587,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2218,(R (R Z6939 u40 40) u104 104),Z2218,Z2218⟩,⟨Z3208,(R Z7730 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z472,(R Z4748 u76 76),Z472,Z472⟩,⟨(R (R u90 Z1338 90) u92 92),Z6070,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z7118,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3434⟩,⟨⟨Z719,(R Z4964 u76 76),Z719,Z719⟩,⟨Z1536,(R (R (R Z6466 u40 40) u92 92) u104 104),Z1536,Z1536⟩,⟨(R u113 Z2739 113),(R (R Z7272 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3704⟩,⟨⟨Z952,Z5146,Z952,Z952⟩,⟨(R u102 Z1905 102),(R Z6776 u116 116),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2992,(R (R (R (R Z7505 u40 40) u88 88) u92 92) u104 104),Z2992,Z2992⟩,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4038,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z967,Z5184,Z967,Z967⟩,⟨(R u102 Z1957 102),Z6784,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u90 Z3006 90),(R Z7518 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z227 65),Z4438,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1130,Z5597,Z1130,Z1130⟩,⟨Z2238,(R (R Z6947 u88 88) u92 92),Z2238,Z2238⟩,⟨Z3217,Z7739,Z3217,Z3217⟩⟩,⟨⟨(R Z485 u26 26),Z4755,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1350,Z6094,Z1350,Z1350⟩,⟨(R u49 Z2515 49),Z7133,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3460⟩,⟨⟨(R u15 Z726 15),(R Z4986 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1550 u86 86),(R Z6486 u92 92),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2755,(R (R Z7277 u40 40) u104 104),Z2755,Z2755⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4110 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z984,Z5246,Z984,Z984⟩,⟨(R (R Z2001 u40 40) u47 47),Z6835,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z3068,(R Z7563 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z320 15),Z4522,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u22 Z1185 22),Z5657,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2258,(R Z6981 u92 92),Z2258,Z2258⟩,⟨(R u127 Z3249 127),(R (R Z7776 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z580,Z4810,Z580,Z580⟩,⟨Z1402,Z6190,Z1402,Z1402⟩,⟨(R u113 Z2538 113),Z7177,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3528⟩,⟨⟨(R u79 Z751 79),(R (R Z5029 u76 76) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z6630 u40 40) u104 104),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u127 Z2834 127),(R (R Z7378 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4170,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1049,Z5310,Z1049,Z1049⟩,⟨(R Z2130 u106 106),Z6873,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3124,(R (R (R Z7668 u40 40) u92 92) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z380,Z4632,Z380,Z380⟩,⟨Z1207,Z5741,Z1207,Z1207⟩,⟨(R Z2318 u47 47),Z7008,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R (R Z7831 u40 40) u104 104) u116 116),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4881,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1470,Z6310,Z1470,Z1470⟩,⟨(R u113 Z2575 113),(R Z7205 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3589⟩,⟨⟨(R u79 Z787 79),(R Z5066 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6702 u116 116),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2885 u40 40),(R (R Z7431 u92 92) u116 116),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3862⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4244,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u22 Z1084 22),Z5461,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2150,Z6915,Z2150,Z2150⟩,⟨Z3177,Z7696,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z440 65),Z4708,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1321 90),(R (R Z6002 u40 40) u104 104),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u48 Z2361 48),(R Z7085 u88 88),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3320⟩,⟨⟨Z704,(R Z4924 u76 76),Z704,Z704⟩,⟨(R u22 Z1509 22),(R Z6386 u88 88),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2665,Z7246,Z2665,Z2665⟩,Z3641⟩,⟨⟨(R Z913 u86 86),Z5126,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u36 Z1832 36),Z6748,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2955 113),Z7460,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4048,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z972,Z5192,Z972,Z972⟩,⟨(R u102 Z1967 102),(R (R Z6794 u88 88) u92 92),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z3024 63),(R Z7527 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z244,Z4460,Z244,Z244⟩,⟨Z1153,Z5606,Z1153,Z1153⟩,⟨(R u48 Z2243 48),(R Z6954 u88 88),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3222,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3222,Z3222⟩⟩,⟨⟨Z512,Z4767,Z512,Z512⟩,⟨Z1366,(R Z6114 u88 88),Z1366,Z1366⟩,⟨(R u113 Z2526 113),(R (R Z7153 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3467⟩,⟨⟨(R u15 Z732 15),(R (R Z4995 u76 76) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6522 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u102 Z2787 102),Z7292,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4118 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z988,(R Z5261 u106 106),Z988,Z988⟩,⟨(R Z2027 u104 104),(R (R Z6841 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3087,(R (R Z7616 u40 40) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z335 79),Z4532,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1190,Z5705,Z1190,Z1190⟩,⟨(R u36 Z2262 36),Z6990,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u127 Z3253 127),(R (R Z7780 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z588,Z4827,Z588,Z588⟩,⟨Z1412,(R (R Z6206 u40 40) u104 104),Z1412,Z1412⟩,⟨(R u49 Z2543 49),(R Z7188 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3542⟩,⟨⟨Z758,(R (R Z5039 u76 76) u106 106),Z758,Z758⟩,⟨Z1659,(R (R Z6646 u40 40) u104 104),Z1659,Z1659⟩,⟨(R u127 Z2846 127),(R (R Z7399 u88 88) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4186,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1070 u86 86),(R Z5436 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2135,Z6886,Z2135,Z2135⟩,⟨(R u63 Z3136 63),(R (R Z7679 u92 92) u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4646,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1260 u26 26),Z5750,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2343,(R (R (R Z7019 u40 40) u104 104) u116 116),Z2343,Z2343⟩,⟨(R u63 Z3271 63),(R Z7843 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4901,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1482,Z6334,Z1482,Z1482⟩,⟨Z2594,(R (R Z7212 u88 88) u116 116),Z2594,Z2594⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5089,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,(R Z6719 u92 92),Z1808,Z1808⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z7439,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z3873⟩⟩,⟨⟨⟨Z179,Z4328,Z179,Z179⟩,⟨(R u22 Z1088 22),(R Z5491 u106 106),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2154,Z6930,Z2154,Z2154⟩,⟨Z3195,(R (R Z7712 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z449 65),(R Z4733 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1331 90),Z6034,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u102 Z2394 102),(R Z7094 u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3397⟩,⟨⟨Z711,(R Z4935 u76 76),Z711,Z711⟩,⟨Z1516,(R Z6402 u92 92),Z1516,Z1516⟩,⟨(R u49 Z2706 49),Z7252,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3680⟩,⟨⟨Z939,Z5135,Z939,Z939⟩,⟨(R (R u36 Z1843 36) u40 40),Z6754,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨Z2976,Z7481,Z2976,Z2976⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4064 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,Z5214,Z976,Z976⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6818 u92 92),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z3049 127),(R (R (R Z7547 u40 40) u88 88) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u102 Z277 102),Z4482,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1171,(R Z5637 u106 106),Z1171,Z1171⟩,⟨(R u48 Z2249 48),(R Z6971 u92 92),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3226,Z7755,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z550 79),Z4773,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1388 u92 92),Z6130,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2530 113),Z7158,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3495⟩,⟨⟨(R u79 Z742 79),(R Z5001 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6553,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u102 Z2796 102),(R (R (R Z7313 u40 40) u88 88) u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4132,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5266,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2084,Z6847,Z2084,Z2084⟩,⟨Z3100,(R (R Z7640 u92 92) u116 116),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z346 79),Z4544,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u22 Z1194 22),Z5730,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6996,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3257 127),Z7792,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4838,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1416 u26 26),(R Z6222 u116 116),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u49 Z2547 49),Z7193,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3559⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5045 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6670,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2852 127),(R Z7406 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4206,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1075,Z5443,Z1075,Z1075⟩,⟨Z2141,(R Z6903 u88 88),Z2141,Z2141⟩,⟨(R u127 Z3152 127),(R (R Z7685 u92 92) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z406,(R Z4664 u106 106),Z406,Z406⟩,⟨(R u90 Z1267 90),(R Z5844 u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2348,(R Z7028 u116 116),Z2348,Z2348⟩,⟨(R u127 Z3291 127),(R Z7852 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z689,(R Z4908 u76 76),Z689,Z689⟩,⟨Z1496,(R (R Z6354 u88 88) u92 92),Z1496,Z1496⟩,⟨(R u113 Z2633 113),(R (R Z7220 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5100,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1815 u100 100),(R (R Z6724 u40 40) u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2920 49),Z7444,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4352,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1092 22),Z5506,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R Z2212 u47 47),Z6935,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3200,(R (R Z7717 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨Z459,(R Z4739 u76 76),Z459,Z459⟩,⟨(R (R u90 Z1335 90) u92 92),Z6058,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7114 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3418⟩,⟨⟨Z716,(R Z4955 u76 76),Z716,Z716⟩,⟨Z1530,Z6446,Z1530,Z1530⟩,⟨(R u113 Z2732 113),Z7260,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3688⟩,⟨⟨Z949,(R Z5141 u106 106),Z949,Z949⟩,⟨Z1897,Z6762,Z1897,Z1897⟩,⟨(R Z2989 u26 26),(R (R (R Z7494 u40 40) u88 88) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4094 u76 76) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,Z5221,Z980,Z980⟩,⟨(R u102 Z1975 102),Z6829,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z3057 127),(R (R (R Z7551 u40 40) u88 88) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4494,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1180 u88 88),Z5651,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u48 Z2254 48),(R Z6977 u92 92),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3237 63),(R Z7760 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4800,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1393,Z6174,Z1393,Z1393⟩,⟨(R u113 Z2534 113),Z7166,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3501⟩,⟨⟨(R u79 Z746 79),(R Z5007 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1627,(R (R Z6574 u40 40) u104 104),Z1627,Z1627⟩,⟨(R u63 Z2811 63),(R (R Z7340 u92 92) u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4148,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),(R Z5296 u106 106),(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨Z2121,(R (R Z6864 u40 40) u104 104),Z2121,Z2121⟩,⟨(R Z3120 u92 92),(R Z7648 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z375 u40 40),Z4552,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u22 Z1198 22),(R Z5735 u106 106),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2303,Z7000,Z2303,Z2303⟩,⟨(R u127 Z3263 127),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4852 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1452,(R Z6294 u88 88),Z1452,Z1452⟩,⟨(R u49 Z2551 49),Z7200,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3575⟩,⟨⟨(R u15 Z766 15),(R Z5055 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6686,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2880 u40 40),(R Z7424 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4228 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1080 22),Z5456,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2145,Z6908,Z2145,Z2145⟩,⟨(R u127 Z3163 127),Z7692,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4682,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1280,Z5872,Z1280,Z1280⟩,⟨Z2354,(R Z7035 u116 116),Z2354,Z2354⟩,(R u127 Z3297 127)⟩,⟨⟨Z695,(R Z4918 u76 76),Z695,Z695⟩,⟨(R u22 Z1502 22),(R (R (R Z6373 u40 40) u88 88) u104 104),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2645 u116 116),(R Z7236 u92 92),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3620⟩,⟨⟨(R Z888 u26 26),(R Z5120 u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z1822 36),Z6738,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2940 113),Z7452,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4364,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1096 22),(R Z5591 u106 106),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2223,Z6941,Z2223,Z2223⟩,⟨Z3211,Z7732,Z3211,Z3211⟩⟩,⟨⟨(R Z480 u26 26),(R Z4749 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1339 90),Z6078,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z7123,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,Z3437⟩,⟨⟨Z720,(R Z4965 u76 76),Z720,Z720⟩,⟨(R u90 Z1538 90),(R Z6470 u92 92),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2744 113),(R (R Z7273 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3716⟩,⟨⟨Z960,Z5147,Z960,Z960⟩,⟨(R u102 Z1906 102),Z6777,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u90 Z2995 90),(R (R Z7507 u88 88) u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4020⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25203 ok25203)
