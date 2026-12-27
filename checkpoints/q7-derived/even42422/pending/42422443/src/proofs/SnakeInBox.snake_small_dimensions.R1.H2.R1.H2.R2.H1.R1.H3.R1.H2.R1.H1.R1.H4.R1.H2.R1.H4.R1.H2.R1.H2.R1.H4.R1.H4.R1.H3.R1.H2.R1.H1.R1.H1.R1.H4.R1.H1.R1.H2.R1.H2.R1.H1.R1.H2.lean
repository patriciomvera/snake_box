import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s26564 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10939727888) (lf 90117) (lf 90117)) (node (lf 12550758539) (lf 900812292504485928) (lf 12550758539) (lf 12550758539)) (node (lf 121510330671253) (lf 15839256684) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528305946681) (lf 1098989367538040868) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13624369291) (lf 107214866579514) (lf 13624369291) (lf 13624369291)) (node (lf 66524279136297) (lf 927851479636181044) (lf 66524279136297) (lf 66524279136297)) (node (lf 193522637144096) (lf 1099000918718709842) (lf 193522637144096) (lf 193522637144096)) (node (lf 9445859000902036996286) (lf 129754318340146) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1499287) (lf 963862685005709328) (lf 1499287) (lf 1499287)) (node (lf 97926681115943860034904130) (lf 9298239982621621616704) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 108807751456828358694338600) (lf 1062963870664851468) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309875) (lf 936859785113452594) (lf 3309875) (lf 3309875))) (node (node (lf 1826967) (lf 85769960456220) (lf 1826967) (lf 1826967)) (node (lf 1495254455082844172) (lf 1004418175557320724) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1657395039200723052) (lf 120960238911508) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3539297) (lf 945863679793578052) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335435) (lf 1080971123422527516) (lf 1335435) (lf 1335435)) (node (lf 1071961176664227982) (lf 1080956277599633448) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951430) (lf 122607492595762) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315739) (lf 107763280150566) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301723147) (lf 107215269232704) (lf 5301723147) (lf 5301723147)) (node (lf 12550824107) (lf 1135039055815114804) (lf 12550824107) (lf 12550824107)) (node (lf 1925315) (lf 801717702841630732) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 14765555780) (lf 3162371) (lf 3162371))) (node (node (lf 3959660571) (lf 117653515960336) (lf 3959660571) (lf 3959660571)) (node (lf 98531217785703672605851654) (lf 116556286296140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181262891) (lf 114359141695508) (lf 7181262891) (lf 7181262891)) (node (lf 3473729) (lf 1098976173398622258) (lf 3473729) (lf 3473729))) (node (node (lf 352291) (lf 954848888547278876) (lf 352291) (lf 352291)) (node (lf 8781650092566125265038) (lf 107764957872164) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986913395) (lf 120957419438116) (lf 7986913395) (lf 7986913395)) (node (lf 3482023) (lf 1044943972181147718) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 837765199141748782) (lf 13221601413) (lf 13221601413)) (node (lf 8929061901273685835922) (lf 864786794020339758) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1558295504352788506) (lf 1062972119954849848) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 16980599005) (lf 8560172046994641551398) (lf 16980599005) (lf 16980599005))) (node (node (lf 5570207763) (lf 109964249989192) (lf 5570207763) (lf 5570207763)) (node (lf 2072769) (lf 8043645209526441345082) (lf 2072769) (lf 2072769)) (node (lf 15906709733) (lf 14765096972) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 15570960488) (lf 3457297) (lf 3457297))) (node (node (lf 1279039888305635348) (lf 116553870311440) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 57730333745221) (lf 1004393985764278284) (lf 57730333745221) (lf 57730333745221)) (node (lf 13429788193594314408012) (lf 14765162516) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3162443) (lf 990902981044551736) (lf 3162443) (lf 3162443))) (node (node (lf 88859811120685952352403462) (lf 900812289283096616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118211795902611) (lf 1004400584578973734) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727329415253) (lf 15838576676) (lf 68727329415253) (lf 68727329415253)) (node (lf 3391869) (lf 14765654104) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1646727) (lf 117660831105076) (lf 1646727) (lf 1646727)) (node (lf 101717107957911) (lf 900822184887795764) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733455517) (lf 120959568175174) (lf 121510733455517) (lf 121510733455517)) (node (lf 974959) (lf 8707691958588081111082) (lf 974959) (lf 974959))) (node (node (lf 10182981046450943836164) (lf 119859854639194) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11806492703664705568800) (lf 981890277923455040) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257831) (lf 990899679556829196) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 134155988795496) (lf 3178789) (lf 3178789))) (node (node (lf 270351) (lf 756690507358601244) (lf 270351) (lf 270351)) (node (lf 99740291233316286277107722) (lf 122605478903828) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449927727) (lf 7748515297854340235284) (lf 7449927727) (lf 7449927727)) (node (lf 3277139) (lf 9003056044246666379320) (lf 3277139) (lf 3277139))) (node (node (lf 57728185999397) (lf 7084387486198430908456) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327135158341) (lf 13154902084) (lf 64327135158341) (lf 64327135158341)) (node (lf 134706416615636) (lf 120958627545124) (lf 134706416615636) (lf 134706416615636)) (node (lf 95668450738192) (lf 1099005860212703320) (lf 95668450738192) (lf 95668450738192))))) (node (node (node (node (lf 286739) (lf 878294296783290396) (lf 286739) (lf 286739)) (node (lf 1941675) (lf 981877083783921704) (lf 1941675) (lf 1941675)) (node (lf 990909030104334484) (lf 860288695843356722) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113643749955258445950943288) (lf 127550328864804) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 42333143932939) (lf 963877535123947578) (lf 42333143932939) (lf 42333143932939)) (node (lf 66524816023593) (lf 1135017065582231604) (lf 66524816023593) (lf 66524816023593)) (node (lf 942187) (lf 134153237332056) (lf 942187) (lf 942187)) (node (lf 1056893) (lf 111063023042616) (lf 1056893) (lf 1056893))) (node (node (lf 12282159239) (lf 95661001654288) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115943859833552900) (lf 1080973869248512072) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132506789388457) (lf 1044912086343942156) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211577) (lf 8560199075189475590194) (lf 3211577) (lf 3211577))) (node (node (lf 1318945) (lf 7379535384781250838556) (lf 1318945) (lf 1318945)) (node (lf 1504262753983479822) (lf 1044940126843371540) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 132507192107217) (lf 8560235087493820203028) (lf 132507192107217) (lf 132507192107217)) (node (lf 3260771) (lf 1062957271447437380) (lf 3260771) (lf 3260771)))) (node (node (node (lf 7158066364012550996100) (lf 92362466721827) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 63225610018867) (lf 864786790262145070) (lf 63225610018867) (lf 63225610018867)) (node (lf 9076798001593970114710) (lf 1098983324385181746) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 11140792358) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892706443) (lf 963877535526600768) (lf 13892706443) (lf 13892706443)) (node (lf 16845856939) (lf 864791189114060854) (lf 16845856939) (lf 16845856939)) (node (lf 8929278100447367282850) (lf 76971719819276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 13960265798) (lf 3285391) (lf 3285391))) (node (node (lf 10537361547) (lf 864791188308672528) (lf 10537361547) (lf 10537361547)) (node (lf 127008023060679) (lf 138546787582028) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726059) (lf 91269397528596) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 7453367412465659838520) (lf 3178821) (lf 3178821))) (node (node (lf 1466531) (lf 7822347314543632957468) (lf 1466531) (lf 1466531)) (node (lf 14027440328) (lf 14966980644) (lf 14027440328) (lf 14027440328)) (node (lf 7718199347) (lf 801734195516096548) (lf 7718199347) (lf 7718199347)) (node (lf 3195253) (lf 120960239353930) (lf 3195253) (lf 3195253)))) (node (node (node (lf 4764917767) (lf 107214061633582) (lf 4764917767) (lf 4764917767)) (node (lf 29140480991253) (lf 963865983540887598) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003542139091) (lf 909834889686761540) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224653533) (lf 1044956070969933862) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12013707411) (lf 138549404860492) (lf 12013707411) (lf 12013707411)) (node (lf 532543) (lf 8855392020763685584954) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 6789203536828359393292) (lf 15906676933) (lf 15906676933)) (node (lf 3277077) (lf 14765670482) (lf 3277077) (lf 3277077))) (node (node (lf 10537361549) (lf 1080980466318344208) (lf 10537361549) (lf 10537361549)) (node (lf 13490512069) (lf 1004400582834143244) (lf 13490512069) (lf 13490512069)) (node (lf 16175177963) (lf 7231925398996240449556) (lf 16175177963) (lf 16175177963)) (node (lf 3375437) (lf 1044949475108126776) (lf 3375437) (lf 3375437))) (node (node (lf 127005875314855) (lf 963862685005807656) (lf 127005875314855) (lf 127005875314855)) (node (lf 133605361377491) (lf 1004418176765280294) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305913909) (lf 909824986230177828) (lf 66528305913909) (lf 66528305913909)) (node (lf 3539325) (lf 127558114476136) (lf 3539325) (lf 3539325)))) (node (node (node (lf 109962438164612) (lf 131948912074804) (lf 109962438164612) (lf 109962438164612)) (node (lf 135801968418983) (lf 1080966172666970164) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510666338460) (lf 1099000917913403462) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105583) (lf 909820589123387434) (lf 2105583) (lf 2105583))) (node (node (lf 10182981059645553156100) (lf 783712100156669968) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1597507) (lf 8855365002464456196160) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 936857583540027404) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 828760193877082162) (lf 3309861) (lf 3309861))) (node (node (lf 10551816850932691550222) (lf 783712102170083356) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1053962173398212802) (lf 14966489108) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 8707745989688981749780) (lf 16175194319) (lf 16175194319)) (node (lf 3424599) (lf 990900782826569796) (lf 3424599) (lf 3424599))) (node (node (lf 15637749927) (lf 8855274917277769089064) (lf 15637749927) (lf 15637749927)) (node (lf 48933972254741) (lf 13557555274) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 909834881834975268) (lf 8121147479) (lf 8121147479)) (lf 102265520603152)))) (node (node (node (node (lf 1204357) (lf 837759151358033948) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852366) (lf 7896161319033439420456) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 891817741525762098) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 134155183489060) (lf 8389615707) (lf 8389615707))) (node (node (lf 9887797112474035109892) (lf 107214866939962) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 106115288719529) (lf 8053686324) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990885) (lf 1099008064269221996) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 14765457464) (lf 8658034753) (lf 8658034753))) (node (node (lf 12416376981) (lf 95665565057040) (lf 12416376981) (lf 12416376981)) (node (lf 954873085387358340) (lf 954873080219074632) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8855486620552901755048) (lf 1062970467734618124) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391803) (lf 120960239157298) (lf 3391803) (lf 3391803))) (node (node (lf 4362346513) (lf 8855301932278463594524) (lf 4362346513) (lf 4362346513)) (node (lf 114912858300559) (lf 122606686879780) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419347153) (lf 1098959680724205588) (lf 141303419347153) (lf 141303419347153)) (node (lf 3211625) (lf 1098999268511744068) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630618117) (lf 837761900606865448) (lf 4630618117) (lf 4630618117)) (node (lf 102816619585683) (lf 1135002771930906670) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120901719) (lf 1004413779926663224) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025499227619436) (lf 134151559610406) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 927837190347636870) (lf 1080971125838446656) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 9224227823600260169882) (lf 9298023804341949300790) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 91268860657676) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 13556711498) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 105558217064464) (lf 14698111123) (lf 14698111123)) (node (lf 7896134315035445444742) (lf 1080980466855444564) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250155) (lf 97866467393556) (lf 16846250155) (lf 16846250155)) (node (lf 3293509) (lf 990899682509619256) (lf 3293509) (lf 3293509))) (node (node (lf 10773348927598900822020) (lf 783718697629237288) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16107839688) (lf 14765514788) (lf 16107839688) (lf 16107839688)) (node (lf 16443662515) (lf 13153894436) (lf 16443662515) (lf 16443662515)) (node (lf 3252619) (lf 8560235117180634153034) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1368199) (lf 107214866432052) (lf 1368199) (lf 1368199)) (node (lf 64325255864357) (lf 9298113871936450363438) (lf 64325255864357) (lf 64325255864357)) (node (lf 120410684874907) (lf 122608700555332) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980549869) (lf 107763548586026) (lf 16980549869) (lf 16980549869))) (node (node (lf 12013756563) (lf 963886874261880867) (lf 12013756563) (lf 12013756563)) (node (lf 1581247) (lf 7822320312737077985344) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 828739303156154380) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 1802328) (lf 3391773) (lf 3391773))) (node (node (lf 10805813389) (lf 6420223628153316507676) (lf 10805813389) (lf 10805813389)) (node (lf 14027399365) (lf 1004411577950584844) (lf 14027399365) (lf 14027399365)) (node (lf 16980517101) (lf 7748434233061047418900) (lf 16980517101) (lf 16980517101)) (node (lf 3359055) (lf 8707809059874974351416) (lf 3359055) (lf 3359055))) (node (node (lf 8486322024707362447522) (lf 6863008542915004121128) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8043744303020015894674) (lf 12819185706) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434528969722038816768052) (lf 120958224842788) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3539327) (lf 120960372637778) (lf 3539327) (lf 3539327)))) (node (node (node (lf 5033517067) (lf 864791194952532022) (lf 5033517067) (lf 5033517067)) (node (lf 9076653869361651826838) (lf 927847081589604404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553297895580) (lf 14966980696) (lf 138553297895580) (lf 138553297895580)) (node (lf 2056431) (lf 1044956071238369322) (lf 2056431) (lf 2056431))) (node (node (lf 10537312389) (lf 954848888546885648) (lf 10537312389) (lf 10537312389)) (node (lf 680003) (lf 954868682172563520) (lf 680003) (lf 680003)) (node (lf 62129454243881) (lf 7748542315054057996300) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309863) (lf 882803389405626418) (lf 3309863) (lf 3309863))) (node (node (lf 1564833) (lf 9297942725255005323292) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 882810540257738772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 9002902902068126203924) (lf 16040911055) (lf 16040911055)) (node (lf 3490139) (lf 7748542345840383574084) (lf 3490139) (lf 3490139))) (node (node (lf 32438747488267) (lf 7822284270745919422504) (lf 32438747488267) (lf 32438747488267)) (node (lf 12544308436063486509076) (lf 14094426194) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16577880279) (lf 1062957271447273508) (lf 16577880279) (lf 16577880279)) (lf 109962102112272)))) (node (node (node (node (lf 1204359) (lf 927848736091652124) (lf 1204359) (lf 1204359)) (node (lf 131403384971407) (lf 8855401018067335692328) (lf 131403384971407) (lf 131403384971407)) (node (lf 12618104419557713788950) (lf 122609506598962) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8255135803) (lf 93469628776486) (lf 8255135803) (lf 8255135803))) (node (node (lf 1171471) (lf 900827140743299136) (lf 1171471) (lf 1171471)) (node (lf 105565532897448) (lf 1080980466318344244) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990887) (lf 666609716570521612) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 108864805060676) (lf 17249050865) (lf 17249050865))) (node (node (lf 1515681) (lf 105557411659792) (lf 1515681) (lf 1515681)) (node (lf 1630279) (lf 1135017065582624840) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 9932406804) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 990907378688475186) (lf 3350935) (lf 3350935))) (node (node (lf 1581217) (lf 7822320292945868685340) (lf 1581217) (lf 1581217)) (node (lf 113813078204559) (lf 105015306240036) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837136) (lf 9003074038853966594068) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3309933) (lf 909835982286176326) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1155205) (lf 92369916461096) (lf 1155205) (lf 1155205)) (node (lf 837769598262853778) (lf 7379562416274619760686) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120901705) (lf 122607895248952) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245805) (lf 990893084231794726) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 149535729000462) (lf 107215269593152) (lf 149535729000462) (lf 149535729000462)) (node (lf 1532061) (lf 100063611813942) (lf 1532061) (lf 1532061)) (node (lf 7315693605) (lf 107761535320076) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 134153975529546) (lf 3293453) (lf 3293453))) (node (node (lf 8043618171440365453450) (lf 1135012667535654928) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1646665) (lf 1826879) (lf 1646665) (lf 1646665)) (node (lf 68727060930667) (lf 111060607123476) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260743) (lf 8707755016679445807160) (lf 3260743) (lf 3260743))) (node (node (lf 30239724199943) (lf 9297942731852075089960) (lf 30239724199943) (lf 30239724199943)) (node (lf 102158438002440724053245970) (lf 134153237332004) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 14093533220) (lf 16846315699) (lf 16846315699)) (node (lf 3539321) (lf 1062960569982320714) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11208417415) (lf 13086851124) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796967) (lf 900819985864507444) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 1099000917779185732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 7231952432688632627242) (lf 1056891) (lf 1056891))) (node (node (lf 1220629) (lf 116561319755860) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 9298059838636526469184) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 7305793435686459179020) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 15571058792) (lf 3522845) (lf 3522845))) (node (node (lf 121506572181645) (lf 7084306414808068325404) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663051) (lf 120959097995276) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 9002812830075578630164) (lf 7584211023) (lf 7584211023)) (node (lf 3490127) (lf 1044956072177893432) (lf 3490127) (lf 3490127))) (node (node (lf 1384489) (lf 7896026211044618059816) (lf 1384489) (lf 1384489)) (node (lf 1744981) (lf 12819251250) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 891813885987192868) (lf 139104664461525) (lf 139104664461525)) (node (lf 89620666875920) (lf 9003056058540317540434) (lf 89620666875920) (lf 89620666875920)))) (node (node (node (lf 13624254603) (lf 107214598504502) (lf 13624254603) (lf 13624254603)) (node (lf 31339772813353) (lf 1080969471201902644) (lf 31339772813353) (lf 31339772813353)) (node (lf 23623368792) (lf 122609640079442) (lf 23623368792) (lf 23623368792)) (node (lf 2023615) (lf 115460666966066) (lf 2023615) (lf 2023615))) (node (node (lf 1237015) (lf 864783491727163408) (lf 1237015) (lf 1237015)) (node (lf 1728707) (lf 9298122889031309770816) (lf 1728707) (lf 1728707)) (node (lf 62129453998121) (lf 945870280353005580) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326251) (lf 891810588660383794) (lf 3326251) (lf 3326251))) (node (node (lf 1564827) (lf 85767007666204) (lf 1564827) (lf 1564827)) (node (lf 59928551661581) (lf 909832138022010900) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 990902978628632596) (lf 1974385) (lf 1974385)) (node (lf 3440993) (lf 9002920942854914785348) (lf 3440993) (lf 3440993))) (node (node (lf 10994736881380117200906) (lf 9298023796645367906344) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134704470319301) (lf 1802431) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577650871) (lf 111056580591652) (lf 16577650871) (lf 16577650871)) (lf 119857706909712))))) (node (node (node (node (node (lf 155653) (lf 13087211536) (lf 155653) (lf 155653)) (node (lf 129205167055019) (lf 9298059825442386935848) (lf 129205167055019) (lf 129205167055019)) (node (lf 134705007206549) (lf 15839518828) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926621024345) (lf 14765654052) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 13624500363) (lf 927843788759089210) (lf 13624500363) (lf 13624500363)) (node (lf 35737953542185) (lf 954873077803057204) (lf 35737953542185) (lf 35737953542185)) (node (lf 843877) (lf 127556167467096) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 134152364916786) (lf 2105473) (lf 2105473))) (node (node (lf 1761431) (lf 1080956277062172688) (lf 1761431) (lf 1761431)) (node (lf 97926090784102505085681668) (lf 1135012667536113728) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789404873) (lf 8560235083095773691916) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359031) (lf 7748542335944778924082) (lf 3359031) (lf 3359031))) (node (node (lf 1564815) (lf 1134992876326256668) (lf 1564815) (lf 1564815)) (node (lf 1695823) (lf 105013293285396) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723048) (lf 1098992668220751892) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162467) (lf 990907379896434756) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1597579) (lf 107212853674012) (lf 1597579) (lf 1597579)) (node (lf 8781505959233624260750) (lf 9298239969427482083368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999917328870719638) (lf 120959098306610) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315707) (lf 108862791794726) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301723143) (lf 927847087293972544) (lf 5301723143) (lf 5301723143)) (node (lf 12550824091) (lf 138546787582004) (lf 12550824091) (lf 12550824091)) (node (lf 1925283) (lf 828739301008506892) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 127556503011396) (lf 3187075) (lf 3187075))) (node (node (lf 6107144219) (lf 131948911951888) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821732469624815622) (lf 1135023662652096588) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 81369766330388) (lf 16040960235) (lf 16040960235)) (node (lf 3506497) (lf 1044956071775240242) (lf 3506497) (lf 3506497))) (node (node (lf 417827) (lf 963856087936237596) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 122608700391460) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 1062940778772611108) (lf 7852679251) (lf 7852679251)) (node (lf 3506545) (lf 1098987168514900038) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13221666949) (lf 864786796906020910) (lf 13221666949) (lf 13221666949)) (node (lf 31339638579237) (lf 9298023799943902789678) (lf 31339638579237) (lf 31339638579237)) (node (lf 1558312547387064346) (lf 1098983324787834936) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 141304224719085) (lf 9002893904764476096550) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5570453523) (lf 116561319460940) (lf 5570453523) (lf 5570453523)) (node (lf 16980123805) (lf 864793391090106426) (lf 16980123805) (lf 16980123805)) (node (lf 16443580645) (lf 127552744914956) (lf 16443580645) (lf 16443580645)) (node (lf 3490065) (lf 15839395948) (lf 3490065) (lf 3490065))) (node (node (lf 1279039888305635340) (lf 117653516156944) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1477237858288345158) (lf 860280996711710732) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 13429788191944845590604) (lf 127553281785876) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3244363) (lf 8560199078488010473528) (lf 3244363) (lf 3244363))) (node (node (lf 100617059377319) (lf 92364077432872) (lf 100617059377319) (lf 100617059377319)) (node (lf 133605361361107) (lf 1004403883113906214) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727329415221) (lf 16375513124) (lf 68727329415221) (lf 68727329415221)) (node (lf 3416479) (lf 127557308317784) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384581) (lf 119857706909748) (lf 1384581) (lf 1384581)) (node (lf 135802102669491) (lf 102259682132020) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766813) (lf 122610312069190) (lf 139103053766813) (lf 139103053766813)) (node (lf 14093889000144529899582) (lf 7305793452179133595690) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10182981059645553156114) (lf 1135039058432458864) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12953526433) (lf 1080969471202000960) (lf 12953526433) (lf 12953526433)) (node (lf 16040911047) (lf 8560172032700990390284) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 134156257230956) (lf 3195173) (lf 3195173))) (node (node (lf 221207) (lf 9297915703657241051164) (lf 221207) (lf 221207)) (node (lf 129207314800843) (lf 1004393986301149204) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 882786896731209748) (lf 7449731119) (lf 7449731119)) (node (lf 3342675) (lf 9003074058645175894072) (lf 3342675) (lf 3342675))) (node (node (lf 1333122668064743462) (lf 7379535391378320605224) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 46734814781461) (lf 14966882372) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041812513980628) (lf 1044936275599491108) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 10939170832) (lf 1099008059235991640) (lf 10939170832) (lf 10939170832))))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620667072540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1941645) (lf 1080956277062467624) (lf 1941645) (lf 1941645)) (node (lf 1098999269653364884) (lf 1004403883919212594) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113643749955258445950812216) (lf 134148203937828) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15944059559941) (lf 981891933633462330) (lf 15944059559941) (lf 15944059559941)) (node (lf 11511308769138242404404) (lf 116553870311476) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 106994141370981130044981282) (lf 134155384815704) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 13960151096) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642887) (lf 864786790262095888) (lf 14429642887) (lf 14429642887)) (node (lf 125908377215173) (lf 109959216463944) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789159081) (lf 1062926485121859596) (lf 132506789159081) (lf 132506789159081)) (node (lf 3277113) (lf 9002920932959310135346) (lf 3277113) (lf 3277113))) (node (node (lf 2214830097) (lf 7379562406379015110684) (lf 2214830097) (lf 2214830097)) (node (lf 1504262753983447054) (lf 1062954525352886292) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 132507192074449) (lf 8707809040083765051412) (lf 132507192074449) (lf 132507192074449)) (node (lf 3309923) (lf 1098986069003272260) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1089541) (lf 92369915904040) (lf 1089541) (lf 1089541)) (node (lf 63225878454323) (lf 900815587817979950) (lf 63225878454323) (lf 63225878454323)) (node (lf 5973401685) (lf 1099000916571226162) (lf 5973401685) (lf 5973401685)) (node (lf 9298289549712696230074) (lf 14765309990) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745222791) (lf 981890282822516800) (lf 11745222791) (lf 11745222791)) (node (lf 102816351084699) (lf 7822284278442500816950) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 1044912086343516172) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 13288276038) (lf 3293443) (lf 3293443))) (node (node (lf 12550643867) (lf 900819985864507408) (lf 12550643867) (lf 12550643867)) (node (lf 127008023109831) (lf 954876378753957966) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 7453232284685629177876) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 936856486981173304) (lf 3195205) (lf 3195205))) (node (node (lf 10773348927599102173218) (lf 8855392004271011168284) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 131955422773448) (lf 122609640030244) (lf 131955422773448) (lf 131955422773448)) (node (lf 16577896691) (lf 93464394285092) (lf 16577896691) (lf 16577896691)) (node (lf 3277173) (lf 1044949476316086346) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4765048839) (lf 1135002774548742190) (lf 4765048839) (lf 4765048839)) (node (lf 64324987412517) (lf 1080959575597350958) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733439131) (lf 122609506746436) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050861) (lf 8707908129171172032550) (lf 17249050861) (lf 17249050861))) (node (node (lf 14161191059) (lf 138551552344140) (lf 14161191059) (lf 14161191059)) (node (lf 516155) (lf 954865383637680186) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 7231952416195958210572) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 127557442535506) (lf 3293461) (lf 3293461))) (node (node (lf 121506572230797) (lf 116556286296080) (lf 121506572230797) (lf 121506572230797)) (node (lf 14027399367) (lf 860288693293219852) (lf 14027399367) (lf 14027399367)) (node (lf 16980484331) (lf 7305712375291212873748) (lf 16980484331) (lf 16980484331)) (node (lf 3391821) (lf 1062963873617641528) (lf 3391821) (lf 3391821))) (node (node (lf 100617059360903) (lf 981877083783725096) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410953375891) (lf 122606687289382) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329300533) (lf 114361155076132) (lf 68727329300533) (lf 68727329300533)) (node (lf 3359103) (lf 129757137731692) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1138699) (lf 138549404860468) (lf 1138699) (lf 1138699)) (node (lf 7010591510958326464662) (lf 102262634922036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135028616763703452) (lf 122609103208522) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105567) (lf 8560235099588448108586) (lf 2105567) (lf 2105567))) (node (node (lf 10537312403) (lf 85765396856848) (lf 10537312403) (lf 10537312403)) (node (lf 565315) (lf 927847084408291392) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 891789697939456012) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 990893085037101106) (lf 3326245) (lf 3326245))) (node (node (lf 1319067) (lf 7822203199355556839452) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 860285395295158292) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 9002893894868871446548) (lf 16175194287) (lf 16175194287)) (node (lf 3277145) (lf 8707755023276515573828) (lf 3277145) (lf 3277145))) (node (node (lf 15637881001) (lf 837761897721184296) (lf 15637881001) (lf 15637881001)) (node (lf 64327403610133) (lf 14966931530) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147447) (lf 107758045659172) (lf 8121147447) (lf 8121147447)) (lf 107214866432016)))) (node (node (node (node (lf 1335429) (lf 864780749122306076) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594819598) (lf 8855392010868080934952) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 1004411580500721714) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 1062977062656868388) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537246859) (lf 1135009371618508858) (lf 10537246859) (lf 10537246859)) (node (lf 12953526455) (lf 138546787221556) (lf 12953526455) (lf 12953526455)) (node (lf 1876163) (lf 666609713080860684) (lf 1876163) (lf 1876163)) (node (lf 1056881) (lf 127555697705016) (lf 1056881) (lf 1056881))) (node (node (lf 1515671) (lf 1135002771930857488) (lf 1515671) (lf 1515671)) (node (lf 1026930679425286276) (lf 9298113886230101524552) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1049465172316979368) (lf 9003056020057410568204) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440955) (lf 1044949474705473586) (lf 3440955) (lf 3440955))) (node (node (lf 270353) (lf 864776898415689756) (lf 270353) (lf 270353)) (node (lf 131405666967751) (lf 516132) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419314385) (lf 1044956069761974292) (lf 141303419314385) (lf 141303419314385)) (node (lf 3260777) (lf 8707908145663846449220) (lf 3260777) (lf 3260777)))) (node (node (node (lf 2483200005) (lf 864783498371137576) (lf 2483200005) (lf 2483200005)) (node (lf 133603213631667) (lf 7084369475098456277038) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426882121) (lf 122609506648120) (lf 66526426882121) (lf 66526426882121)) (node (lf 1711438235534573684) (lf 6789203551122010554406) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 1224996691971784716) (lf 105561169854499) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1581243) (lf 900819986133090358) (lf 1581243) (lf 1581243)) (node (lf 7047258149) (lf 9002758782482003574796) (lf 7047258149) (lf 7047258149)) (node (lf 3482023) (lf 14765604938) (lf 3482023) (lf 3482023))) (node (node (lf 12550627467) (lf 954868679756480528) (lf 12550627467) (lf 12550627467)) (node (lf 8486430125394151096454) (lf 9298239993616737894484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772246187) (lf 101165002326036) (lf 15772246187) (lf 15772246187)) (node (lf 3342661) (lf 8707746009480191049784) (lf 3342661) (lf 3342661))) (node (node (lf 1368103) (lf 783718699239850024) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 14967078948) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 13288128548) (lf 16577880275) (lf 16577880275)) (node (lf 3424633) (lf 8707809069770579001418) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1630343) (lf 105564055535668) (lf 1630343) (lf 1630343)) (node (lf 64325255864341) (lf 1080959576134516782) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407790235) (lf 1044942878508122180) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980549853) (lf 13960036394) (lf 16980549853) (lf 16980549853))) (node (node (lf 14161240211) (lf 963886881576763476) (lf 14161240211) (lf 14161240211)) (node (lf 1564859) (lf 7896107289032050409536) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 990893082486964236) (lf 7047274535) (lf 7047274535)) (node (lf 3440925) (lf 15570108504) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682637) (lf 756690502795198492) (lf 121506840682637) (lf 121506840682637)) (node (lf 15638012101) (lf 1004418175020449804) (lf 15638012101) (lf 15638012101)) (node (lf 16980484325) (lf 801722103438393364) (lf 16980484325) (lf 16980484325)) (node (lf 3408207) (lf 9002956965054864048184) (lf 3408207) (lf 3408207))) (node (node (lf 8486285992611741450374) (lf 7084369471799921393704) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929188018558074372242) (lf 882810541734133802) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676543674628493180980) (lf 1044932977064558628) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 102265520676922) (lf 1062964968028831826) (lf 102265520676922) (lf 102265520676922)))) (node (node (node (lf 9597722763) (lf 107214598144054) (lf 9597722763) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 954868679756480564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 14967079120) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 101167015591986) (lf 2056383) (lf 2056383))) (node (node (lf 14295474325) (lf 1080949679992307728) (lf 14295474325) (lf 14295474325)) (node (lf 1614019) (lf 9298113881832055013440) (lf 1614019) (lf 1614019)) (node (lf 62129454227497) (lf 909804096448970764) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424553) (lf 9002893911361545863218) (lf 3424553) (lf 3424553))) (node (node (lf 1826977) (lf 837755296490618908) (lf 1826977) (lf 1826977)) (node (lf 59928551710789) (lf 1004410478975811604) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 936859783100186644) (lf 16040911023) (lf 16040911023)) (node (lf 3318163) (lf 909834882774548548) (lf 3318163) (lf 3318163))) (node (node (lf 58827831894059) (lf 7896071247040891846696) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510330785989) (lf 14966997074) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880247) (lf 1098986069003108388) (lf 16577880247) (lf 16577880247)) (lf 109964249595920)))) (node (node (node (node (lf 1335431) (lf 963877533110681628) (lf 1335431) (lf 1335431)) (node (lf 855780147877691534) (lf 963862687287787560) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104419557713690646) (lf 945860937054306354) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980599027) (lf 7231889380094826070054) (lf 16980599027) (lf 16980599027))) (node (node (lf 1140973575) (lf 105558217064483) (lf 1140973575) (lf 1140973575)) (node (lf 1531963) (lf 1135023662652096564) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 8559955859918876213260) (lf 1892547) (lf 1892547)) (node (lf 17249050817) (lf 111063828348996) (lf 17249050817) (lf 17249050817))) (node (node (lf 101165808402580) (lf 109955995041808) (lf 101165808402580) (lf 101165808402580)) (node (lf 47834058006599) (lf 954876376337989708) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255283307) (lf 801722100888141844) (lf 8255283307) (lf 8255283307)) (node (lf 3375425) (lf 8560235103986494619698) (lf 3375425) (lf 3375425))) (node (node (lf 1335331) (lf 900805695434719260) (lf 1335331) (lf 1335331)) (node (lf 8781650092566125297862) (lf 122607492284452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011731804368) (lf 11140382756) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3285391) (lf 8707773038774536716358) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1220741) (lf 107213658980392) (lf 1220741) (lf 1220741)) (node (lf 1089973376620322978) (lf 864786791067549742) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12691900403601495457864) (lf 122610311954488) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 139105067245789) (lf 8707691956389057855526) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 149535729000460) (lf 1135012670153392192) (lf 149535729000460) (lf 149535729000460)) (node (lf 2072763) (lf 954863184614424630) (lf 2072763) (lf 2072763)) (node (lf 7852564549) (lf 111060070252556) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 14094565458) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 109956263641104) (lf 1286173) (lf 1286173)) (node (lf 48933166964805) (lf 122607492390962) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792478797) (lf 13959856148) (lf 68726792478797) (lf 68726792478797)) (node (lf 3293511) (lf 9002902921859335503928) (lf 3293511) (lf 3293511))) (node (node (lf 56628540203047) (lf 819747494782468136) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438020455122562727954) (lf 134155384815652) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 720932) (lf 16309182643) (lf 16309182643)) (node (lf 3187075) (lf 1098989367538155594) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 113262784528436) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407855638) (lf 954863182198259764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 122609506762822) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056879) (lf 7453313361573549899818) (lf 1056879) (lf 1056879))) (node (node (lf 29139004465171) (lf 981902379597906006) (lf 29139004465171) (lf 29139004465171)) (node (lf 1441187619047669792) (lf 927847081589702720) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040927463) (lf 936856484028383244) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 15839494252) (lf 3359007) (lf 3359007))) (node (node (lf 14832345237) (lf 756690504405811228) (lf 14832345237) (lf 14832345237)) (node (lf 50033081294923) (lf 1098983321835044876) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 936849887495389204) (lf 7584210991) (lf 7584210991)) (node (lf 3162451) (lf 1062970470687408184) (lf 3162451) (lf 3162451))) (node (node (lf 31338833174565) (lf 8855256902879259574312) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933972369477) (lf 14966734898) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135041812513980628) (lf 909828284765110308) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 107212852920336) (lf 127558113624152) (lf 107212852920336) (lf 107212852920336)))) (node (node (node (lf 11476787339) (lf 1135014320695902262) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136309) (lf 105561169854516) (lf 66524279136309) (lf 66524279136309)) (node (lf 23623041056) (lf 122610312167506) (lf 23623041056) (lf 23623041056)) (node (lf 1958111) (lf 11946098738) (lf 1958111) (lf 1958111))) (node (node (lf 5838921751) (lf 900812289282998288) (lf 5838921751) (lf 5838921751)) (node (lf 1613893) (lf 981890279936835648) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 114358605250572) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359023) (lf 990900781618610226) (lf 3359023) (lf 3359023))) (node (node (lf 1826971) (lf 954848888547082268) (lf 1826971) (lf 1826971)) (node (lf 1495254455082893380) (lf 114362028294164) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 62129856946281) (lf 8560199058696801173524) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473761) (lf 114362363347012) (lf 3473761) (lf 3473761))) (node (node (lf 12550791339) (lf 900812289551695912) (lf 12550791339) (lf 12550791339)) (node (lf 117112149942421) (lf 1827036) (lf 117112149942421) (lf 117112149942421)) (node (lf 1112522164304265398) (lf 120959835652132) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 119859854393360))))) (node (node (node (node (node (lf 155655) (lf 138549404860432) (lf 155655) (lf 155655)) (node (lf 8633913991695749628042) (lf 954855485617045544) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134704470204565) (lf 16376127604) (lf 134704470204565) (lf 134704470204565)) (node (lf 66527500640313) (lf 134154378182692) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1155085) (lf 927848738104918074) (lf 1155085) (lf 1155085)) (node (lf 66524816023605) (lf 963880277192015924) (lf 66524816023605) (lf 66524816023605)) (node (lf 876645) (lf 129755190755416) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 107764488110136) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159251) (lf 92367030124560) (lf 12282159251) (lf 12282159251)) (node (lf 97926681079912863791333380) (lf 954873077803089992) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404841) (lf 8707809035685718540300) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424567) (lf 909824987169898546) (lf 3424567) (lf 3424567))) (node (node (lf 1826959) (lf 7379517370382741323804) (lf 1826959) (lf 1826959)) (node (lf 61028197556295) (lf 122605479329812) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200706664) (lf 945837291514511380) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3195235) (lf 8707809066472044118084) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1335443) (lf 1134996726765027356) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 1134999473396580392) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 1044940128856637490) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250203) (lf 13960003622) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301985295) (lf 927848738507571264) (lf 5301985295) (lf 5301985295)) (node (lf 16845856947) (lf 837769591349788726) (lf 16845856947) (lf 16845856947)) (node (lf 1990851) (lf 882782497342259212) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 129755526299716) (lf 3219847) (lf 3219847))) (node (node (lf 6107389979) (lf 8053489680) (lf 6107389979) (lf 6107389979)) (node (lf 118211393167559) (lf 117655797940300) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846266603) (lf 1044916484390027284) (lf 16846266603) (lf 16846266603)) (node (lf 3522881) (lf 1098999267303784498) (lf 3522881) (lf 3522881))) (node (node (lf 1368227) (lf 1080949679992700956) (lf 1368227) (lf 1368227)) (node (lf 132505178595529) (lf 122608834625572) (lf 132505178595529) (lf 132505178595529)) (node (lf 7852679219) (lf 1098969576328445988) (lf 7852679219) (lf 7852679219)) (node (lf 3539313) (lf 945870284513755210) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1105927) (lf 878307492130979886) (lf 1105927) (lf 1105927)) (node (lf 31339638579221) (lf 900815591039369262) (lf 31339638579221) (lf 31339638579221)) (node (lf 1558312547386998810) (lf 1099000916973879352) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 141304224719069) (lf 909818390100131878) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10134659219) (lf 117660831105100) (lf 10134659219) (lf 10134659219)) (node (lf 2072733) (lf 900822185156345914) (lf 2072733) (lf 2072733)) (node (lf 15638241477) (lf 129751768203276) (lf 15638241477) (lf 15638241477)) (node (lf 3522833) (lf 16376266868) (lf 3522833) (lf 3522833))) (node (node (lf 86322065875085) (lf 8053686288) (lf 86322065875085) (lf 86322065875085)) (node (lf 114912455614661) (lf 12818939916) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429788193594314358860) (lf 129752305074196) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3293515) (lf 8707773031077955321912) (lf 3293515) (lf 3293515))) (node (node (lf 96218610196615) (lf 927833887449972776) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410819158163) (lf 1004410480183771174) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867093) (lf 882803388063301668) (lf 68727597867093) (lf 68727597867093)) (node (lf 3441021) (lf 129756331606104) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1646725) (lf 131948911951907) (lf 1646725) (lf 1646725)) (node (lf 101717107859607) (lf 954865381221548084) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053717661) (lf 1062958376529264710) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105595) (lf 882798991359115306) (lf 2105595) (lf 2105595))) (node (node (lf 10182981059645083369476) (lf 138551552344184) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 17248559289) (lf 105561169952832) (lf 17248559289) (lf 17248559289)) (node (lf 16040911015) (lf 9002893890470824935436) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 7305739413381651562546) (lf 3227941) (lf 3227941))) (node (node (lf 221199) (lf 783712100559470620) (lf 221199) (lf 221199)) (node (lf 120410416439435) (lf 860280997248581652) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 990899680093700116) (lf 16175194347) (lf 16175194347)) (node (lf 3391829) (lf 7453376426261984362564) (lf 3391829) (lf 3391829))) (node (node (lf 12416524455) (lf 837761894768394280) (lf 12416524455) (lf 12416524455)) (node (lf 64327135158293) (lf 13289119814) (lf 64327135158293) (lf 64327135158293)) (node (lf 138554908639444) (lf 1062950674377408548) (lf 138554908639444) (lf 138554908639444)) (node (lf 13086654480) (lf 1062977070173093992) (lf 13086654480) (lf 13086654480))))) (node (node (node (node (lf 1106053) (lf 107212853116956) (lf 1106053) (lf 1106053)) (node (lf 15839084684) (lf 92367030419496) (lf 15839084684) (lf 15839084684)) (node (lf 1098995421161226388) (lf 882810542271004722) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113643749955258445145505848) (lf 127558113624100) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 42333143965709) (lf 1080966176089964602) (lf 42333143965709) (lf 42333143965709)) (node (lf 11511308765289750364200) (lf 117653516156980) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1892581) (lf 127558114336872) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 115461069619256) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429905047) (lf 95662612267024) (lf 14429905047) (lf 14429905047)) (node (lf 125908377182341) (lf 1135017065582264392) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080992019110461640) (lf 1098955282677694476) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3326265) (lf 945870282903142450) (lf 3326265) (lf 3326265))) (node (node (lf 4362346525) (lf 864776895462899740) (lf 4362346525) (lf 4362346525)) (node (lf 114912858300615) (lf 1098983322371915796) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419347177) (lf 120956211888148) (lf 141303419347177) (lf 141303419347177)) (node (lf 3342691) (lf 1044956072983199812) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1409392645) (lf 92363473453096) (lf 1409392645) (lf 1409392645)) (node (lf 63225878470707) (lf 95662612316206) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526426882133) (lf 882810542673657912) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072701) (lf 127554489745446) (lf 2072701) (lf 2072701))) (node (node (lf 13892706439) (lf 981891934036115520) (lf 13892706439) (lf 13892706439)) (node (lf 138001260109995) (lf 8855301946572114755638) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315726437) (lf 1062926485121433612) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 127556637229126) (lf 3318163) (lf 3318163))) (node (node (lf 14698127515) (lf 100063611633680) (lf 14698127515) (lf 14698127515)) (node (lf 118211393151111) (lf 9298113889528636407886) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943787) (lf 8560036929110215540756) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 7748515317645549535288) (lf 3227973) (lf 3227973))) (node (node (lf 10773348921001831055364) (lf 954848890963263516) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16107839694) (lf 12818513956) (lf 16107839694) (lf 16107839694)) (node (lf 16846332147) (lf 11945787428) (lf 16846332147) (lf 16846332147)) (node (lf 3309941) (lf 1062963874825601098) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1171591) (lf 107214597963828) (lf 1171591) (lf 1171591)) (node (lf 64324987412501) (lf 95665565302830) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139083) (lf 945863686705791044) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050845) (lf 9003056034351061729318) (lf 17249050845) (lf 17249050845))) (node (node (lf 12013723795) (lf 113262784872526) (lf 12013723795) (lf 12013723795)) (node (lf 516151) (lf 9298113878533520130106) (lf 516151) (lf 516151)) (node (lf 1099008067021611204) (lf 7453313345080875483148) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326229) (lf 129756465823826) (lf 3326229) (lf 3326229))) (node (node (lf 14832345243) (lf 1135023662652096528) (lf 14832345243) (lf 14832345243)) (node (lf 15638012103) (lf 1004403881369075724) (lf 15638012103) (lf 15638012103)) (node (lf 139104396091621) (lf 7453286327881157722132) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457357) (lf 1098992670636671032) (lf 3457357) (lf 3457357))) (node (node (lf 127005875364007) (lf 1080956277062271016) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605361344659) (lf 122610311807014) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329169461) (lf 945853783786012708) (lf 68727329169461) (lf 68727329169461)) (node (lf 3383707) (lf 134155184242804) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2885787659) (lf 138551552344116) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651925158) (lf 900825483422728244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553297944732) (lf 1098989372571549770) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105535) (lf 120957688283178) (lf 2105535) (lf 2105535))) (node (node (lf 14295408787) (lf 864776894657298448) (lf 14295408787) (lf 14295408787)) (node (lf 581699) (lf 9298086860234290741312) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 8707754992490189996044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 8560118010396182773810) (lf 3162407) (lf 3162407))) (node (node (lf 1319063) (lf 8855220867485170778140) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 1004400583371014164) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 891794095985967124) (lf 16040943823) (lf 16040943823)) (node (lf 3359067) (lf 9002902928456405270596) (lf 3359067) (lf 3359067))) (node (node (lf 127555698237606) (lf 7379562412976084877352) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327135043605) (lf 1704127) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 120959432949796) (lf 7986798647) (lf 7986798647)) (lf 105564055535632)))) (node (node (node (node (lf 1597573) (lf 878307490923020316) (lf 1597573) (lf 1597573)) (node (lf 96218744414351) (lf 954855488033030184) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104419557713788998) (lf 909832140035276850) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8255332443) (lf 1099005860212703268) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537246853) (lf 1135014320964337722) (lf 10537246853) (lf 10537246853)) (node (lf 12416639145) (lf 963883575726948404) (lf 12416639145) (lf 12416639145)) (node (lf 1876131) (lf 81373255860236) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 129754720993336) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319061) (lf 100059182432272) (lf 1319061) (lf 1319061)) (node (lf 8412670170696942895236) (lf 963880279473832008) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1080992019110232232) (lf 9003074034455920082956) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3506491) (lf 1098992670234017842) (lf 3506491) (lf 3506491))) (node (node (lf 532513) (lf 9298023790048298139676) (lf 532513) (lf 532513)) (node (lf 114912858267791) (lf 1564708) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011731837160) (lf 1062970468271489044) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3178861) (lf 9003056050843736145988) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4630683653) (lf 963862690173468712) (lf 4630683653) (lf 4630683653)) (node (lf 133602945163411) (lf 819750797746552878) (lf 133602945163411) (lf 133602945163411)) (node (lf 5973385289) (lf 1004418177973239864) (lf 5973385289) (lf 5973385289)) (node (lf 1711438235534573676) (lf 9002812839971183280166) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 149534722342924) (lf 105564055994432) (lf 149534722342924) (lf 149534722342924)) (node (lf 12953542813) (lf 900819989085880374) (lf 12953542813) (lf 12953542813)) (node (lf 7852630117) (lf 97865930522636) (lf 7852630117) (lf 7852630117)) (node (lf 3383707) (lf 127556905664586) (lf 3383707) (lf 3383707))) (node (node (lf 14698111115) (lf 1080969471201902608) (lf 14698111115) (lf 14698111115)) (node (lf 8486466154191170060422) (lf 1135023662652391508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023324234301610) (lf 107762072190996) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162439) (lf 9002893914660080746552) (lf 3162439) (lf 3162439))) (node (node (lf 30239724216359) (lf 7822203205952626606120) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033618231379) (lf 127556167467044) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 13556596772) (lf 16577880243) (lf 16577880243)) (node (lf 3449251) (lf 120959835766858) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 107215269134388) (lf 11208351879) (lf 11208351879)) (node (lf 64324987297813) (lf 1135002771931463726) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675210) (lf 1062957277017636932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980484317) (lf 14765342762) (lf 16980484317) (lf 16980484317))) (node (node (lf 14161436819) (lf 1080980466318344227) (lf 14161436819) (lf 14161436819)) (node (lf 1564855) (lf 8043681241621995257920) (lf 1564855) (lf 1564855)) (node (lf 7449927751) (lf 8707691942095406694412) (lf 7449927751) (lf 7449927751)) (node (lf 3473693) (lf 15838576728) (lf 3473693) (lf 3473693))) (node (node (lf 14832378013) (lf 6715371533333206204444) (lf 14832378013) (lf 14832378013)) (node (lf 15638077641) (lf 105012756414476) (lf 15638077641) (lf 15638077641)) (node (lf 1135039063399416036) (lf 990889784488902676) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440975) (lf 1062950674377670712) (lf 3440975) (lf 3440975))) (node (node (lf 8486322021408760414342) (lf 7379517376979811090472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8929206032956583854226) (lf 945860936517435434) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434676557187076642734132) (lf 1098976173398310948) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 107215269134371) (lf 1098993765584666706) (lf 107215269134371) (lf 107215269134371)))) (node (node (node (lf 10403029131) (lf 1080963977066709046) (lf 10403029131) (lf 10403029131)) (node (lf 1515577) (lf 963875879145439284) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 134155385569396) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 107764085456946) (lf 2023663) (lf 2023663))) (node (node (lf 14295408773) (lf 783718697226534928) (lf 14295408773) (lf 14295408773)) (node (lf 1630403) (lf 8855401031261475225664) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 990902978091761676) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162411) (lf 936857586090164274) (lf 3162411) (lf 3162411))) (node (node (lf 1269911) (lf 864776894657495068) (lf 1269911) (lf 1269911)) (node (lf 42336231399437) (lf 891817739512496148) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040714415) (lf 7748542319452104507412) (lf 16040714415) (lf 16040714415)) (node (lf 3375457) (lf 990902981849858116) (lf 3375457) (lf 3375457))) (node (node (lf 10994520702000933650442) (lf 8855301938875533361192) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 134705007206611) (lf 1564760) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781975) (lf 108857557303332) (lf 16577781975) (lf 16577781975)) (lf 113262784528400)))) (node (node (node (node (lf 1597575) (lf 981891931620196380) (lf 1597575) (lf 1597575)) (node (lf 1071961176664260774) (lf 9298122875837170237480) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164807) (lf 1004418177570586674) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 97867675353126) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154255887) (lf 105564055633984) (lf 3154255887) (lf 3154255887)) (node (lf 11585104751532957909018) (lf 981902372551442484) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892515) (lf 9002677717688710758412) (lf 1892515) (lf 1892515)) (node (lf 17248952513) (lf 13960249412) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269787) (lf 5100699664) (lf 1269787) (lf 1269787)) (node (lf 56630687883271) (lf 963886874261880908) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315742795) (lf 882786895388770324) (lf 7315742795) (lf 7315742795)) (node (lf 3408193) (lf 9002956961756329164850) (lf 3408193) (lf 3408193))) (node (node (lf 303139) (lf 9298059818845317169180) (lf 303139) (lf 303139)) (node (lf 8191291231262545068174) (lf 105015708942372) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011597586640) (lf 801731996492808228) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3375473) (lf 945864779305205830) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1613957) (lf 95668450787374) (lf 1613957) (lf 1613957)) (node (lf 1089971177395601554) (lf 7822284274044454305838) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1794139) (lf 1044940129259290680) (lf 1794139) (lf 1794139)) (node (lf 16980599029) (lf 9002839861568947552294) (lf 16980599029) (lf 16980599029))) (node (node (lf 1204243) (lf 1135014321366990912) (lf 1204243) (lf 1204243)) (node (lf 16980074653) (lf 7379562422871689527354) (lf 16980074653) (lf 16980074653)) (node (lf 7852564517) (lf 13959790604) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 1704024) (lf 3375377) (lf 3375377))) (node (node (lf 15944730714125) (lf 954873077803057168) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259987013) (lf 860268902083624972) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930637) (lf 115458653700116) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342663) (lf 936859785516105784) (lf 3342663) (lf 3342663))) (node (node (lf 88859811084653856798556166) (lf 837761893560385576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410953392339) (lf 12819152934) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 1802276) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3219847) (lf 1062970471895367754) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 117653515960355) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407757334) (lf 1080963973643681844) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 1004418178912763974) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 828755795830571050) (lf 1007735) (lf 1007735))) (node (node (lf 29139004465157) (lf 117660831383638) (lf 29139004465157) (lf 29139004465157)) (node (lf 11806492703664705568800) (lf 954868679756578880) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577798375) (lf 7748515293456293724172) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 16376365172) (lf 3490079) (lf 3490079))) (node (node (lf 14832345229) (lf 7822176177757792567324) (lf 14832345229) (lf 14832345229)) (node (lf 50033081278475) (lf 1099000914021089292) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449960527) (lf 8560117993903508357140) (lf 7449960527) (lf 7449960527)) (node (lf 3195219) (lf 1098999267706437688) (lf 3195219) (lf 3195219))) (node (node (lf 57727112241189) (lf 819747499211669544) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327403610195) (lf 12819300408) (lf 64327403610195) (lf 64327403610195)) (node (lf 138554908754148) (lf 114361557778468) (lf 138554908754148) (lf 138554908754148)) (node (lf 92369915805712) (lf 129757136912472) (lf 92369915805712) (lf 92369915805712)))) (node (node (node (lf 13624270987) (lf 864793393975787578) (lf 13624270987) (lf 13624270987)) (node (lf 35737953558569) (lf 1135012667535654964) (lf 35737953558569) (lf 35737953558569)) (node (lf 193522637144096) (lf 1044950575089516626) (lf 193522637144096) (lf 193522637144096)) (node (lf 1958079) (lf 14765408306) (lf 1958079) (lf 1958079))) (node (node (lf 1237139) (lf 92364077334544) (lf 1237139) (lf 1237139)) (node (lf 46734412161093) (lf 9298140903429819285568) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807751488355205487820872) (lf 120960238845964) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162419) (lf 8560181060790966075442) (lf 3162419) (lf 3162419))) (node (node (lf 1237135) (lf 963856087936040988) (lf 1237135) (lf 1237135)) (node (lf 1495237412451287052) (lf 122609506353172) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 70926084186217) (lf 8707773011286746021908) (lf 70926084186217) (lf 70926084186217)) (node (lf 3490145) (lf 120960239304772) (lf 3490145) (lf 3490145))) (node (node (lf 11745452171) (lf 7822320299542938452008) (lf 11745452171) (lf 11745452171)) (node (lf 134704470319253) (lf 15570821224) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528306077785) (lf 1044946171204288548) (lf 66528306077785) (lf 66528306077785)) (lf 131952334995472))))) (node (node (node (node (node (lf 155659) (lf 138551552344080) (lf 155659) (lf 155659)) (node (lf 1400973) (lf 963862685006004264) (lf 1400973) (lf 1400973)) (node (lf 1098999269653364932) (lf 16376389748) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113643749955258445950943320) (lf 14764671012) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 15944059559947) (lf 954870335869190202) (lf 15944059559947) (lf 15944059559947)) (node (lf 66524279119913) (lf 1080973869248479284) (lf 66524279119913) (lf 66524279119913)) (node (lf 942183) (lf 129757338239064) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 108863999754296) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642899) (lf 1134999473395925008) (lf 14429642899) (lf 14429642899)) (node (lf 97926681115941660810297348) (lf 963880277192048712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789388489) (lf 120955675017228) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506487) (lf 990902980641898546) (lf 3506487) (lf 3506487))) (node (node (lf 8191210140627507527822) (lf 819740899189112860) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1504245711217672206) (lf 120959098060820) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 132507192107241) (lf 990907376675209236) (lf 132507192107241) (lf 132507192107241)) (node (lf 3228003) (lf 120959433113668) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1597587) (lf 1135014318951071772) (lf 1597587) (lf 1597587)) (node (lf 32439284441139) (lf 819750793317351470) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553853078) (lf 1062954527366152242) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250171) (lf 115459861659686) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745222795) (lf 954870336271843392) (lf 11745222795) (lf 11745222795)) (node (lf 12550758555) (lf 7379562420672666271798) (lf 12550758555) (lf 12550758555)) (node (lf 1990819) (lf 909804095509135372) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 134153572876356) (lf 3227907) (lf 3227907))) (node (node (lf 10537361555) (lf 138546787024912) (lf 10537361555) (lf 10537361555)) (node (lf 113812943986823) (lf 131949449314380) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906726091) (lf 1098959680723779604) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 9003056040948131495986) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 85769960652828) (lf 1400995) (lf 1400995)) (node (lf 131955422773448) (lf 122609103093796) (lf 131955422773448) (lf 131955422773448)) (node (lf 8255332435) (lf 11408850980) (lf 8255332435) (lf 8255332435)) (node (lf 3178869) (lf 114362766000202) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4764852231) (lf 95668451344430) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864371) (lf 927837185985052718) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439179) (lf 1004411581708681284) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050869) (lf 120960239058982) (lf 17249050869) (lf 17249050869))) (node (node (lf 10403094675) (lf 13087211596) (lf 10403094675) (lf 10403094675)) (node (lf 138551351525532) (lf 102262635069498) (lf 138551351525532) (lf 138551351525532)) (node (lf 16443613413) (lf 134149814779916) (lf 16443613413) (lf 16443613413)) (node (lf 3178773) (lf 14093582418) (lf 3178773) (lf 3178773))) (node (node (lf 10537361557) (lf 954876376337989648) (lf 10537361557) (lf 10537361557)) (node (lf 128106595147973) (lf 860285394758287372) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091627) (lf 134150351650836) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342667) (lf 114361558040632) (lf 3342667) (lf 3342667))) (node (node (lf 127005338443943) (lf 954855485616848936) (lf 127005338443943) (lf 127005338443943)) (node (lf 133604958691475) (lf 1004411579695415334) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727597867061) (lf 891810587452260388) (lf 68727597867061) (lf 68727597867061)) (node (lf 3506557) (lf 134154378182744) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1646761) (lf 131952334995508) (lf 1646761) (lf 1646761)) (node (lf 135802102669479) (lf 963872580610506804) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553297944788) (lf 1098987173548294214) (lf 138553297944788) (lf 138553297944788)) (node (lf 2105591) (lf 8560172049193664806954) (lf 2105591) (lf 2105591))) (node (node (lf 83418980840616371454885892) (lf 756690501989793808) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1153027620231119008) (lf 1135012667535753280) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781959) (lf 7453376395475658784780) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 7748461271151486107698) (lf 3260709) (lf 3260709))) (node (node (lf 188431) (lf 7084333436405832597532) (lf 188431) (lf 188431)) (node (lf 129206509461643) (lf 12819005460) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194343) (lf 8560172037099036901396) (lf 16175194343) (lf 16175194343)) (node (lf 3424597) (lf 891820484265033796) (lf 3424597) (lf 3424597))) (node (node (lf 128105521160359) (lf 7896044225443127574568) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327403610181) (lf 14966898758) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 1098979471933243428) (lf 2023543) (lf 2023543)) (node (lf 107214597963792) (lf 1099005867192123496) (lf 107214597963792) (lf 107214597963792))))) (node (node (node (node (lf 1138821) (lf 878301993364799516) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 1134999473396219944) (lf 1433647) (lf 1433647)) (node (lf 1098999269653250196) (lf 1004410480989077554) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056315) (lf 129757136912420) (lf 2056315) (lf 2056315))) (node (node (lf 9887797105876965343236) (lf 1080971125435793466) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11511308769138242388008) (lf 119852807847988) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1925349) (lf 1099005865245966440) (lf 1925349) (lf 1925349)) (node (lf 1056889) (lf 12348751928) (lf 1056889) (lf 1056889))) (node (node (lf 1237141) (lf 1080959575597105168) (lf 1237141) (lf 1237141)) (node (lf 1026937276696404162) (lf 7896161336625625464904) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1080992019110461608) (lf 1044956069225103372) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359035) (lf 114361155387442) (lf 3359035) (lf 3359035))) (node (node (lf 270365) (lf 7822284264148849655836) (lf 270365) (lf 270365)) (node (lf 131405666967755) (lf 1099000914557960212) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057856721) (lf 1062930883168370708) (lf 132507057856721) (lf 132507057856721)) (node (lf 3178857) (lf 1062970471492714564) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2483134469) (lf 819747502097350696) (lf 2483134469) (lf 2483134469)) (node (lf 92487031301390908245950482) (lf 954858784151732270) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5973401673) (lf 1004411580903374904) (lf 5973401673) (lf 5973401673)) (node (lf 68727732084845) (lf 129753513033766) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13892968591) (lf 1080969474624847936) (lf 13892968591) (lf 13892968591)) (node (lf 138001260109979) (lf 864791192066850870) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852597349) (lf 1098955282677268492) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 13960298570) (lf 3326211) (lf 3326211))) (node (node (lf 12550627475) (lf 900825483422728208) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489772093634) (lf 963886876543598676) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250187) (lf 8707628896098669903892) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 882806687940509752) (lf 3260741) (lf 3260741))) (node (node (lf 88255274414891845003001860) (lf 9298113862040845713436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 131955422773448) (lf 14965997604) (lf 131955422773448) (lf 131955422773448)) (node (lf 16443662547) (lf 12348489764) (lf 16443662547) (lf 16443662547)) (node (lf 3342709) (lf 945866978328461386) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1237127) (lf 102265520603188) (lf 1237127) (lf 1237127)) (node (lf 31339638464533) (lf 954858786567913518) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733373595) (lf 1004418178778546244) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527069) (lf 101166478721066) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14161207443) (lf 1135020368882270286) (lf 14161207443) (lf 14161207443)) (node (lf 516143) (lf 900825483691229248) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 936849886958518284) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 134154512400466) (lf 3375389) (lf 3375389))) (node (node (lf 88521223348365) (lf 138546787581968) (lf 88521223348365) (lf 88521223348365)) (node (lf 128107132035269) (lf 882810539720867852) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175177957) (lf 936846588960456724) (lf 16175177957) (lf 16175177957)) (node (lf 3490125) (lf 8560235107285029503032) (lf 3490125) (lf 3490125))) (node (node (lf 6715398561535624495238) (lf 1134999473396023336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8929206034056162730178) (lf 1099000915765919782) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676557187077582389332) (lf 97862440861732) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3408255) (lf 1099005866386817128) (lf 3408255) (lf 3408255)))) (node (node (node (lf 5033271307) (lf 878304194132918326) (lf 5033271307) (lf 5033271307)) (node (lf 9076653869361651925142) (lf 105558217064500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135028616763703452) (lf 122609641062482) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056439) (lf 1098971775352111146) (lf 2056439) (lf 2056439))) (node (node (lf 117108525670547) (lf 85767007469584) (lf 117108525670547) (lf 117108525670547)) (node (lf 614467) (lf 8855392024062220468288) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 936859782563315724) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 8707691962986127622194) (lf 3211559) (lf 3211559))) (node (node (lf 1319055) (lf 783712105122873372) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 860288693830090772) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 8560181044298291658772) (lf 16040943791) (lf 16040943791)) (node (lf 3391835) (lf 936859786321412164) (lf 3391835) (lf 3391835))) (node (node (lf 1400875) (lf 864783492532666408) (lf 1400875) (lf 1400875)) (node (lf 12544308436063486623764) (lf 1827024) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986667575) (lf 1044942872669356068) (lf 7986667575) (lf 7986667575)) (lf 107215269134352)))) (node (node (node (node (lf 1138823) (lf 107212853313564) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 9298113868637915480104) (lf 131403384971431) (lf 131403384971431)) (node (lf 12617969311018801217558) (lf 114362028539954) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 8255266907) (lf 1099008059235991588) (lf 8255266907) (lf 8255266907))) (node (node (lf 85771370446980) (lf 900825489529700416) (lf 85771370446980) (lf 85771370446980)) (node (lf 12953526441) (lf 963886874261880884) (lf 12953526441) (lf 12953526441)) (node (lf 1925351) (lf 7231790286609372577804) (lf 1925351) (lf 1925351)) (node (lf 1056833) (lf 134152767569976) (lf 1056833) (lf 1056833))) (node (node (lf 1515669) (lf 102258474123280) (lf 1515669) (lf 1515669)) (node (lf 1026937276495052932) (lf 981894677983346760) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1080992018976014504) (lf 747678904554389524) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3522875) (lf 945853784188928050) (lf 3522875) (lf 3522875))) (node (node (lf 1319069) (lf 900805692481929244) (lf 1319069) (lf 1319069)) (node (lf 131405666967695) (lf 1826852) (lf 131405666967695) (lf 131405666967695)) (node (lf 1085498367919587536) (lf 9003056024455457079316) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3244397) (lf 9003074065242245660740) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630814725) (lf 1080956280485314600) (lf 4630814725) (lf 4630814725)) (node (lf 133603213598867) (lf 7822257252446690033710) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120901717) (lf 105015709204536) (lf 8120901717) (lf 8120901717)) (node (lf 1711438235534524524) (lf 7453313359374526644262) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 1224996691971784716) (lf 105561169879104) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16980123835) (lf 954863182198439990) (lf 16980123835) (lf 16980123835)) (node (lf 7315693637) (lf 101164465455116) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 129755928952906) (lf 3244301) (lf 3244301))) (node (node (lf 14698373275) (lf 105561169854480) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489704943750) (lf 1135039055815180400) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 108861583835156) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 891813887195267128) (lf 3211591) (lf 3211591))) (node (node (lf 30239321546759) (lf 783718702192640040) (lf 30239321546759) (lf 30239321546759)) (node (lf 102157552558725185994768402) (lf 129757338239012) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 1703972) (lf 16846315731) (lf 16846315731)) (node (lf 3506553) (lf 1044946171204403274) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13355835527) (lf 10939367476) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 864791188308672564) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 1098986074036666436) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131228) (lf 936846590436851754) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7748434236364146507923) (lf 1080980466318344259) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564847) (lf 900825486644019264) (lf 1564847) (lf 1564847)) (node (lf 7986798663) (lf 9002839847275296391180) (lf 7986798663) (lf 7986798663)) (node (lf 3490077) (lf 16375513176) (lf 3490077) (lf 3490077))) (node (node (lf 10537312397) (lf 6862945485923151052828) (lf 10537312397) (lf 10537312397)) (node (lf 1044949476249747652) (lf 122604942458892) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7584211051) (lf 8560090972305744085012) (lf 7584211051) (lf 7584211051)) (node (lf 3457359) (lf 1098979471933505592) (lf 3457359) (lf 3457359))) (node (node (lf 8486322024707295297670) (lf 819747496258879528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929206034056095482002) (lf 1098983323848310826) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576213) (lf 882806686598234148) (lf 139104664576213) (lf 139104664576213)) (node (lf 105564055560256) (lf 1098999269451268178) (lf 105564055560256) (lf 105564055560256)))) (node (node (node (lf 11476770955) (lf 100066497855542) (lf 11476770955) (lf 11476770955)) (node (lf 35737953558581) (lf 981890277923356724) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827023) (lf 115461539430482) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 13960101938) (lf 2023647) (lf 2023647))) (node (node (lf 954848892909928580) (lf 92362466721808) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1663171) (lf 963875881427320896) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 9002920912068589207564) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309867) (lf 7748524321546269409330) (lf 3309867) (lf 3309867))) (node (node (lf 1269903) (lf 900805692213329948) (lf 1269903) (lf 1269903)) (node (lf 59928551710733) (lf 1004411578487455764) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855513644349823500462) (lf 909808494495481876) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408225) (lf 8560199085085080240196) (lf 3408225) (lf 3408225))) (node (node (lf 10994736874783047434250) (lf 864783495485456424) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510330785941) (lf 1826904) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781943) (lf 1098987168514752548) (lf 16577781943) (lf 16577781943)) (lf 117660831105040)))) (node (node (node (node (lf 1204363) (lf 1080953531236483100) (lf 1204363) (lf 1204363)) (node (lf 1071961176664260750) (lf 8855419032465845207080) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 118211661586583) (lf 105015306551346) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599003) (lf 101166210285606) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301739535) (lf 105558217089088) (lf 5301739535) (lf 5301739535)) (node (lf 11585104751532957843482) (lf 1135024762163740724) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990891) (lf 9395535884) (lf 1990891) (lf 1990891)) (node (lf 141304157569216) (lf 13154058308) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1946378259) (lf 116553870114832) (lf 1946378259) (lf 1946378259)) (node (lf 98531217821735768226848834) (lf 1080980466318344268) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742763) (lf 891794094777729044) (lf 7315742763) (lf 7315742763)) (node (lf 3440961) (lf 120958225154098) (lf 3440961) (lf 3440961))) (node (node (lf 319523) (lf 927827290380402716) (lf 319523) (lf 319523)) (node (lf 8781650092566125297806) (lf 122607894986788) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 882796790993436708) (lf 1990771) (lf 1990771)) (node (lf 3457393) (lf 120959567331398) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10000375941) (lf 819750800632234030) (lf 10000375941) (lf 10000375941)) (node (lf 1089973376418857106) (lf 8855301942174068244526) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1558312547387064394) (lf 1062954527768805432) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 16980599021) (lf 882796792335859750) (lf 16980599021) (lf 16980599021))) (node (node (lf 3422724115) (lf 963880284506996808) (lf 3422724115) (lf 3422724115)) (node (lf 1581213) (lf 864793388137316410) (lf 1581213) (lf 1581213)) (node (lf 6778560549) (lf 9395961868) (lf 6778560549) (lf 6778560549)) (node (lf 3408145) (lf 1802448) (lf 3408145) (lf 3408145))) (node (node (lf 18143888187405) (lf 109959216431120) (lf 18143888187405) (lf 18143888187405)) (node (lf 57730333745223) (lf 122604942032908) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429734148749317144652) (lf 9932832788) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3457353) (lf 909828285704781880) (lf 3457353) (lf 3457353))) (node (node (lf 88859811120682653817520134) (lf 864783491727261736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605092925651) (lf 14966636582) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007157) (lf 15570108452) (lf 2007157) (lf 2007157)) (node (lf 3375485) (lf 9003074068540780544074) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1384583) (lf 117653516083252) (lf 1384583) (lf 1384583)) (node (lf 101717107957927) (lf 864793387331960884) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766869) (lf 122608834773062) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007727) (lf 990893084500230186) (lf 1007727) (lf 1007727))) (node (node (lf 46732801187861) (lf 1135024766928781398) (lf 46732801187861) (lf 46732801187861)) (node (lf 1441222253865320480) (lf 963875879145537600) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15638257863) (lf 882782498684698636) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 129757942218856) (lf 3522847) (lf 3522847))) (node (node (lf 8117288054694580748428) (lf 8855193845887406506012) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99740291179273090748661770) (lf 105013292859412) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927759) (lf 7453367392674450538516) (lf 7449927759) (lf 7449927759)) (node (lf 3227987) (lf 8707908139066776682552) (lf 3227987) (lf 3227987))) (node (node (lf 57728185999399) (lf 9297978760649094119464) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933972369429) (lf 14966784056) (lf 48933972369429) (lf 48933972369429)) (node (lf 138554908754132) (lf 101160975794212) (lf 138554908754132) (lf 138554908754132)) (node (lf 107213658325008) (lf 134155183489112) (lf 107213658325008) (lf 107213658325008)))) (node (node (node (lf 11476885643) (lf 878307492936286266) (lf 11476885643) (lf 11476885643)) (node (lf 66524816023607) (lf 109956263641140) (lf 66524816023607) (lf 66524816023607)) (node (lf 23623368736) (lf 1098993770618060882) (lf 23623368736) (lf 23623368736)) (node (lf 1827007) (lf 127555295051826) (lf 1827007) (lf 1827007))) (node (node (lf 1237127) (lf 954855485616750608) (lf 1237127) (lf 1237127)) (node (lf 55531042086981) (lf 1080969471739166784) (lf 55531042086981) (lf 55531042086981)) (node (lf 108807456308923179341512744) (lf 1044949472155336716) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195187) (lf 9002902918560800620594) (lf 3195187) (lf 3195187))) (node (node (lf 1564823) (lf 1080949679992504348) (lf 1564823) (lf 1564823)) (node (lf 1495254455082893324) (lf 945860935041040404) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1657386792662171752) (lf 9002920916466635718676) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3514795) (lf 1062963874422947908) (lf 3514795) (lf 3514795))) (node (node (lf 15772016811) (lf 7896107275837910876200) (lf 15772016811) (lf 15772016811)) (node (lf 134705007206597) (lf 15571083368) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306077753) (lf 1062960569982205988) (lf 66528306077753) (lf 66528306077753)) (lf 131954482479120))))))
set_option maxRecDepth 524288 in
private def p26564 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9c2139c2d504e50ac616982b083ab06940ea41d1834a07420ebc1a503ad08e60d48238847b06a411e43d785f20f5a1e8c2f907a1073e0d281ce866b0bd419a442988ea10a2213c475084d109623a842484d70b54135426f85aa09ba120c1a9048108ee0d4823a847f06a411f4205834e081219bc2f5066d0cce17a8332865f0bd4197433185ea0cc21b6c2f706d90dbe17b836e87ab0be41ea442188ea1082211c47508451176239845c88b311cc22c445788e6115a22dc47308b5437617a90dc879f0be41e7501d88ea4072829c1a920a540be16a902ea1fb01048004265834a09923a2c0430e8943ee0468a90a1f3130c2ee50f780aa074a10fc1cf03aa139410f50f5819603da879c035060d43c684683068d971dcc36580e4a1df130c28790ed89321772379c7b50de51c163da8704a01b403411750eb8ad61652874c5d121cf0c1c39887aca1cb02fc86250e3a1221eb2870c05521b6074a86fc4c9062d437602e84eb066d436e05580a700510c1e1758306a1b3126c00e81d29b0b1a5c23e4d619b0a0f741f583e71ac136166c283e507c2358a6c2cd8507da3e021e9c2f907a5430608190c0a1af04840a050d5831e1e040a086d98e4e1b6285fc195217d434e092861921a30ed422150cf89c2144a866c5670aca12a2865c2d5020209aa864c7790f671ed43d94cf786e60de467b50c78cce19bc32b50c585d600d4072908d060d0f4e2dd83d2a1870be4179840ca18311d42fa8329084d3b3e7538d4707c63b3a1e9c0d507a542fe34b847d20be0b7a220c123076a110285ec2f70a6612a285dc51f00da122c0fb878d0df31c6437c50b981960f5285bd0b3216b01440ea43cf88e611d41e750b389d21394340422f834608ba858c2f901960f4a82cc69920b142be17c83d2a15b040413850ab834a13840e85007813a0b342ad869320ca160c37dd0070df542a604e8212a14f1a142e3863284430b5c11050a589621402851c21d0adf15cc2b784a89a23104c21d430385d60c0a67ac1a100da07e2670ccf519c20dcc68850a18d0e18ca84fc1030849427616985ad0b620ac2802c2ef0a42401484c4f8f86ea3e3a84dc031212942660d0807103f1425e2ef85af0811425625b83088e631dcc3985093818200cc12a83e5202a407a848c7730d9503fe0d480ff019a075424c823ca11f131c32885dca11b1ccc366c7190d991ace27586b2a117037c0a05089886e11f2843c193210b0274841c77b0d831e8436080b8a1031a2c16e507f8d2611fa7f7c0931fde0154014507d8dea1b82363c5a507d602fc072822f0dfa1b1a83dc2f508ee11d419b507980e207da37ec7bb0df941de83b84bd09723e5a83bcdf1096a37ca83ac0d507ad096e166825a85c30b24170507385ea015c05783369caf06840d18e56a0e3097c359506f80f20daa7d6c7cd0df53dfe3bb8f6f8f861b4230dc61d0c3612a20e9c1a503a5340603c836c8d6706943594cef9d860dcc7574cdb99de3dfc66d8f6e99df33bc1ba83731a0133be7d6837919dd0b9e16882e6a0db130c287506b82ca02da834c1230889336e1bb837319b5419e2ad8582a0cb156c0da8212873f11dc057839e9f9701e41b74f7d99fa3f2c1bc8f7ca0c70654170906188fe417e391877d8efe1df2170c19505c1417630c81250539416e169862720b31594340505788e60b4c3148680a0ab010c18950538b76035411e5041891641042a15051849a0fb405f80e6a09f12cc0d7504d89b2012c191504b86aa01a2824c56b0b31411e01c8096a08b1a6432b50438f2e1b92820c7950f761e0a81fc3d901c940f60ce802f036140ee28f853e8d93065c08d46a98e5e1aa436480e0a0730c1481bc543206b1cb43cbc7b10f2d40ce0ac9031807e025a817c5f9021a09ba816c1ad09f214fa3a0c7410f761ca2815c1d900d140a606080e4a04f04540878186a04b12ec01a83ed0611408e2dc8629047d40861f280c101cd407e25e8255036140762fc810d0849406e07390198dce405e3cd86c8a02b1b9c35486c901c9404e0208312a02315a42cc500f82de05b4110867504e116762b582208a8b187c22c454185ee403a132c4e103ce099402c81d4890b151424285408b2f165c334859ca01f14cc041836c818b031c0628186a01b1bf43dd87a6873f15d41cf500b85ae087a804c4770aea0e8a7f7c145029e024c0c380c5034a025c0148145029e3fba7f9c1a91fe51cee23b839e8de31bc43b9873aa00f1f343ce47358f761d02351c6a30e691d363d0874c8e8b0bcc3a246f58f761bd2386c103030d1ac6358870c8ec31aa43b0479189a20c82352c6a50f21400626290008e6f1a9439b500586be1ab437b50038e821eec3ca46ef8f7a1bba800c2f3069e0c4a3a2c4cb080a0c5a10dc2d704351ab635687448ddb1eec3764fff89a614027fec0bb1ff71dec7fcc7a10d81042e083810b00513fde07f80fd00513fd630f812d08b11ad604e80b88d6701740ea42df85920b7a2f2c55b0d2602740c9847f0eea1dec35a86b30eda1b043cf8445016e0ddc2c045df8bca12442ef49dd9fea0a1413b828313b93fd67fa8aaf04f227da7fac27b050e274a7f9c0c90b6208f2799cf3106ea3d02794cf331e8a0de47944f3386ee0dd479941ad833a06b27f8c0551fdf01640c34fed80820c5a7f5c03f01ed3fa67ee83791a0d) (q (ReplayFast.packedGroup 6 0xef480e511b815e446a8d5c08f23531aec39951a78d561bda08fc0db023d4696352872aa34700ec85b8028a343441c23e519f807a0c428cec5510b31466e6778e9ca333123c24f85e0a32f1dbc3bb519585be1b5e0a186d70e45464e87d8306a14714f485151918d3215448245171824245c28c7c127025200a28c6c103084d1d4e3b78752a3170dd475251898be21a028c3c35b230b158c1c451838b6a1a02108c56304213ff60c98ffca30314048bfc6a50dc545f60188090a2f73a841ba8eb2a2f314c410251778d421b840d850a3813a156c8515175831615848b9506ba2061dec7fc87771ede02340c5906aa2e71a2423f51718c260a7a386c4750e1945be34e859aa2db0b7c31a91558f361c7239fc73f0ef5249607880eb005117b62f68924a1c3064c87045ed8326455415f85ec88371da420d4585813205942c25125a24a16028b5c3bd213d44263499109220545a60208310a1f71bac3994a7b9ff61202535cfad0d7917b62f68924930318641ad84448bdb17b415d8a6b058229ec34b89810242063423f87771ede43ea8b3c0a5071543ee87d8142a2cb1a7455151598c521172551c19922b1047e08f81409523153c254479588ba116c1de84708bdb26045518689031e2494548808d08fe1ddc3bd8f6f1ff241aa2b0c61302420b2c344818f0eea1ddc3878f6f0f360a7c14e8141028618d4319904f00da147c2d280bf011a14fc3ca86f50dfa1e0c0fb822f0bda15843c45163820209ba895c5592255458604e915f85be44cc05b42378c4604bc11b82b0a2bb07ec805515b8f4a16028acc29705cd455e31a86d98db21f228aad0e114f5454e0928444a2a30814106514f80a2074a8a6d10908fd41ae8358142a29713840e9514989920c3a8a3c68b05bd4516096845aa28713ac19a514182461844222513f8e321f1a89ec19701e6057a88fc193013e156488f8580a27704dc314845a8b0b0a7c0f7900a8aff161432d857ea273063c23f51378d2a0b7a89ac0b922671b0c3915131832a4382897c69705bd438634b90e0a25b040408d512b813e0e22894c79f0b05449e09081429eff050c7bf847e8f4b1c943d251258f461202891d0b700d1448623f87a38efa1e8a88fc6c5017144762b5900aa23715d480551198ac6084a88bc33906820cfc6d88db3222b00f4889c05300d13b3e6b08ecea2231314187510f81721b142c1510d8ec21cba885c6110885442631a91078f361dda841d08322051be637c86dea1c3418416f50bb81da046a85bc04d009e061a856c6ab0db942a6260850e9ffb3ff488150a3816e1604362c6c50f49426e25d90e8a12b0c942135093813e02e2844cdb10976370a840c68908f941e6053821aa0c715ac10e47178e2e1e0282cc0d50b7608fa828c79b0c6d413e31984b50c693fbe01f8feea073068485d501f85d640e210fc1a5043d403e16a90aca00b0b5c8514f8f834a42da363c1a30d8d1f460d290e08f9f1a3c84442c98592418a3e6c3771f1d1f2e1bc909a8c3b187482c47c380e2401218bc2f7062d1f0616790a881ff040407f47bd859242023ddc19d21251ed617590948f63148483c47ab8d3a16620b8c171201d1e4617687908f4300cc80f477f833a413a3b9c03520a11dc601c904a84230b3c10841f9834207e20fbc1a103ed1c9e0c886b4863f0bb418f432385da0c8a12ec2cd04b906fe0cf81be837b067c0de41c1833e0702109c2cf04250d7e177835e835f06740d741ab833a06aa0fac1a103e906c60ce81b085bb0b2416e42db85920b6a182c2eb06090c06175830086130bac18443b985e20ee2190c2ed06410ede17883b68db71c9c36d47258e4e1c9238bc7270e2d1b1639386c482d31dfc0b446d78efe1b5a3a7c77f0e9d1d663bf87588e331dfc3b846c38efe1b0a005c71900151bae38c86ea8d771c6435d46ab8ee61aaa35cc7730d711e7e3d0879e8eaf1e843ab473f8f421cfa3b3c7b50ecd1da63da87688f371f0c3e0476f8f861dba3b2c7c30ec91d2e3e1874a8e231f0c38847898f9a1e22357c7cd0d5d1db63e6876c8ea31f343a8470f8f9a1c3a381c7cd0e051e363cd87aa8ed71e6c3b5470b8f361c2a3a1c7b10e851ade3d886b68e131ef438447838f761e0a350c7bb0d411d6e3dd875a8cc71f44331478b8f9e198a3c4c7cb0cc5122e3c4848a8f0f1e1c24547858f0a122a3c1c78309151b7e3c6848a8dbb1e2c24541698dba05a236dc6df02d11abe36d816880171abc00546ab8d56002a353c6a700151a86350800a8da3063c23f87770f861b4409081410f82184c31987750f9a1c3c126829ca20b010c20090fe853b0b2c14e429f85960a7a1b0c2ef06c10eee17883baa1bf0bcc86f4d85832a36122a2c4730a8942d60d290b49fdb0bcc7f6509f88ea427a85ec1a7217942e617c90b8a0e313ac8385103832641fa880c69705c142662909098a0df0bdc83750758b7641d27e5c2f71f9540961759024a07b12e481e50238352408a82ec2cb20b9340617b8d00a09b0bb4826505585e64152809c2f32025167616b859c9feb118c7fa421d85ae0872111c2d704450e8e23b83a2862b0bcc18a431385e60c4a22ac47308a90c461798310a1ff0bcc18b430f85e60c3a1b8c2f706e10dae17b836a86d30bdc1b4439d88ee0e721cdc47707350e8623b83a084db0b54136427185aa) (ReplayFast.packedGroup 6 0x2d3e16982d5238e2d9c5a78037045207749238bd30efe1ba4848873116e20fb41838341205231da5b8c2d305aa2dc491f8b5a96e300dc11481dd0efe1ba48488b7117aa0b4c16a82d700ee08145ebc49f04752f5692382d305aa2f545eb80c107c616c40738241027630de008801f012d2dc601b822903ba1dfc92382d305aa2dc491f8c7e96e308a426982d305aa03041f1823b0b3e16c45b84bd385a60b5412a823b0b6230125b8c2eb0452067c370875b0f060eec28f8521087a32447e58c6c969f089416982d5169e471c62b825516e12d3e9238c4d05e22d3c11484d303ba08940cf82d305aa0b5c11c91c70476315c05e801f16e2167c24f803307ca08143bf8bd30dc21d6c3c183bb0a3e148421e8c551f963122616c1ab184b410c29f4bbd80de0d7a5d8c5af215d08a65de8bb10451303606082d305aa491c12085b118fd2ed612881ae97630b5416b81e921552eb629086f92131022604486a097431bd40fc4229a4ce08a45d684b309622e825d6cc53097e2ed2114d26704522ef25cec4970aa92e662639230848b1cbc2d2878d0ba108a61148b99048a17b45da8c3f173a18145d64b99845209145cc8bb097730fb48724bb1987e30dc2f64b99845209146418bfd17ca2f84927833d006e131c16a82d7035e1ba4398830707b2178424c926896bf127c2ee424598ca09145d08c0d048630fc616424598ca30945cc8245187e2e72122c2d305a2091c1228bb916be1944163815b1761309616a82d7214a3094121927100a2075c24c908ea4e3310c61fc1e524dd30966328c83185230fc612924f006e06b419e86e90e620c1c1ec85df0c9e308a937c2d524db0b4414c50a598ca092c5ec502d807201e4642c15d012d14ee29d878298cf464c0d7422984522f64632c2d305aa0b5c11d8239093200640eb4c3f85a60b5461f4c5785a60b5462b923f181930fe608923f18cd08a61148bfc954b01b40474229972a2f8464180370452319490981e503b230fc121877f0dc61a948528605190908a61148be924da2a9428f8bd0954b08a45f48aa50b5240b4927c1d9242540b601b8c8305aa0b5c02881d7092e06b4374873117ca2fc419e830506f22fe49278b44954b00dc1758aa503461b7c37592130f0f07640d6422b87061e42114c03705d62a940d183730a3a08ac11486dd0dbe1e1c39886eb0f2e40b41824aa585aa0b5c267926884570dcc01b8c8303621ba43988305067a2f92114c2d305aa08ac1148aa4a4db0b4c16b926b8a66020c1025267977a0b5416b9267091a49a602881d6a2ff45fc27f5267a4822ef416a82d724ce019c0e7526780a22ef2932c0670625498e35086e1035d498624b836ca4bf0b4c16a923ea4b712bc126925aa4bb1d8439c5181896646043bf45e5824a18642f25019817e092480c525b8b4a492a644c5a90f05320e16a82d7187b13ac02e81d6986f30dc61e8c890bfe320a61ec6050c02323a61bcc37187a17f46214fcb8a4e3f2a92cc349061d495e00b8096a4ab1314882525380de1ba435c8090a4a30e342a0524f888e3f2a926c0530669492e2fe83eb0ba13fb62658feca4930d4c8884fed87fe3fb2923c2d305aa03542dd8240a48b149c2aa5243898a0d3c920c03d0625438e07290e30ba148fe2d8823aa47b01b4048523b80f2025a35bc6b70dc948e62d792378986178291ac1591fd548ce2d792318c9e178a90cc4c9243148be2fe85eca45b1954163501981ca40643bf522b89960c3a914c0332449429619e84d12149489e2d480c30771489680a81aea44706c42e892218f1a1b9a90fc62d02760b1a90ec03d06a60c4a90dc4cb243300f487f52178b4a174290ac5af2171484e16a82d7242301440e742cb8596184c3c4520f8d2a457e0c8915ea41b43ec0d6520b834e069410e51838b72460a904c6130c69356e6ad8f4d04aa37728d8c02921b646c20a1c08d0316050a903c4cb202548162eb85d90add46160529184a4071d842455201a13e47fe33386750b2947063088689031e47048b951fd868242928fdc1370c5211628e1c689238547e689982dca3ef0484309829ca3eb17dc1394fa986b63ea28f9c6970f17064c240425d8bde03ec12e47138e0a1c4a388c7110f1547c625f8306a3df441c31b51ed9b82078476f51eb8216109a8f4c79f0da9479e2f5825c9f7b04342144f758c224532670c5e90c151f3667087cd1eea0de47de40cf81a6033c0c351e5878a11b2685cfb91a160dd47c44fe99fd23e1a8f1c351233d47861aa8514a3bf0b4c0958186a3bb15d405783a0a37303ec8dc512f832a44ba496c2771259428e2d885e08a2f062c343808d2145145628a848d0a2d476604691d8a3b7027c8ecc18b22e6475e7fd80b6a3ab03ec2f781690e0e096a0e5c0ab039608828e9c0ed01ea00a28e8c3bd0849473e26385dca37715d48dd51cd843605f413951cb831e45ca8e4c6110c69408e337902304dd1d5e3ab877aa0bb089c82e51c7819208e28e2c10d084d428630990a1220e440a8e1c47d2383441c319514d8d1245328dfd0db044146f617c82f708ad46ee0578220a37317bc12d50bb80be018c7fb90bb00511d5615989ea8837106c3aa51b78262061a8dac29105ce46be3338669235d46ce36c8142a2af04843099157028546c60fe900aa12b040c84a51af838608840be8270a35b))) (q (q (ReplayFast.packedGroup 6 0x301c5fb834125562fcc25985fd0b4643a412892b3822e2f7a94bd2970e554ac62098b1488d70bbc37086e90e624a246278c59178a168c3c1409188e61ba437286b90f2e02442a1813b0c5a11aa957c47707594ab625981aca4f3056c239840324f14aae1fb9232a553134c2688b91972243745d252a7868243a2952c5b108062e62951c19520bf1a5c16e905f1b0946a68d48304a5430d4494f474388e60ffc3a1529f88ee0ea25bbc6530bc52d8e23a847709a613445b190dd16ed4a7694e85ff0bfa30e294ecc8b0c0a311294dc09f2533064c53dca7b01712f1623a847709a613445e290dd188d2f2e23a84771796437462f4c6388ea11dc5e790dd18d12f3623a847709a613445e690dd18c54a5e35284fca52b16c4949c0c9047d2cf625f8b3c970f16c45c3529188e611dc83747438ca6119a190c04b09b20c82353c6a70e862dba3afd0c90c191a8609d86a080030dcc28e875f0ec21d0c397836100021ed283dc05320f54a3e23a847700a60d24198528d8c9e11cc2018466a5171324882528986ea0c22943c4c9250b0d44920528387f648ca940c30921f62cf293fc49f07ad49f62008468a4f711cc23b80830a660dc293cc65308d549de2d8823e8d4318b423640a38cb611fa050c0a101461a8293ac47508e6471a939c037241a0c22938c18102e6100408d4211814a0842934d25d08fd499e26492408e431c8416e52638d26440c92ec7a30b051c4630c871120b944a634a82e08e4344a4390524f832a1a5c30887bd22aa18ca925c3d907b62d4c919c47508e64892918c5af079d489606583d0a38f0be483a51a78caa056c2354b5184aa06ba5a0cb5121ba2d028cac47308ee45ee2938368a2db014c19851438d1218da872c68b0c2245b2852c51d18ef12dc63b5043a2f6330281fcc951a720dd469a5029834a07b280dc05d228540561d283a08f9f17143e78fcba192182a7dec3f9061d33d614a827099070d042588c7f8c0a077c2804c49895e492a0dec04b037930fe26f83329853406c81e4c27800a0c8a611c61f08a9307e24c81d49837149c1b64c178b9e305629e84fc9823125c0e94c0d8a660dba604c38316dd2f4e0378377011d2e362338471171704b422e4b87854208fa5c1c46708d20af411f4b6f80de14745b74b7f8a3e33d25bdc25f03a92dd65ba831e96f31e445bad25d076d2dbe1bb835e96d7097c11e4763981a1d8a5b2d01520792d66081842296ab0de41824b4b8bf23ef25a1c48f091a0e34199801706d92cf601b81b08dfb2d64237c2d305a2056c63f41f3888e42e20f8c1eb023506e65f081b9172a2d3c37e8b4503e611bc01b83d905a60b445a586e92122082c59e815d058e18b45a1822916aa09640f88b6e96ab0b54168913114ad2d0e25f8b4b0dce1e346148c090baa180460f4b3d8ce60b4c33682d1170e195c163813b1686039a0f9c4bf006e2cf40f98c8316a907ce5bf8b4b03e62f625a5c4bf006e2f4c11441f3817e00dc0f94b3d87b208a45a38b3d169602fc1248c3e8dfb2d145ca8be103722d3c1058207097e00dc17583d90452067c0bf86790dfa11bc5c18b6b16ca2e2c5c6851f0b4a06c437086e90f061cc426784d906120c1c5ba837306722dec5bc8079071a0dac8e8832e97071bf423783d9170612fc01b81f103612e0e23784bf006e0f64114819f184e30a43d08c490dd2306c3988309060e0dcc6118c17182a111c8378c1f071a0cec608446f88de2dac12a8c288dfb320c37e8b55970e092461146fd897e00dc37e86e921222e1c81f8b43817e308a37ec2d505a206bc0ec829883e70f6480a41b983722f820ddc4bd0b4a06bc11786fd0dc106e65ca8b4f03e62cf45aa8b4f168e06e45a180bf049212fc01b82eb04520b4c16a82d714b62994517822d036a06bc37086eb037506e605f824916aa08a416982d505ae296c53281b9145d07ce0f98b8319230fa45fa4b83970e320c5c683e7170531b60c6919483e707cc1038bd083e72f640f98b6708de31b40f98c0498db00dc114819f0f4207c605f9014837307c40dc446f849609245c641f388de07cc5bfcc83170d07ce5bf8c6d049207ca0dcc4bf006e0bac0cf81b50372498a636c20b184d2dfe25f803706e60c2439986eb036209246418c2288df11bc25f803705d630546488b7883e712fc01b82eb03e511be7e58b6b20521b843ad8b8702ba194c237843d088e2dfc0618c6ca05312fc01b82d505a206c40d6824303b20a645b74fcb897e00dc1758c831846324612481f3836207cc3704c8385a60b440ae8c7f8ca60b1a636c5a9077507ce114819f05a60b5416b8a5b14ca28bc11681f28dbf0dcc28e8542837708a40cf82d305ae06ec0dc86df0d421464035820496ab0fa45aa4c57898e48ca3dcc7250f71310e34882dc981b1b340724b4f969e2e525b8d1a70f612d3e1128b4f097e12f462b4b4f97c22f545a78b4516ce2ff49238b7107c60fb492f8c7e96e300dc6368b71181a09540d786e92122310c09d80e898870b4c16a8c37047130365b88037181a489416982d5049e310a5b8cb71045131de18490350a7d31b616a82d103d60a62632c15d058d3156183910d0771303605e8c0c988748fc6214c53803e08e2626c0bd218931261f280c1202930fe0ed922497ab0b4c16a91c683e706ec0f9878297a706bc5b8c1db17b9) (ReplayFast.packedGroup 6 0x4944c05065859e41926cfc4bf1b3d315e1fa8c56a28f1a74173478787b21e1a67ac10119e93ef62658fbca02b15a480a47cb831a451a175c2eb0f951ec60d087b08f4306743d051ef87fa48527fac4731fe9367e01b83049a2f369468b83ed1b3d471603691b78a3e07da874c44706dd41d60ad80f6a0df031407b4d978bf247126b8c4db09ba1a02670c4c52439322626290128f9f10dc3e74c7b88c231ea12dc5eb04b5321e03b807320151d5e23f8757071531ee1de8c4098e71a4c29e8c6ba3de472a620c12d08b130ee33a86710b7a433261cc49b09261432198c05b066130d60ba816d02bd30ce2718332985f015c0c34387813e0e1a605cc0b0492095478a4c0b9b06092c6a74bf397e6092c1248d7097e7352c12a8efe97b72f6c79382551aad2f6e12582491b2d2f0e8c1823e8d9b10c43664bb7813e44d25d9cd811c0609547e6456d8ada12a25d3c09d23ae440a164c69705912d2604f85590715113e040844f06dd2cee01b9280967311cc8db48d18ab2498a3c3c3df07d60fa462c9231189d1d0e0c781408d9b1a3c67043cf84aa09345cd43a7867a43ca023c0470347132c3a1928518e5011e5e082ed090611cc23b84ef18062f8c258804701222da4946927b074e068c5ab8baf190e31e4610819d006e16a41e787830e520c141b9906f18d50f3e28c851d21d231aa0d1c3a709de011c5b4927b01222f8c2588bc11806068c5a48b53167e492c2d480c3082600dc62a41a3874e011c5b4927b1782300c9468be309620bb424192910346067401b83cf0e521ccc39586eb0d4a045c3c386cd03c230d46188c0b1882147464446cd890647f421b92210c0a100c61d41a385da2e6c5d58bb7174e068c20985a901860f6c28e8be68c07104c91343cf88e60c1c1ec927d07b631ea1dbd1a523f90e9e5e0831909de011c5b4928d24f62efc7f9825f074e0d5c33d866b08ee13bc2ca83ac874f300c1db8c7109de0e9a1dbc4ef074e11d46198605162a104c6374047808e0f3c5f184b11782300c1db8c21017e43141248bae876f2efc5f183cf1782300c258927518f22ebc06090c5049e2f0c61c40e1818202fc60e40a1817e092486240498526046a023cbe3079e2f0460184b1006a0c1c397876b0e661b34394875b0d46120c050853911a20c8c21d80050092011c30180e1031e11fc3ba8bf3076e048c59c86ae91a3028429c8bc108262fca050cbe3079e2f0460184b101b2060423a817308e6046c05082f920ea480c05e90c517b62eca050cbbf079e2f8c01a8bc1180612c418387330d9a1cbc3b587290eb61a8c06c82ed090611d42048bf30826030418f8323076e0ee446880a1009216a45e18b3b185d4886241847523fa28462188a10a40711d423991a78b5e0f5a806c0671629319e2d885dc989b093c0d74bdb84922f6a617c33f01c234443018123031e1abc3ba847e97cf480c1dc4bcd817e1694806925a979706743d0907d0f612f0e02881e504be2dec24c823b04be19fc0c28bc2978b097c5bd849917890f3e1e78bcb179a31641f58c50979b0fb41f48c8a97972f2c1e783d92462313c1f48c7897970f3c1f183df18a10f3e5e583d909220f3c01e831106a231c41ef8c6e97970f64187835118e20fac1ef8c6f246231d25c8c47508ee2e425e3c0c901ed2f065e08be6978b08ec5e1c2a1043d2f0623b847521ba2efa5b1c03900ee025a5a0c3e50ba1120e26784d309a241ec2418b6916822f04617811717852d0626784d309a241ec2418b6916c62f0c5e58b4118c6100c5e64b63a0f62f12241c4d309a2120c2678bc7255209241278bc116c62f0a617c48304864aa25e0c47508ee2f025a0c48309a2134c277809116d22d049548243256a304a5e5c48304a24aa2241c4d109a6120c5e54bc9a44206ba5e2cbc716c70794380c05116f5120e26984d1090630bc6314483a4661344269848308ea11cc3808bc924f648c41fc85af16c62f141eb834118991c06941923318ce13442698487099e4a3c5e392bb03ca01445bd825718264aa4061822f0e0242448d3803301c94a0e5e283412466319c95c84830182431293ec15908d148ce26884d307b249f4631923124662f241ed8bc4a4fb134426983dd07d62f245e692ab16d148ce1ec84d109a613bc9188bc907be02445e68fed1681319e26884d309de2f2c95e8091168248cc5e48c6707b60f745e68bc51fda318a633c4d309a22f0c27792bd255207845b4809116822f2c241847318ce2f145e6815924f9319e01b834118cd48ce95e92a916d2134c2688bc317961814241848724f64a0c9198c63178a0f6401b92a6a57b06040b980d902352f0660990dd17812f2623a84771792437462e4c2f89a2134c95e4bc388ea11dc61790dd17854af69178bca968311d423b8b40a577079485a52b9822e2da295bc03718cd4aa623a847725514a365b4928d17f54ad606481571fd5309e3518c26a56711d423b916ca4f70ff491951a78e8a2da28cac25f047543a6239847700f20dc21d3c67b0cd611dc2ca83a698070cfc19e8c5097d708f4158453987ea48c2235c53909f90246048927b08d60214106446ba32a02465fd8b69172e43a40178bff096606745f58c03234e0ddc28e806f255602441ec8401080611aa8d3c1ad03c24aca874d0e908e6469a874cbff07b2100c945802f17c6)) (q (ReplayFast.packedGroup 6 0x147c72d536d859227b29a4ca0d13de09fc4eb4b65817e2d9289bd1370f4b1e949a4536b87be3f5a6c3c3eb07ba361a856c04b2159464e59e84bf006e464a9b4c4bb1c294d9e06083e321894d9659e90fb1b3d4d8e25e8ee2a6c312dc2588e129f2712cc25c84bf1f254d7e27281d2a6bb134c9adc1dd2301422684484bd097e3a9a9acced707da34fa9abcea71d3e0fac69a53558e521cd41b045d38b46174a97dc4c10a2149a6349926893ff280421889fe964f10e497d49fd940210dc4fe44f989f613e45934f2983523ca284dc03507da426a51ac5bb14694d4e25b90769d5b4d4c9aa8ead06763a8a9aac33f06823a629a9ceab1d3e0cf476953519d3a3aa419e8ec087a3033c1e8534fa58e13d492e474382461d0a9a6c69505b92a9625f8aa4a697330c2ff8cc6a6931a542c047a38f4615fa9a3ce8f1da617fc76b51258d2644929a2c7a5226d4c3e06a840c8e2f472c38b9170a3a3474423652eb82624c3a96fd2df267d4b861e18470999b33349754fcb898e319a653c3bf25c11cfe3478fca8d9b1a3c2188ca70d990a7633e867b0a5a081439f807b030d096e12d816305393dfe0c98f7ea687171421b91c2a27f1a2c092913f24114d0688390a69eff02347bf47b98f724a0a7e3c04b037d3f0e29e92089e9b1a148ab4f499e9217f47a64f479e8e3f0c7e3533f8a46155299eca7d04f62ac2560c61115814c069808096a6771e6c3184f299e5200a299cc1ed00be075a6fdc68f0bd210c46fd5337864a365a51ac0d507a924b6142827f144d24a613b8a34922b24544948936922b24b4142827f122924b649685eca66b015c21447578d121d5a999c5c70b922532998c1931f7d492e348924aa65f00540118096a65b3dec7e283731f4d4cae0658406a653004c0108096a4af003492b5327986e08fa992c5090a9e165a991c4c70aa93ca633e867b019a3ca2990c26f03ca09ca39fc07f260d0d0e39f8342a63f28c498ec53d14594c6e27a841aa63300dc0198d62a62f138c19b53158a7a3dd2987d30f08b94c4e29e914ca62316c411e530f88b60f14238530d8a7a2b92983c52d04094b7e2469306a3d74b7c8f5530b841a0ae410252f18b624bc2460c1a7041922fe4608439086222fa984c2851569230646e842f11814c1e24785768daf063436b92eaa60b0ac416353038a560db2980c67d0cf64bfe03a8073030d4bf606882a30471015e02b8332a5f710bc50d527ba42649ea692c7a31a494be62719212a5ef08fc13952f58a563402979c409081e16bc2ee52f1a36a1032977c5c70b8a25ea976c1a7035222ac707887c84db1844091826c9883118462051cd834e06940d491cc84bb06d412e52eb831a0b72974c28525451b6624c849f0aed09b60a086d9214d0426137826d0212074a973c50b0b2d136e26d850ea5cb136c286456d8ae215b26c5cd8b07b635a2620c3c318814b8e06f808d19394b8625492df85f20bd421051b583520be42dd84a885230a448da81c302e14b761268dcea46348c439452db8b5e17821dfc3bf213d4b6632985dea0c3065434b906105061ef296bc0b1030d4b562e3868f25a923b60c788ec942f17242e38a16a5ab11e43bc87770f661e6c305865d214d4b4e58c8b130b922a224c0cb290b922a4a3a9c1250ea6260218dc0a501f60c6a968c611024618cc36c8140a59f17342f6438b8b8e1714517431b863617bc1c54fc38bfe3f0a231c4632289475e8eb847ea59b1a3c24052cb803e006405851a1821a09ca86ad1a1228531ae34785c718d5106607d84188e230b343884d1fa1aa11fa5edc68f1441106e5ed8d1f08363852605cc0b1c0a34841268dca8837093412a8dd28717106c1c552c988723f0a22ac45b08aa04c485752c78d261202692c69308f1347e5ed8d2497e72fcc68f52c589a24602828c03706110aae33e867b0cea09cc15581869e5303440c34ccda0a21c72665cf2919aa332c1b98ccc8c5f18bc3c44e3f837a38fa961c10d04e14b0601b81aea57f19a45514aa5806e2a920dec4d903794a36068928ca57b06343de476f8ede1c72552d20d1b3d1ade0178aa50d6e06b295cc25507da2cea368c6890da14ad61fb9234a5534374839821a81570ccc055821a925324a413d8918955b0a0455649db93ea09fc4ed52a780b207526fbc113030d347e6fb8d1f049a371a6ffd05904e532b66f88cad06ea37fa7dfc68f1f7d383e09b82b09bdb37b4707528f80ba074a7e5c5c71f961202946c2a3047d4a26113825aa5071a142e3860a9b3b09346ce5281a06a1ed293ec575075549ee08984268e7f1cfc240524b832a3efa919c2b7047d48561c785412429417e0ca843920bd48c637a87b0a44315d41d6521d819e0f5a7dfc4391bf71d7c2404cf5838633d26f6cded06e637ea6f4c34d00a630fa653d0c9090132966538de906ee3292653c37906e6329a68acf971f7e0dd468a52158aee41e41b64bb9849a2ee2909c0530665480e09380d69fdf06947f74c2d897230b2614c02f18512d960178b64975b0bbc5d651b1a41646c280fc4b7203d06ee12581ba8f9f1a143e750a586e6429280cc033203145860c891609f1f484c7c746c7849a1b1a5d3c193174d2cee25f8b3aa3fb00bc0d64c4d806631328c3c03125110e9e25883a6979b09345e64c8389a6320a36fc4b70dbd26060529186824b) (ReplayFast.packedGroup 6 0x372c1b7836d168610f41c18d1a81130304178802d033a09543d08c2901121b825bac5a90616131426584ab091a0f64016837728162dd47828f031b923c249eccf0b0b4617f412a922296eb006405e80d906de0db421e93d90706041c19a8d1b281a3c747908f271dfe0cfc268841316e9346e6e98dcf1b8e373468d833f09a2104c18fc31f0eb9503612a87a10dc21b9c371875b0f1a1a949ed8f1b1e2e3bdc2fe833f09a21752a05c3f3078a0dbc78354099e1643a479254079ba243a46e4503d868a3bea60acf111e0243a478645a981b2467ca0385a8863f1cdc18f45a9867233848f1803d06923c446e58f131e1e3bd42d484b909a2302c78a903d0bfa1b9c371878d0d4a175660a85d4a80f478c01e8f111e1e16a41f58f14a80b070c1105133a26602d231bc5c70c6d465e0c7907f232e110a9e7c48f279d425e84b85dca8070ffc96c522d82b648b2a00c44723dd4ffe24c84910a25462623a9188a7fb460c12053fb89221552871c40f21d210323b2c5a30182438a2d4c3ff02c3132c87f40bb807616a205ac0b502c202ea1f8c47d07e21d943bb4c6d8d16048c636444588fe465c22253a586e63a82126c24d1b853f0e3438fc2a4bb123424c85e28f471e8c8814a6b851244023e0c1b5013a156c3e08a6b017141b6338867b0cd235c483649818d2649749cd489da74a4b3c4c0422f9142227401440c3818608ba9fcc67526be09c29fbc52706dd4fd63378428a7e705f408d44a389462302779cd1d1de609246b5536989624da29f8c0cb08494fbe26093eb0aa94fb625884bb1fc14fae24b848f0a1d4fa624d84930a1d4f9e24e84950a1d128e25184950aa94f9625084930aa94e2e0d3938aa7c7407435953e19b2e3e9c9474fd3871a37a2612c4b9184a4b0a27fc4d309fd362e6c58d8f1f120f8c7e94d8b9b160fa41ef8f848637158c18d53df8a3e150a856c19f21594f761aa83a8979312f45e485d2a1ab19ec33593a30b29375634490d49a37346c6ea8dcd01820f949edc5a307754f6609880d684b709ec11386130d0a171c12d87bf0c651c0e34e859484b71c0c387825aa7af063c8e153d5a19a166a9e9c4df065d4f4601d80f6a79704d49e553b780724eda9e7c49f0bc54f3603e836ca36704b40cb815ea2ab46cc3194c43a2aa310a9dfc2f7098e4efa9e5c13100514f261df84a8a5cb15a497253c789be49328acc61f08b9189609b91588c43188431284a8a78b15a439d431580860c529e1c08106dd17c626e85f109514f0605e9228862f0fcc01e8316a477010491d53bf8a4e12a23c9c76b0f252ed60f08bb4a77b05649dc53bb87ee07ca9dcc03924751d8e0198762a76f01e401453b58ed61ce29d9c07300f21cea9d8c1eb00d131360f08c4c8b53032c014422f8b5208ba37cc1a10df12a462a48a90981b020c6064ff180ba4ec20ebcff103ad347668e825504963522675ccdf19d60cf468453b189d60cca9d7c41b067e2fca6e2c5f5084d347668e824d1b894eb624b848f0a254b4e8c1823a95074b4c9678a830b8e2c42911c4bd24454b3e2e292cea74315049d0836ca7573b6c759837719814ea62db85b30d014e9e2f886810b6e10a29d2cb231516171c59053a389920c4a9d0c0a720154e7e27081d4a73b057482345ab8b5a16ac340511986823b5a052c0a5223116062ac8580a3f306448fc4dff8bf237fa8fcd1f901714e6e349878aa0cb0d941d146fb89ee1a3404e90670df641929ccc34b2225181e346878b0ef21dec3d9879f0c0e19842c1539787f243fa1e6c3cd08b9387e70f8b27964e07840ef8d9a81d31564074538f89ce1a0250bca17271d4e562648314a72703c407582d721b6061c0948924a723482c01490db00a208829c7c5ed142a1734512538d89ea27329c5c1a504454d66009801b00d14d5e0c89136a34f103c8d3840885bf064416f471f8e3e4d649ab40578932015a9c4cea11dba0fb46a0538780d2013402983a09c3f3a4c70f8daea70b3b2c75183e31a853b267508ec907c635029c1c04306210da62978368a70319c43328594a69f1a349a74dff821a365c80e8fa71bfd4dfe33886650b314df60808272a2b71414284861a808f011c5ff40e98d2a456c17040e3807a01a2001c0e90006038a288c4df069a14429bdc21726bd4dbe1f69192a6c33a8c66183751d694d4e25f9360a69314dc9a951678ac6459a961c4b923f931063108c4088c7187c23143bf8be20efa947c5f925853e9e275928e9ef703043654e879d263a1419e8e86962b3dec7d3842b162909f69a4827d15734dbc572427d84fa0a2455c536f85022aa2593ce2d03b636fa55ad36f156a0a041448aa693ff2c9c4ff4ab5956a09f456b4c33872630ca70fc1dd1c3d38f674a8e8506f232da667cf4b199e0de47954301a06a0c02683cf871a0e0dd47da4da183be07846d04de79c7a07746f34e399c723d640ee8de0a6f34d1c30086051dc14dde0ee8e2e9f4f10dc7bdcb1108622c3a38fd3570de70f9c1f48d4683c7078c379871e99f733ec7d383751ef54dd66dd8ed303ba38a29b9ced91dba3b4473e8bcd1a814d7e028935e996732cc65781dd1a25439e25d803507da439c2ea4cb19986077465853719b6e3b040ee8e2489cb13940e846f98a421be43d851218d2644842c0536f93da280413f89d48f4b1e949a64e5b8a3a)))) (q (q (ReplayFast.packedGroup 6 0x64c79a88a51142027c7fa8815011a22e434791d6814704944568f1d0fde064c79a88a51142027c011801505ee0be405182ff06fa0dec32d8689071222f43a88ff508be1dd404b88a708f60f6c678437b8fde3cd4452809f0326475c17fcf35114a1fbc04f88a103263c740518125115a3e4c3ea82f305ee0be4042808d102a118c2308b8b117a229c30786650d1211fc3ba87770ea21e6c1c3838909aa157417f85372012336a17fc57905d20bdc17c837b0c620bf417f83e10b8a17043c18fb31f4a1e3c2c784fd1f61028e3a4874d0ea21dec0518388824b3cd445288a10fde064c04f903d08fe04943ba503d8d1e22e2092cf35114a0d6c3a8876d0712049432f887f20d20ae440a5009a7ba43aa78ecf35114a2284011801505ee400404b8f1d115a0d6c75948a988623c8c454500185e60bdc8214fe3887222e27e2c08d23ad3e4e45087ef1e6a229445882f305ee0eb4349911f0a6e466a7bdc439269d3cf62f385e9231a22a279ac57505ea0bdc05783a29e5b0bd417b856907453c9e7e88f8707c23f7a791c2f505f22d6278fc56907353c7609691bc9e3302bc8044f17a2d24e0c0af4f158a7a4482656c19723bd32966528cac9e2700e48894f0f83321a7414982e693fb27f421c843514293c3621c843515e13c2e80d91bb22d904e6008800f029a04e2782c2090f993c0e8e884709e0310e49744eff89ce17e492649578526432a1a1c69309ea10e41a1495592ae258c12d895493c7278c12d8a029dfb063c68f4ef7831e453268ec56925f1173e68e85ce9deb148c29286809de701d404b4e57a5fe4b5a5cec48d1739371e25f8dc69aa73644691824b1aa5390e33382e688d70e7c2354dcfa3764c0c6e74b5f891e2d7a6f8c0d52039374e1b98f3c9b9f150410e4dcd80ce3e9a6e5c24f07d22fca6e4cf9326a637c42568dee9b8f00dc90683069b53065c9c9811a9b3305bc08d4d8fa37615026acc4370856286a6abcf2d07ba3cd26aacd551b1e0f9c6cc4d5587d20fb47f14d5185d600c48d54d4f8bfa390a6a5c47108da111c2064d1ba3ca11c263fd2eb08d916a624f85a886530bd419493c8985310c456f4c1786e63f1260ac6670cea166a608c3df1ef52fce25f92b697cf3af476085fd1d892de62b4931696eb3b1475e83e71d392d0e09191968f4f0a0452b478583264b323b0c69921d51d7608092a68e7343c400147378bf24682389c35100d1175674182491a8d173e7798df28b5307fc802453b844e417438991b88917134c63f446ba7c64372022c379008a39d21a7c36f063a30421a3c52f089a0dba18fc38d1fe10c76606911b06d50c3603e839106d507ce2268368808b01140f9830d233e0c746708d56863b415420084c51e450c360f9831d008a467c18f830d08020cfc78f431f895a35541ff83f31ab2354c6a8833f00110c362568745270610041fd8f251e3e002478c41f3863a01141bb833906a23c446a78f01220a10043a292550956124478a8f1303e63c3478780098826134417685fd07ba168c1868009000a0c8c39c86a30e6e1e343c7878508d6173a18ec04506ee0c7c1a88377008a0c7418fc31f068e0224788822b1a9d0d1e6a5822b1df50c7e7838d4d045710049c1408996860e34189800d001e4984199404586ee0114007808904560c7c18984c51dfa3c4c5a18f08863f0c7c78983471de90c7e1a783451df908ae11583510456022418ec3491de908ae1bb85a9008a003c044831d07b200b406c83130996122c1158b431e2a3c3c6e58c0b063d08ae1ec822b1df2371c5f9831e891700b478293d91b910c7e2fe85a324450c7618e8313063e0fcc77b8f0d16863c0a18fd4071e210c7618e83f3207a3c4218ecef7068a3c32044c08906390c362d184d1096a104c2fe83b90eba1d6c35287a7182d02262ea85a9061a0fcc022800f07b2067412a87a101121b84373878d063e1eec5ba431f85da134419f853b1e2d0c762ea84b50b520c341f982ed008a0f641bb8dcd1b9e372406085a30826020c1dc8da90ec233840d0851f091613446e940898baa16a418683f305da011400783d9033a09543d086e10dce1b8c3ad878d0d4a0c7c5ba80c10b46022429d831d07712dd678690011e350c7e25a82ed09a214ec18f8f168a7712d42d1853b0ba517562d4830d07fe3a0a186c5d51e4a132c18645d58b520f6425a830d098a374479182550f42134437386e30f1a1a9478f833f063f17f42ea422b9df60ffc77f4045808a123c28c85a907b20ddc18683ff07e60c7c7808f0f1e1a3c546709241069214cc17880c1096a168c7898ef51cae08aa18fc045091e4a12115c41309a22f9a022c377008a08ac9428c1484570114115830da50a3c42115c0c1008a16a41ec837707fe08ac94283391e023c3c78a8ce106920dbc1b68f131dea10f41c184d108260c7c9ed422ba48201162d483d905e60ddc24a84cb098a0c341858b75005201141158f0b1e2a3c9ca04836f06da2d0c78e843d07063bfc79080c1067e104c5bc422b85e616a4186849516ea00a4022830b098a0ddc6148c151a361e8437086a328160fcc7838f231e3e501c1b6833f0455502e18584c51e063c6c1b68b4307063bdc78b833f0f21501e7838b431df5346ea038dcc98530bcc2d4830d092a2dd401480450616131426583d901b20ddc1d980891b92) (q (ReplayFast.packedGroup 6 0x3e2000c00105e60bdc1c384fd265e11ec2ae82f905e6103408b8115080e124c25082f70caa15542c882e708fb11f4163455d85e60bdc67d44fd8002008c00a809705e60bdc683847b0caa11c21c3c001094a0bcc17b8387265e341c5cc847a88fb1894236438785f20bcc000838708fa102223dcd0b08f63dcc1bb8cde88fb129424986530bb90e1e01182f3002a0bdc20180971a0d00066dd84a5004e0bcc17c885909fa205c1c385bf0aba0f642af840901b2000408b88cb05820aec32880f9047e11f22afc5bf102e0bdc17c8653119611b49eb86250c2622022aec81710b212940138493002a230c07b85e301be194c6c6438789fa216417982f9070e157408b840c8abb009c00a88c301ee08ba27ec2c511960ae44408613057e03e40ca84fd0b7e470a27ec2bf01f221641c38275254511f6179847d1e5e090c778447d954a367c141872d09fa3d543cb86de8003063c17982f705f21a249eb8dd51f0e3f447da92d108fa169c00083bb0eee3dbc08f4387894a009c17982f70aba09441218f211f763e2c11f8d9f05360a8439483871cdd1576252802705e60bdc2af8f2f047e367c14d82a10e521bd42ae455f9dd2092c7ab455d9e7e426472e44fd85ee3cfc08b8d7688f70dcc23d44d59bf20dd4654447b86f233ca231c51d06e614fa1c3c6f521310bf6206865308110ba625f81ac857b3a7c1b98eb084db13647e3407180e214849aa422f85e60be46b08f8b1b220f8c7ea40f985d208bc45887ef0146211407c8ba70fde09b445e82f9057a22b47fa82fc857b1fbc1c3843d0146211411788b10fde09b445e88a108d2179415e887e870f09b445e846505fb2284046881481f31fbc0c980a3108a08bc458855b01f214dc89288a9117108be013801d00460054117826d117a028c42287ef013a0e1c0c98463114a3cb407d83a502ee22647f1847b0ef63fe426a82fd114e119440a808d0165135617b82f922b10bf613688bd05fa194c1ec8469094a009c179815b1706173c42a446385d209b445e80a3108a118c4568753057621fa231c26d117a1544051802309420bdc17c862522a10e1e80082e984da22f40118015058a025a136c6890fde064c23f877b1ff2028c35a8844824b056c20640fb85ea0bdc78f40f985e60bdc3e688a08147028c09280f901f60afc13642b78326420a136c26d1e6a20342528257004e08f400e849b056e0754404827905d2387c7458355075d0ba64108809101a208c9f482e909ee194c1c2c11708350ba6413880910422034252849310464fa42ee84f70b8e3b8215bc297101a0adc17c819905ce199c411827b25aa10c484f881a84db095c13682bf22ca2022136c2bf003a126c0ec81d50b3a20340b7914704ea05f4411826d25aa0ade160882684db0bd417c84310846206a116c68d045903ee07c80fb014508b604f855909ee443a07dc2bf01f505a613381d48283064c89040fb894a009c40782b3047e047207cc0a3056e0acc1368f3501f2027c467888501f6216c12d88cc81f30acc13680f901f7062c2528027047e03ec08e887910f6213443786850b8e184c8aa808d10e504760cc82930202390c13740fb804e0bdc17c811d02460484445886f08ba0a4c080902281f33cd4159801d09360bdc17c8257059a03e408e81230242222c44a888508ba183c332867110a2224455186850bd6429c13d85c703aa1f143df821d0f661e2410486090ab213bc875888e81f30acc0c580f90f02050407d91cb070d050625284930bba0b3435781690d9e1c1c38a822d10a2422c0a0888701b2430a116c22d10da239413d9288845b1f241668f35041e0ba4309912722e247dc113822d10b617b434285eb2412413c331855f207103e616682b303161b6c07c80fb070e0e14430888904b623721c3cf2311bd0e1617a82f908450b0e09d846c856f0b04051426d84da1f6c15b82b30fd61b443f242b78582201a136c26d10060b0c15a8463100d09b640187e505ea0be45a587f70bd210c434782910fbe0a1c78787ff09ee1d7c23c4125814604941c38f0f0fce09b440185eb0d1e3cd43fa84a5004e0bd417b83890ff648cc15b87e50fd6089c3888efb070a3c1a136c80710061294013849305ee0be42318625056a1fec3ed87e5047a17740c785c704da38441248f2488c71f9c3f5825b0fc90e1e1c3846300ce4fa2231c803070e1ffc23184f700ce1f7a231c80308c63c8c3fb446388623f6a1c3cf35100630e43ff87f309ea0ebc964412581460afc0518023002a025c09242ff9c2237441238de0859739f476e824b1b7904961658f35070e04941c48551075a0bfc0468cfc87130bdc17c8c22824b14dc9f282b304120e2488e882702ee46f409243898316118c44a8f750712222c08e91bc88c704841c4cf7f0d1e1a244724387859614dc40b82c111960acc440837d8c263bda165c2f305ee1f3440b82b30582220416588ca86f7472c368856085ff0bdc40c88171f522072165c6d110b1049640e81931ee9028e3f78f35114a2284252849305e60bd417b82f903263c7409288ad0c4a21fc05182ff117a1a24309847f0eee3dbc3cd82cb070a22e41bd881508c2229c2ed85c50c620dcc7b6437b811a449a165c7ef03260bfc45e868908fe1dd417c82f7024a22b4312887f059622e417a8f3c85ff0be409288ad0fde) (ReplayFast.packedGroup 6 0x48d8485580022492428c00123a515be000856e909b00048d1484b800242ea3e8c0010fa1212600090cc908f0004802484580023fba30dc0010c35210e0008ff6821700040854029800200a2254c001095121062db844907ad20f63578027034a387c6e1937507d620f2357c6af107520f608b8d189077069470f883b022e20f241dc1a51c3e045c69446af834a4dd4013822703521abc0da883b035236fc6d68bcd1b8520ee01981dd1cfe1b1c77046af835206946cd8e2d1c3a38c401985fd0d5d20be06c8027035220bc20d81dd049b09346d6402790761944013483f85820a62013c021034e004c1628026907b34640ee8d429077125425385dc906300cc357c5a50d5d20be0d481a5105636941248e34905706a40d282551b39209e21890be904719c42cd40c382f2030a410ca831b850bce34582f2900f124440345a78ab6169a0bdc5eb02f51c4e01e8712903b19f4836481b89662ed240cc42f06351efe09787be85d300dc17448178ad6501240ac4bf26d1203e2598c4c879b06449a6413182620f32044c34501112036000820f044e436a404c68b1999201e24c92f0900709d49bc41a183422eb23ffc2cd23a91fee1f5936a8fef446c95447f58c1e184430992ec8fcf04b4230913c8fc300c491e47d5810a1f82113c2270faa1f9c3fb83ac844f1fd43ea81a9034a069c905821b0cea19c40bb91cd05621fec418882f044e20aa3fdc7d52262482c33a91cd0cd21fec55188708ff71f5490581a5034e44c43fd81a90ce2086c0bb82b110fa214c113c2271ced1fee95f920a8fef06940d390628feb1f540d281a720c606940ec93e726e11fce0908f7e8fdf38ec7af81dd1bc912960c884a48fd7184c1ad91528943064425047e7815e15d49c547e58696109a3f0c53711811f7e2a8932911811f563ea884321c21f823eac1a9034a1f544ab883e8fb74f9c70f47d5908e0acc420883d04b60b044254631826e18c23e4c69123f1106620c91f28f7f08c4158475f8aea4c0a3a6c905086224023a4c4e103d242d23a0c07920611c861ff90de8e2b16242c885aa8e2310dc5084709a0361c1e77f900e8dff15ac9fc46ef89a612cc0ee85008db712fc2588dbe8d5300d435446d383ba4062367c03501821aa635483068d831a5c8fc46af8496488a331c3e707ba3e0a318c1a9034e18a415845ef831e3f1222bc45d08ae187c23845db800205f405480ad0176046a2e2ccbb1d360de475b455d8d2a1c82252cbb72699124e25d830684f317bc13c44798e121b8a20ccffb0e4d0e263478478870f3ccc66942f99db64e9475942f3a412441c6c242819a2a33dc7bc837719c909e61da841884bb09fc82f417b89f60a0499840fb8ad2165207cce43201d009e04b820c8003009c00040a3a6761dda013cf23070e05ec07d84a509260bcc17c842b0862236445f8823080e102406c85ed0bba0e2447087431ede1c7401391010506019c41d40278da61c1407c869b154603e40518849094a009c41d90d904ba21e40808293246609aa12ec27904b90e1e0bd881b0b8a234c0c782f901f60bcc20480d9080e129424988dd0bba1a3c1c488db0246347a0bdc38702f6176a250c559226d0e1e07d82f305f20e1a17bce851d120dcc74a40fb85ee4cbc07d42f782ba03ea17acd5707ce0f6c7a942c382ea046a0bdc42b0862236207dc17b082222fc0bd855d05ee124c25080fb0caa155207dc17b086210ac2ae82f305ea03ec1ab83a50c62063c46c88cd1006027c04691d705861a241ad88e508be238232dc1651efd18c60bd855d05ee10c4215853711b2200c411819308ca11844728f7511c103ee0bd84310856157417b85370b1e236407d8803119a18c4046882308ca118415f88e511c20ae407c913f112118c617a82f919f2104c67445e5841a0acc10245a78d2a160a2aec17b0862231a17bc2f305ea0be42d3863105ee0ddc2ae8cdc8b4f0bd417c85e50b4e0dd4682841319d915762098cd885ef0bcc17a82f705f21572318c37906e60b0a2f2c2f305ea0be47c284131ed50b0e17a82f705f2339c2098cf082f73c8c2ed84a50926179446e82c31036056c0bd42c391be1a1417b82f90586189444488c502423dfc3fb45e585e60be4329846508be103440d88db01b2063c0918d1f0d1e23722edc8d30b8b10dc46e45c18ef6027c36045a785ea0bdc17c8fb308263e6a2aecf7108263d9224dc08d174d08be0378375005e12fc290830917421ca20bdc5dd2185030e0bd8680804712fc960401d84b2030c37f86ef04d900563a08b6e8003008c00a80011da2171400e85c1045e3214668422f80460bcc00a82f503d63214675401d8b8a157400083390926126c17a801d1bbe169c0f58512803b00042ae85db067a171419c801d002a0bdc1178fb727623cfa117c0010672007400a902b0aba12fc01884a509260ba43748731230e0f642f281170bc208ba2f2c5c51d1d176e2ae85c500020ce42528027003a005417a82f91f3a37d479b8069022e076414a81eb1ada08f47d083e320323be22e2c00105e60bd475680010aba129401382f51b763aac25f80370b8207640f481ad1c521b8402584d90dda06fc12b8259047a39ea2e0c339003a005403445a79bea0cf4704455f833a00bc03791768abb0bcc74f44fd897e49ca1c3c0f30811000600082bf217e))) (q (q (ReplayFast.packedGroup 6 0x60623a8d590e3905ce13a818102e6046c3f482750cd605cc17387930fba00ec33b8283050e03243ef80f301b211cc23b899315d62bec0c787430daa3fe484989368fbf41d45fd46778fda1e4c5fd87df1776056c33b8b9125562eac3ee80c908ea1f8c209860127a2286c2008ba3067640323efc7ed0f261f740648bfb255619dc13a866b08ea05cc1288c81179e318c0ad87e308264f441ec840118b212fc01b833b060e1cbc3b5843b253a0a145ff81e905ce27ca3eec7dd0fbe30aa3f6c275030205cc3f4811a8cef19dc13a818102e6046a3c9c7931776094c5b04793849e09445c746778fd21f8c3f487dd17f64aac33b879317562eec5cd83dd0c0203240ad87ed00762e8c20080f68fdb11dc6f48ba506761f4c9da8d108f270944603467784ea19dc0c081b304e21fa43ee8bfb255603645ff80910c0a1fb41288b5d190230ac0ac80c91fd608f41ec92710932316483d834119061e4c63447ed97fe181406c809117f64aac13a8677030206cc1388bab17762cfc5cd83dd02b203247f5823d24e212645d1907b0682320c5d287938f2634423f4d27917f51f8e6458251175d1f7e1288b9a8fbb091c1218bba8fab12fc12787d48fb7303c1248b728fb3300c23a847722da311a3ebc0350e711f4e209904c8ac711cc23a8563238e170c5c045a58b4616943e98baa8fab414487d80228fa749d45cd47cba566317a3dccbff03ba2e5a3abc023097e43ec828471d88ea1c4450a471981222d4a35fc03326b51ad60ca84310bd21ee2357cc1d0826304a31ac01700d118c621892a28b97092c5cf45c3990209545d54563879e2e3c5b0824b16d90f3e1e78c2b04922eea251c35518951256992884911021664282886e870b1a648ce435d80fe04646fb40dd85a21a749d440db9f4e365a038c0a9015a2142013c37300e2367a010c4c318cd004e00987e300260084435802710ce0b0442982c51016037442b4027858a1f7a010c021044e027400988572262476442982bf101500863f1801380424d6401380db00260e941ae402180ce004c8b28021044e0e1445a8801013a1b021c2c01322ca0e143f68f010fe10e1600991650042089c0c9868f070a10e48428480870b089c04e91f9112d008600981a9034a09d48b290cb070a00841428870870b095c13d80208343328c66b824b1991037634a8227011a4582010c87704ee22d2009c02700261ff4400802101ba1f749f381a081bb008400987fd1002009c0d480dd00ce045c98d87f081bb07ac010c013092a1274010902900ce1432010c1a50fb61f72009c1a9034a0084009887721960a5441c93e7105e20ea009c013004e06a40d280dd0e6e432c14a93e7070a06a4357883d022e17242ea43859066209c41a41a1835213dc1c240dd8026009c06e40218342004e00982c10945004e0108013057e025a1aec1a91cee3b141258db68343009c12b80dd8342019c06e41a1853227742b140dd804e068406e849d092a1434113809d004e083c0d4933904ea045c20d86c106b9037611385c3036a21c406e88748b8720cc06e8836834306a40d281a08ac706a426bce971b5e092c739435d916a225c27a88ae816f064c05b42118d26160a0d0ce1d1b36092c71840db81b60684108880522620b043f642cf877a108a108c21122621fb415f87d90c6a1f8c36887e88423036c0d0c2270337027415b4143813a44d206ec227013a156c06e411f9a8e34c41258d1881bb4d5c3ea920e81b71f2c0a180dd044e02740c9835d2262036c16082b3109e220c449856323961d5c3ba87771f5a1d447b79185023e476c052808701161f4c113819b00961aac37b90990421036e0c98227013a0b3c3eb88a310fa158c31882bb115622ec0d0812323961a243fa80db1ee90d7640882b32262204a06dc75723821dd44488efd0a3a1e242e580da81bb050c3e587d90c6a1fa206dc5c310560d7406e80db09ae42b231ac6310ff2048c15982bb0fda20143f18697059247041298efc82871f2c0a187d910c6207a0a1c7cb0042004c38e82c10e3214dc35a86bf1ff23dbc3cd877b0286209430986890c69050e09091cb0286232235ac1930d6a089a38ec29b0f960b1c3e587df0e39218e16087e30da220123e5c2bf0f96207e89887ec8f971f2c40f82c51175207e40f82268f97089c3e5881f917244ba3e5c8a30d121d660c985c108fd1c7638e881f22620afc457471d8e3a238c1609131115d1c7689888af0566219c368888c8e37023465e4719812e23020d0c2270ac6202c0c5886b059e0b1c429829b0c621a2c3e588630e461c6c38e861121ca1c643ac8fad0f121e6c31984b52282459c10884d70b42068216fc2df11731c8c3618726916309442f640ef878a03bc20448ad80b630ba454c6932271229e43d815e914b099c2fd48a1815a00a244cc193268522561588187042a43da3b7c12322161dbc95e48918246063c222488f87fa48e21ddc0c107750c6e5148a6d14e2295c18d8a748f7b1a1c29e91c889c7138c9c747b9850a1ee43de488b85060b22000c0011b51222600091be8b5300042d440bb800202ea443c001276d188600086208be300042f8488580024f2a440c00127a921fe000939090f700048c748798002456a439c001272521be0008a9090db0004794456d800215b2430c0011875216e000920490b3) (ReplayFast.packedGroup 6 0x12a2326c64d079d17de2fb85f3095122ee31e83ce917335547c448b59bae378c19e8dd8915f414c5ac48ada3760ea2455caa704f62b5a451c07b0161225e336867d0b2905a62748168912b06cc11485a504d21e1c254445788ae11a243fc01910fd224e0a9814b030d223642b8d209107190c2d5487d87460eb243bc1e5229d21d608c81130d01195e08c8113030d0d7603d835c888721ec0c34415819200a20b1c7790eea1da43b68415082e19740b184428bab048c3089154849b1754126461b8c36195a439c24f04a6370a438c24f1b6d21ae42186c890cf24ac49f827f125d218e33386750b3116a62d484a890af093c1298e0490a70a9c106445b8ce6116a2eac2550ba9213e25e803316a121368fd926a908b17842f6483d810201f430e483b8b4a08f241cc1e305b920de310845a906b36ec69f82491cf520ce82c913b238d178621c85e083030604205482f826600a22afcd5304aa092479042ed85da012c2af482b826604bc014480b807e043c08a86811016025c0a28538904f13049224105820a035a412d01b20e6373240fc2d50202061a409c0a9075d204615090589017004c340803f10aa025a402c9db05122ab2400c10302351ff625f90508ff3203411147f580b201540c347f181aa16ec5b547ed895e3ffa050c4bf01411fa601e84cb272d1dce25d90f289270fb43b9908d09251f8e20192348fbf02bc80a452f80fe061a1b6c25526dd0dae1b6836b0a5e11623eec217260d1f6e4ee89bb0bda09fc4df4047808e225206ec04701b91f6602388ac89c7011c271435d808e0d7238ac0470e291f2e02392d28f73011c72b4787808e3bd23a1c0471959000602380008e73011c9fe43d1808e0f4238ec047274d1c660238bc28e03011c4394681808e4bfa33fc047275116ae02385aa83af011c0eb467b808e448a335c04720dd187602390268b87011c6b845a5808e460a067c047019d158e023884c8a73011c85b44a3808e1872241c047216511de0238f8e88eb011c4224473808e416a062c04701890f3e0238680830f011c0c343a79ab228520c0c04727524872070c047115a0cca048c4990b6609cc990914e808f011c04883390301024602384a301c20e9c638835517fe12c41e78c7926ce2fec5c2809116ae2ebc0ac8472879f011c5fd92ab170a128c5fd853924ea322c0c28c20874f011c0c0d29f18e1011e02383cf074e06042098c6f074e128c19d8bfb0a724aac93a8c75183206145be4047874e128c19d8bfb0cf619ac5ff804725562da423b8475255e15442ca447797f6011c9558b6909462ffc25883a70676158a023c04709462ffc25883a70302104c19d82fb01c22fec5d5803708e604ec0ac8b690f0e1ce2239c4a301c22fec239846907b2464a023c3a70302104c5fd804716d202449558b52808f128c1d3833b0302104c38c804717fe038423b8bbb0bfa169223bc4a3074e0cec0709192808f2ffc5fd8539008e11dc5d5447589460bec3c38035096203845fd847308da04ec39c43a7894611d45ff83411782120c1d384771749120e23a8bff1782128c1a092b306961c045d48477894603840ee8bf288eb11dc6f48c5b079f11dc9ee43a789460bec5fd83cf07b6170a0c0c71d0cfe0604251833b01c211d454283550e8506065ff83a716d2024408b84830c0a0602241cc3125222d321d3c4a30962120c19d82fb01c21e1c1d390c5184e1ca23c9c05103d2452a3a1c4a301c21c048c98ba88e3b038423a847715291c6625182fb17f60f3c1ed87870a721c62380c4a305f62fec1e783db0a7231ba33fc67f01c211d4546467f81c211d4239835b1539167e01e84c924c9128e2518ce10b3e03845ff867f254248bc63a467f89464a8463844a398a2038425184390bd9128e25180e108ea06042f0c4311509128e251859f18b203849178bfe8b9710bc59745a58b4a426a2e1c53918b9158e0708bfb26ce31bc29c927518ea061460c43df88622a5a1e7cbfb0f0e0f3c62c8b8f07b64aac64043cf8f0e2fec1f383dd16e64aac62741a3886217b20c2c4bb1771060607085ec82e712642f040e182e6045c5b4856301c211dc06c85c3079e06046f48ce1081a06142098c6904aa2e920c2c0e10ac6170c1ef847503462c3c1aa8184834711d421c8b2e830b03840d1418181c20f3c06c8563030206145ff8475081a1d0c0338b14830b00f4070847700ce43541d781a2830303840c283cf01b2158c23a818113fe10341a88bee879f03846458255175d068e63a82551751061607083cf02e619fc0c281d90f722efc0288bc481c32fec29c86530e02038438e81a30b9600845ff804717562ebc5d183e3006a12c418387290d461f4c5d2907b091a319a2e5c5cb01c22e6a38ec0e117f6194c2e5871d07fe132c2f185b117351c760708bfb0ca6172c38e874317fe00845cd474386720d043ec471d81c22eba357c37915490386070859f83462f8a070c0e117fe0bec2cf833918060d043e5459f97ee0bec070804717fe077438087871b8d0386380803317f6194c93c81730a72172c23b84c325b20084a0185dd07b2307461087db01c2167c25f81eb1bd24ffc357833918a91c065fd927916d11b561ed8dc68cef079c27087008ac72fec1d985392556158a0b9c17317bd172e2e58249172d172e5b48bfb24f205cc08b85cb1889)) (q (ReplayFast.packedGroup 6 0x171664985c499e33a3c7428ced87d234ca675cdaf1a6609247394ce9a54629ca631cc63006a00c464a4ce796be4c8a439c8731a32337e1288d4690e321c469d4cdd8ade4fe2126c24d1b7d336e74e8db71d8a0db469d4cd983ba38c266bc1fb058d33461a08ec0873b0324987429d873a0e6c8ee816f02fa0a72666c40f199328542064cc5978608fa65dcd3b04aa3b1265ac1dd1a52092470e424d9a8609547704245a112091408fc24d023d32c665e8eaf06ee3b0a5fbc03717ed32b61c69261242532ae47288c491b30b5446c4c939926462c6624c9386e6324a651d0af1d9d325e9818347079d324e1bb8cb8989f3a7c65f83791da907fe0ff8c4e98bf00dc62f4c8ba3ba15025c2c03117092fde0178033192d09165fb8b3b0612370c1228dac906334ec6db8ec51cee0fac4184c85a6ee3702640c7490d660d5a63ccedd1da20f9c7504c759a820fac76e4c719c563b640ee8dbc98ab31547514c6f9fb63e1c19e8f9e98d3200c9a38e930bfa3a5a631ccb9005a34d262fc031193d31764fd8b0b09ee2c220e5c1cb10b1316e4d284f7134d31666db93651d39315671081dd1b6131465908a0509ee2c7a627c1cd0951313674293651b5d312e24f93fa8fef3e9c27587f68603147418043d387b20f4a623cd431b7e092473f4c4584be16942764bab97560dd465544d5a326135261dcea71d720dd46634bab9eee37f45d59192904b12c44124bab9bfa3c241248d7a904b4a5c18346cf82024bda1f1c3e30d9d176e0b785da80130cfc0044701832e1c0223bc66708ed16ee2758824892700d424940918b760242077c46101dd22269058888900f127c40348478026211a576cbab17b916e62dc8aec9873063c8404c31806e47c2617c349222930ae1a693c69853111c1f9848f06de007c24883d4984f004c014454d8a9a151c00984a8830306cc0c047658a4e438a342c3e50ec9002625780088c6f1a1431b46f985de1be2611cd331d0a36bc1b68e968d7f134c35f44ed8a9e004c437884909d9308674e8eaf06ea32f260ecdbb26ca3a7a60ccdd31e95304e69a8db1049239d229ac0130a69303e6148ae4980f01ec03f861c98073a7c69f8dbb06da3b5a5ffc40d081e11841eb4bfb9d4e36c412a8d3497ef3a9c73a8db1106234d242bc8571ab52fbe01c80970c6b003c31a4b918b622e425f5c58b0b26030a5f1c68f0d122c0a553caa7034a09aa508ca110a252f7e5ef8be3050a120c5064be393de0a1c5724bdf9386120c5374bcf841a2f0c1024bb5976a2b3a5e6c48312ea0a1c4c94bc5997a3a741bc8ec297870a841064bc19bba371c7954bbf88e211b4225840c85fb0aec82c82fc915722ac13b9308977719fc2124bb989964a125dbc2bb04092ed621c8ae4975f0dcc7a048199032061a5d6c0d1030d2eae11481db17292ea646382c6974b30041bc8b449747007c0998bea93a727dc4e989e113f2096c4df4b8b8206463433c8b8a94ff29fc5858ac5161a096c559498992ee26244cd4b29a75e157a304c6850b8e18222dec6210b7921867868ad7086e2b42298c67d10c1137624f853109ba0f3a4cec10b084914d64248534931326244ce825b13092b1e4d38b290da22b1a5d0c07f0409172e58a84350872172a420c841081d2e7e238844908192e6e14e820c81471a24051847e972f21e41e747db8fb64a3a462c8c5079d093606c824c972316bc06b4af98ad6139223bc1a50cde17dc23b4aed854a08ea558cd1903ba34a2521ce9f167636ea4e5c2a50e31238e2d5923689070a0c14485ec88b719bc4714301896e0c0429f41818452120a06dc2d50302036c39b417982f2116a1e9c3d31d9d1bf637e81b8826300a460d81308e431c841ab4819910a4f0a0dacad915da2ac457c8819148502960da80a48ea7270c4de89c513621d4c4e54b8f960e10c45854b8b8e3a37142544b85806a324a5c1c5f509d90496236812508cd2e060ed8e4c90db15ac9af486190da00a4067886096fb32c464f4b739d523a7419d8ebc96db36dc71281db1d15277616981868f4f27743d34b6984a22fca5b0c8430052031408d4b5d85aa12a42fb85a502112d5e9518a6e96a7132c1894b51a17e27ba3edcff11b2d1e9e3ed85ed05121e9a5a6d131159d2106420840c89bb13742fd4b3fa1d23b3a597c0351a312c3e1648adc955b12e49b14045996a0114740488da5462b3a42bc88d10ae09446c14aa78bee09ba551c199228d2a762fb9162952f05f46cc4a9582fa09941104a91807201a2542c3b123b9080e10182a114eb17dc1394a1b87461c349e345358a6a12a250ad2e108d9284686791f493e71a343064627897612fc9a48e168c470ac4311862693b7130c2d585dc92af01e41d1492b8b5619fc20649259be240ba480c4df1b89231e16983cf08e711cc46348e58cf205fc21348e38a6a17c2470c6291c1d237e34c85948bc7131c38a85e291bb16ac8e7482395b229b42e38ad68e23199441143a78e220e9a46dc7f5039d075e24181d68c9b190432648d98bee0f3a469c2d7043a402c02a88ca90ff005c43f48cf8202085413948cd813e17ba465c48303a9232606b80288a4b1494463c623095121fe006887e918b46242fa84a8918705942f7441b8836173c1a0855f9aa6157c96e8e0a91830fb468648bf8326226432e87ce917b0b2453946278c4e) (ReplayFast.packedGroup 6 0xcd41ab801304ea0a64587821d0e3e300c327928d103e03a41ce88a1075903a662591cf0e3e300c327908905aa082c00985370c922fec1268c510a7e08c415c88a1094a1e940748b2b011a32ca29fc013058e08fc09d80bd003e1aa4058853f207d2c3e5bd895d8e3e257245ecbb3117927c674e84fd1b6d26d6169823892bb193c60148c183fa086a3afce170ebd201e029834b18650cd602982af100e23048e78cfb0bbe0efc19a48c181560e3c4da4807855e339c19c81170156336a327c11f0c9e17b42fe8ea72326370a327cea31a863b840c28e7e8c931c7c598455397c22fd41a08bfc855f0abc19c83b1071f3af46688e9c855f082c1c7864f0cea27c42a5855304ea201c08b82c1231a004c1d886350c920aba403c3b11d7a3a7464e83e9022e34ea324c6491d790e3e009864f0cfa19d44f8855306ae0eb41cb8575071e15c42b681170226019c08c82c100ca01848c68187110a21ec98088770c9e19f433a827508d2201c5c1446988d20f4476488c08c9f25742a5855300260ec475e8e9d1d82045c69d83e9193a18d4225820b0c933afc610864f0c9243a43b28b1492bb004c4ae49f1961e0ec44f84c9d83b23822587c34b13e319444dac11719b525762a58553058218fc32588d900ce0a62055c34b0761015e61e911b00ae3fc424680aa8f4b26d4509895d11fe27c42ad818b0f4917c61f383e91afe0dd464e45258be246320bac52502ea08cc158429da4d60a72460d043161d0f7e1ef88c09b1f4cac2074d6b97c2371c5ca4d279b1e49aa4dec0df25c635ac5528d2692ab25544b0437d92a6273c1be89bc98d7239c4828c6b11ed086e406821a9c57015c7d34e1d9b36464c7104df192c202344824baba0e6088226ac4d5232637c42fe8baa9b574fb401a8daa9bf3348c6d58deb1f1639945e58f729b57371c1838df9246236aa691cd231b8e358a70bc54120f1384688d8c0d1e312c7659084311639025604980950051211e80d901d187920de2fb8b82854742c49128499106d015e88d8ff1108e015c10d417582ea0a8c139493d927a43845684e0f9f96414c2064e0b901a402a704cdc71b6d223684f86791ba50abe5c7888c84c3098413182af0186061a543c31916912a066f88df289432a0448d8a6d09422a1a452cd5b114913967d381cf09ca01541d14b378d1e1a243498b36914302a44504de3874202a49fb48c191823e1a58acde316292e0e9be8298965b0cac5c14829889e20a24a3ca2b150e246c5968a6c81d324cc4a480e9128d38162fe935c9be337c46574d4f9a9e39026fbc5c321512cc648f8a73145e2a64596c1911bed0abe0c382af1aad2cae59685c715e22cc44a584a11655380640a84bd09663e52596caf316662cb4250894c8db308e43e5823b175a0e5c36c4dfd80322dea6e9c103084a199c6e946639e4e198c7c883db1fad37de2ad87a49beb13dc8334dd38cde19d446249a98316374a378c08d016912964c789ab11e212944d4426d8de209b26f8c3751c01378e84f8ddf8cde19d433c88c49bb3149c9e140d181a208f2654cca91bd60dd46fc4abb85ae0eb429f8f189183464c703481991820dd46bb83ed1f7514fe29383911031054e0aa84708297054c0a587b8860b0c1429f47d9891a125c24c9293153903ee07d859688bb188422e42779bb21f6414282771575377699e8b029bb31f64555827b15e103ee07d83a8951b403c3d3443388662a3252dc61911211f662f68a7304fe296a070c7d9030e0384054802895672acc567827f161537562fb900e94b31e9c5ee4485a5021212455c8ab14b114be03d852e94b317b452c827f14d9374e0468f4c9ba34f4c19a8017015a4fdc39d4dcd8d224582416c8490b3120a61c881868ac3273c4de8829105a15844a9495780e6255a460c8c11931371603e836e860b40d41824dad80fa061a2a6c8830c72138c2a64da99e62334e66983791eb52ebe7ad8baf1e61359e206841f1acd31ee3408096977731ec7424901920212a42f88bba9b3b15ac0e54d99938627944ad86d1141d0af615e8ed4987315ac4444a01987227b44e08285140130662f6843707bd11e660c8f2a851f180445841af851e11e40d74d91898a43fa197cff1065d361689889f69b07010c9ca49c98206365c6e281d48347068c4e44c3989062b5c1438a6c87bf0f7c2f645618ac230e26bdc0ad22950cc62e184a8865f4a3c197833109ce09c2111c575044535c62fb88c69adb0dcc7da4223815e088a6b3c40d081e10747814109821242aa6b0c2511b75356e80e86b30842108c27492a69ab3091c6d64d57975a08fa6a9c4510815347e68f8dee9a4317f435f4d1f9f2a3ddc7338bcb1acd190e321863911b11e1e34f878682ab05540a6818687af103c1eb840c9a2b149c227483190623af2686c1510292061a235c46b1f4d342e4398d0598d217b267dc48d21d931ee6e38dae975b03345d649e38cde31ea4eac9d513c628024bbca8914c21c5c4bb4cd799ae083267cd2a3137d2776206840f21c6111c93f40d181a203344ee823a98bb34fc76b82551b7521ce4398daf1a66095474b44f98bda13e44e084f7150d13e627d938c8897317427c8a0b09ea28321ebc44b07ad30ee61d85fd26c133de65a8cf39b3636cc02581c0998336cc6dc86031b59070626981c099273a8476d83791981))))) (q (q (q (ReplayFast.packedGroup 6 0x45c0cb801306a601840328125114d0376098817527de04c40ba80130a9216b400981310a0621bc2c3858d0a9213040ba81170a060ce4009823308e20ca416880dd0b4a374c1a98ecf023e0f7a194c2c71ae20a62119c353199904c60ba8131057e08cc673821c8467045c19485490a9e05d409882bf0416004c11985df032e423c6338299188216bc17682d502020184032876508d61c844534233865215240ba82328653045c1df854f0672019419490ff19b50ca60ba8131032e0afc00982990202082410582b9077e019403088a705aa21ec0c3833908c20ca46ce88a105320f1c3a98c0b04be14421e3c29926e2097c26a43bf822e004c2a7854902ea04c415f82990bee164416a858906720d441a58c4512b905d62a887f6826304c467381310a52087414982b31896045c11d84d48263004c104854f02620f1c0328711182a423c67d83bf058e0a640ba87bf10da382c43b43bf8262423c2ef83bf07b2153c63383c7022e0194030871105a21a74149916f11962de439084ec8a7f10c44a144ed9b023f247018e470da63c421e3c1310a9208ce00985bc8263082419c8013102a30543888131058e0a643df811700c2019401481330562097c11984ed0692336a098c1170526004c40a916f0ace15a42a7869d11020acc3888c1500c201940988fc10a7e2ecc2f6413188da0f1c6298130902b16242c885490a9e004c40a82c7053217dc46c9057054a045c236829904ae4dca40ac117250e16442c482d105660a4c3e5833912b91fde160865104391fb61aa81ec8e2b21ec46445bd8e2a473a2d6c4c721f216342c385ad0b7a276a38ac5ad098e16442c487150b7b236493641ff999211c2082c1cb020a07fa194c0130a9e152414c85f7065230bc1f980d7046a097c276432986ae0e7419487f705d90f1e2368a150b7904161e381048f0f1e1c54e447581d611d23e9cc0710a11f0e10a88a2870f0e1c6f08aa51e610bce54d8a6505e629ca3d2c64f194d1e3e1a58cac8ce31994338439780aa0e5a2b8c571165914b620192d8882b06a420a44a78c3e2e7a098c4a70261011e169804688b719d422d44dd8a5a1372101c1a704051e1e0d488948ce319c44e5412d825a12448584327864e1292291c5231c610aae1558d568ecb37646d693f68ebf0c9478c456f8ade402a23ac1b3045211d236cc06500c200a2327c6671bbd19260c989188c873d1c7a486010c0a3f3a2f8c19311d9173e04689668b6f2eb411c459f9be228322bbce550f863aca2bac05101c514ee63a8ed0843b14ec08b80e924ce0d4c943806106720a642ba8b9d043a074c288457581d2132401e90ff24ce4a1c1a9811705761954205905909a90abe15783b08aab007c06b83c506dd14fe7e685fd1f9113963598f1909c914ee2cf80e88a534a1c07444a1914215b439d421d89921554294933f05aa087413384a08a23144475e45239a5209546cd45119a763b146db8ec11c4a095469044d597ce20c2250c7870aa90f9690c80e887a736347ef83e51fa10a8e038873a825b489409682a2872f08540e741c5838a2162157c34510f903a607481eb055e0b049f742af802603a426081eb055e207414c93eb0c8643ba157c0e903d6130428882af06720ec45b942af855e045c1d88cda855f03a408b82ae866b08a45f287d317e10abe1aa8cda81d30abc67383351d5a03a414982b3022e0abc625823b12b903a61cb80e885db20dc14c40e985da03a419a82af041608241e9444b96d612645bd43d38c6a045c29b8275173a12841e98ead0e3e251c126893d0eca112c1d88c208943045c028914f16f6446c1d5935112b90f4e8dd83ab26a2336a176c2ed072f0abc67342ed852e0cd475682750a6e0bb4074894703b20abc08b829512ba2fec38f8e0f1b8e2082176c29705da03a40f28209022e08742b9867523760cd415793510a6e09d4250829524f6302c16483d31c1e2b42176c0e903ca082493e821c8437380440a8df3095e37ba074c2af01d2148c99180e90cd20e5c33e8339066a086c08b811905260d5c15986d912b9086e07483970cea0ce419a82af04ea083c2b982b300ce045c0308065231a0a4c105820903aa086c05e801f09aa0f64707840d0eca4cfc1e284ab05da14ec32793748a77282450389d713ca14ec4e144d585660afc2ba820f18964cfc3af823b09560bb444e84d511fa256c4e189bd14090bb617684d5a6ea1c7c32742ed8a7e135408f82ed0bd914fe29f855f0be2173a29fc5b70a7d11a60f2935e88ab004c014835d04350e5e07485230cfa19c433a8013066a0abc13a8b9d18964c8c2bb864925be21dc08b811302320184032918d081e0d5c90a839708aa061c43d8ef308d115de15780e90a464c8c5ce8013066a045c089811900c201941ab878f0c9215da3c7c67d072e061c43d8bbe8c930cd41ab806500c204640898013157513566fc8d23263236ac6f542ed89aa353c68f85fd15023de467282ed1ed916de2f88d1f0c9216dc6af83eb1ef11926370878f0356345c54085fd0fd916de37a86ed0f62398c0de8e1a8a7f32a498c81ab1bf21b8440c86ed1c7e3d9a0bac20902ea0b1a025c04b1b6510862db8420894b22841d040e9855e312c19c8117239e03a4168829305ca0acc3e5895c81d30abc6258339173a045c089811900c2019c0328209239e) (q (ReplayFast.packedGroup 6 0x1dce1f68772851b095c14648ed869a444a464c3510455230e0f488bb80a22a42457c4471819228e333869d1705225e3fa939e879b44cc1e648959ada3f72441c0eb24052206421889290fb376c1b98de48c37125c24791990c3511866ca84611ac920ee6a683731a9120de01c867a8f871f0c1844831805e494c8fe482f8d3a43aa31cc03b0235129e71c8da1094d098606e83b081a309840684547892212346fe8b6a86631a6426186390a8e161c44183308247048c868482186a248aa40ec34b203520666ab92cb047d14a62948b5886b70d6c89548158d262f6a0fcc51f03f11fde01891a922f91f0e5fb8b848b4f4d142d347bf9d0a13f46d747ab9bc213f479840b59ff602d23d2c017001e412a3b7c10312010ca680e8425065230f23b2c3cf04c61f2a3aac50b0b951d4e008801900d11c8602680b08e3732646bb83751ac5075e78c83a302ee05bc0be93f503ad1c462b8862089ab38a426a8ed28dff0cac3d246d3a32636fa327ccc706f23a9a325c6611f7d0c4e26283128bf7132407445b393362b5c58b8c6d1631107620e84e70b6617ea321c855023518fe54c8a9b0a7a2a2a317d13114dd189e1a08c12866f1cdc8fa8336848b318c2e2824488f743244f940c38746020423d80c28beb189c83b45bd8c8e22ea02ec1a500ba00a218ac4cb062911ee229836e82e712340b9428f86e613f2137ca9314de1dbc547426b84d609bc274914e850311ec6658281051e32922d6d1ed1d29167e074820c8af7343c7f283791f19152e42188510235129e2538e388a5345b490985f5213d12b65568dc1095a36fa292cbc317ae2f3a26acdbb1cf61b4c69f44a79c1a076c7244493899649021dec57b0c5d0e767528ee31d02124c6a2438791fa240c29e890683ff05f406b88a08123045c0484105a26226fa048c0dd070e4b9c0488699081a004c2cb85992092140c28385650f2646d416082ec812307fc14c8101081a103c1c380dd0026165c431937f0a06141c1de86690122019408c81cb073a034c5c18105008e31941064091870e0374431859702020b54206801300c201943c9811901220d34139928d073a41645e184a50f710ef62cb8507053216648248091109107fe1c380dd0026103c15f87ab0b2e15942b3850703fe12a21c3c3d901ba103425383bd057641641aa8699067247fc2ca84d503b2047c1c344d590da2e0a1dec355081e0ef40ae83bd094e103c26a856b190e411a26acbbf00ce495c06e8897074a0a6408081190f710ef606e91ff094e10341d28013077a065c15c905900ce01840328299170621ec40f87c304190ef606e84a7081a103c1ec827508da352c1de84d50b8a13761648c0e89ab03742bc8c631d623b548528e9e894f0b0406e869d057e0b44207801309aa0a4c25344d58026133426a44a78b16141c281840f081a24ac6a5846d0952129c1de84dc89db046408984db807231ea253c5030a0e07fc23684a70a69135615f870303fe2122230c3731af10e1e230838683a73a740e98ebc88d71b6c6d884b31d4511862f6846b0bfa118223bc01f07822672235cdbf17e63a8a230cea717e6370a210cd97115d0f7e0e191ba878f0e741dfc9b510750e1e74f8bf31b750df608b851086a7157c67c421d801a006419341d387d234ea06ec06701b904c632784211955037606e813103a61544160854b0c9618fc260801309b637dc46c8a5883a704c41a6835506a6130406e833900264fbc2a485030b1a161c551852503a6087c3d3821d074e3a3a10fc7871ba908761ec87a71781074e00984a915da169454e874916d904c606e820b041204c40e982c50582194415d8d05043e446c1d68643046e0874506421f8026087c43982331c3d074e1be81d30262037429b8ce70c8628944828a2122124384309875513ed0df606e81d3046f3b046db81e11d15074e0e9823702620374673821e865319d480541d380c2037470f81310412074a11bc0610262037410482bf0566066417386830cce08dc29b837d065236640e9900f12aa0da64618f7e846f074c70f4233a29e1f6490841d3973a0eb488d81d2843f31a46c2421d98d237c465e41318262065c03082b90a92153c06e8013043a040410f8dd4843b154409880dd057e0ae410e87a70466056c74842338f4e065c08d80fd020608cc11c8ceb034508ce4e987a725450876098819700c20ae406e820900262bb470f821d0202087e08d80010fb2453a10ed211043e05f400041318aa20374104801315460b1c03080650262423c11b882f213904c603280dd02621c442a88aa3058e15242a7820b0412004c1b4821d06920e1c08086ff0f7e1294119864310ae28346f8928b19f90e1e5518386843b01943888aa3043a37541c3c7a71d150da610580dd0aa22a8c09883691d162f7c38d8bcc86d331a449b894f20c217b210ec35719023e9c3df8d9c8263154406e8aa3058e0b4c2a4854f04160ce400985910b120e940988351043a0da42fb87a718d2167c65b4369858e0b4c1e79057054a0da42368a9d0f4e0e1a194cc6b120d08ce2f68953138623dc4e2868f1199087616382d31c3e11dc1e79057054a11b454e81758f4e3a42098c5890b22237206ec1750262037415f823321de0872119c0dd057e04c426081750416004c2a485030b1a161c2d6886f05320b5446c867f0c42) (ReplayFast.packedGroup 6 0x9440d5452987e6478a200cfdb1d6a0ddc687828f1d6a0dcc7c68fc923c63ad41b98f8d1f9210045dc8fe688030f642008d9281cb095401980e5202e1b9c3d044019b7e095475a83771a1e0dcc7c68fc90f421ba4848800302761e84373870b04aa3234942835116c6411c92b848d01c639c403a807303b22f2c32b820f1eb24ce4146c60105190abe1a883f316b214a4403839510ae0aba1f0c3ff10410566020840102b20f822b2c6e90066095460844778e2233fa231c4b708c50c9e00884768037006c193439b8cea0e6a07ec0fd1105153605490648a6319cc33844db8a9e17ea24cc1d509320694246856f039d12760ca85f0860b12dc1824327801a0c9a24ac49d0fb10c8634c854c84db09b4190431d8b3607cc2cc42658d3203ea11ec569075107fe079886a8163066405881ff0d3a43ac38185691546044c11e82d10d0200e43908d0d012d08f61598b9a829710c44ec8a1d04b6279a058c2bf029602c4168819903df040c26d40b1954602c416082b3057e13bc13a85ed0af207bc11e8a67124225f442f885d22e908f62f68dfb031e064c47541ef9306249c54f818b1bf5052e15f82b3058202c40ff869d0296162c11e820d03de09944bb423d86aa052e0ff869d0b3215948248aa305a208341ae85e481630b0405840d181962d62058caa3022e0b4434e814b0b1645947878aa3033208f43e585b9077e03442d282a11746006446980b1074a1d4a11ec2d10d3a052c2c589db023d052e8b28f0f1546045c0a593ff0ea643e411e8c0a829707fc34e901119c22a8c08981170b3241240cc82d10026141c032806110920c742d785b1212e125443a814b208d12560ff869d26fe4044431819905a2004c24a8029192e220c63f431da02241242cc831d10ea1256297820c863b004c39085308087010c1fd90f483ff07cc5518f0f22ca0c742a881ff0d3a0b4446e811701ba1d4c1df811f05660afc44b431da2ca3c3c2a8831d01ba0acc476431d892a07fc168869d0aa2237455191651e1e0ce418e85878ea60efa24ac5ed0aa2459424a41ff81ba499c78791650b0e22942a882b301ba23b42b485890ace07fa476c9d513812296787916515f216249b848979e1e225c2f680dd0a6e2624476891b14c226a4544489781ba499c8b286351546045c2f6820b0412153c27d838f112e1e3c7158c551a864d8477092b91b7d225e06e92671d590c7608b811e84cb0ce41d48f0f05a2459455181990b2a08349d682651a4e46ec5d0820500f6286a132c339275a4ffc1d4826509c242ac44b839709ca1acc297831d08a2229406148ed85820acc5868ac50c2624ec29b88ed22122c22476cf0f14fd139e212842309ce0cca453c197114d1b1605c86c504212396347869715ad224e1ec8ca291032edc10647fb8ff60f4a42bc3f32401212e03c8013007222049dc480b84863a0a388c3771f55016638888c480ab06cc114925700aa0164449467d84aa1d5a336c17702de057a1f0cc3701ed0a3e0bc880a830730141f08bf082f32fd40c18b9517f2082c5f08179277a30142378c0117d20f9c14745f581964ad2237c11715d9060e0ab846f0cfa060c91d82af17d911be23785f5022e08a40d981ec8beb49bc49e446f822e19f4336846f03e616645fa803f11da0d544728aed13fd11be0ec890102f219f4336859921fa2f845ca85f505d21b943cb846f0af22fa42318c0088df055c3a0417982f224f416a8ff3045206cc33c82d1170505e60ec8067062a2f840bc840310962fd41a08c8d00ce0c545f081d902f22fd4425833b07fa100c0bf8679084a30ac6304179822e08a40d981ed00be004c033867d030619e4237817910ae4ecc1d080bb1285215e5fa867910ad05e65fa805f129e05e44a391ef075e37a45ac8754929f004c3a080eb110d251e33e81830cf205e41d191ef1287427c61548579bd246342e54315880a0c52425c3d9080a35aa3fbd13b22f24512184c1c91ba9039e01a80e7211a0c223b7c219041905560cb801300ca01840898155114d19fe6a083e91da10d5e1cc83568b1b0d4428845638026158a068c5a501a115861258e04892b23dc2bc8439057e0acc2b0445d91ee27345d389b08737199c13183be85e7168c5a042b18d1e10e453d41ffa4264d420f9c1f303d607cc480858f0b1a161c26080130a92125433f8dd30b1a163c0f98013092a161c0ff89010cfe16ac67084070eaa3af20ffc587120216342c781f3002612542d2867f0a921544282850b08ba113c3b7839b05620d9461580630742129442181ff110603b423842b183e645942c78505002613042c3850b08ba1dbc1cd86210a92113c2c68901092a16ac2d2867f0aa214dc2a08c1b0562003c189883d1d9e24ac42b875505e51dbe2a485870b1a24042c781f30026125433f84c11ba51176670858f03e614142c384c10aa224042c68013092a19fc2d58013024a188422e8b8d02d604d4425439b9ba2378c8bd41f381ba24042c7858d0b0e130400989430cde07cc26f886f0c4219fc84f8dd083e71dbc480894319c215442c785870a6e082410581f307420e6c03e83471d7d07ce3078cbd1b6e3a7472984bf00da07cc5868ef70fed07ce61081f31d7d1dbe480854919c2163c2c685870982004c5b9876f1855250e2c684c10b86144a49ec2d105aa2962480c58f17d9))) (q (q (ReplayFast.packedGroup 6 0x4fe02581b716fa04f4016820f03b2387c9ba8113022e0a645c182570e6e47d433386750be6423c5d58595027e2224032803d18aa11ac1f483070e521bb40e08c470da507060ec8cf709f104fe0ec804b036e387c5c1867505321cdc08991f5175617cc12b8b7d027a00b41079375022e02f409f82030956132c62a83e9060e43143948c47196a1bb4679413f817a04fc3298c70836f001470f81190b620a8411d8d57047e0a4c1318219017a16f409fc13d0bba0b1c2ef84ab099604ec1ec86a918a9012e0ec8e1f26ea044c08b804b0ea604fc1cd8811084a3c2c422824d0a4607746e18db31b7217f4958413f8096387c08b851103b21d4c8dd813f007a30e41d5413f9c3e045c4ae404b800a387c032806105e604f408c811701ba012c3b78bad0b1a257209ece1f022e2ac46a1404b83b2387c08b804b06924e6466d404b96fa00b406e84ad0442026470f806105e602f41078117027a04fc62a871f060e4314394824d0a461bb40e081dd009504f606e84ad017a387c09e813f86a20df209ec02d1c3e045c5938c550e3e0c1c86286a90e520934291811f027a04fc35181dd09a606dc1128db30ffe0c8a004c0091a850ca600285c510522f12004c0091a8d0bce002845485df149c4148c1a85af02f463d813b0d510b56058829885a70f6c5f942d181921f8a146cadd15e614f457742539d821344754423d897212cc76f405d924a0172114c56b244106e611e83b082ff0bbc03786a682f310b480c40e78a164442060c0dd24cd00160738b67172a03045ee8179180a497c5ec8249000a132c0bf82d50cf20b440dc8bf505320ca403384250bc106e60738b67172a05e4602925f17b209242f6417997ea06e45ca80e716ce0954019822903ba1dfc37385650f1a2fc492d924717b1039e07382531809039e5ca846f02f22d1401780e717fa4ab437086a3000a132c18a832917ea0ce41a4833484a72e540bc80e717fa2d140178bd517b200141148bf50ac20ce41158bf8818303040dccbfd01cf338400240c185a60b540608bd9247e03045ec8bd516ce491c5f88c05095e17fc12982f30f5e1bac4078b94818308a412c81df09de09d40d982d5172a07b412189ba800b08a407380c117ba077c0028be10062039c11480c117ba077c5ca92ad0dc61a9425140c18372045c06041b997c20a345f681b90af209845d2428d810a10820dcc22901ce2f8425884ef172a077417486e30d4a154c27f418380be018c01440e785ae2ff407381b917c202145d28bed0b1e0dd2073c2d701832d9c0608bd9051a2f82060cbe105a60b44923925f17e2060c60280c109764094397878d068a039c90f85d2868b09545ca428d972a09241468b3a85af2ff45f08179168a00c45ca846f097e06b437486b905ae300410481f317a20dd435b87e103160d121bacbe106ea2fe45f48655104d0d165fe82d718022e540f98bd517b211dc1a280e91d210b5e5f08b95097e11bc0bc8b45006206b4372879701b20b4c16b82d106f210045e8926b17d220c490f86de880312fc01881ad0dd20de437287970d721b8437a86b708021f8223bc2d305a248b2002c1b902f211dc5ca800504a22d6a251cc8317e9001611484d317c22d3c23b8b95037200dc3bf81790dc22d6c5a386ed04b2001223bc6fd084305e40dc440183160de481d91c516fe1f849ef868721ae47a4833434584520964121834487c3147c182434585aa0b5c1688a2714ae169c52e410989c20422194c3f925b50c5e21892cc851b32445f04273817a00a2109cb3f271106fe029834900d106ee77f82728357156c109419d85aa17e42514107851e33c2044c87f00d100160dd8005037d002669f85fd001234d41f3834109563464618872f0e561e3435286ef1a520a342df8d31023e485a004c00906a234ea004cd19011200246a0408983b207742ba8d288013467c69d84cb1a8e0fcc69e85a31a7e17f41ec84c91a8a12ac18b85d1023e022469b8421067e00242098b068113132c2558d4707e634f42d183d91a7e17f418b85d110e6047c1788d19033a13246a2849109de022469c851d020e34a426987830dc24b0c0d58c94820f3fc480d8b6b232a0e5408382a106510c5e2658d471a7e17f468c84c91a8a12ac27787af0f521bac35292c3192a0c5c69b808903550c5e268833f0a010a3668c803705f616fc38f8d3f068230c439986eb103634cc0f290711a6e0a342df8d19006e30c4399872f0dd61dac40d8d331a7e344469e8b3d0fe2047a146c5fd1a7d09062d88b7683f330a418b40e59d6a0dcc1bb800319c611dc2008dbf01ca232464d40e59a1203941f08d1281cb1e842b285291a05000e75a83731d463b042008dbf0972000c7f68c8f23c60d4414783d907e6351c7ec80c101ca3d840acc11902261a049ce40e5849e48a40ec81db0aea3932001ced3080236fc0ac91e3250a0d441f98491055e0fac12a8c7d0f421b8437486e70dea424438580e50006001c05e80bf02763c6c5b190471cd601d4039863503f2195c0ec829b1e9e0a3412042af8aca1e820acc537080205640d5c345202612348b482af249905666df84b908023b4c0ac819d1d6a14741778d6f23c60d441ec83f31b12168c0d586e10dce1e0c3c684d91a5a15d40f28d5d04a218042e841ab89722e249ce807500e618d432b81d91aba) (ReplayFast.packedGroup 6 0x33400f865304764a5432386510c7a06a40db86230992186c13484e9110205c408d41b78b620aec11f80cd003e08ec32886752146123c274820d11021f740db811904e10bf615d929505f918e65dc86531d7d13a615d85b1058a4c9a1e7c26909d2075400c83ce8c47191c31e82f28c4318845978db08c4300dc0198d3484db38841368e988c3b34d469c83731a8917fe61a819702be05dc2c645fb9d8a34ec74e867d1b6d17c607881c08bcb3064268c11f04be21ca0a7c101038105167ae8de104963baa070c19709a1016e02d8019007e05140a780e08bc722ec0254473864a2d62191c4c30b260c8c289444d871a0ea21fdc34109620c1a0ebc3fb270501662398059089a188422484eb03ad17862c785b688c72dbc8018462806300c425b8b5483af2d2c0eb45d3912a3e1a2e1c613158116f66e08c9f06f236c22dbc355076116d6032806110aa21aa2d5cce1009515961b987b11a5d07f6009880d03fa15922d3c15d0419169600980f1021e07022cdc197002605f402680a90c851636009806300be07022b7c013072a014c0e045659086061a29cc103032e18e40e0452f8a5e14e451e452f859214bc527456381320ada2b0c4e30175154e08184230bb60e8a29cc2c105660afc5178a51146e1b444b5452f850a28ba016c4ef0059148e3439156885b108421645118b8e3d82280c69909550f4e1e987fb1b0e351a0f7c1ef03b6078472541ef9c26077c6d14005800a07ba27fc0050cad0166002805889f300142b14155800a0552276c0051095138e002883c89b3001429744d1800a20da198c00506611326002876483af00140eb44c7800a16da25dc0050fa5054e0028152895f001441444ab800a238a190c0050641038600280e0894700146864477800a178a239c005118911be0028b6088ab00143264447800a24aa221c00511b910b600288ca884b001446d4421800a1fd2200c00509c50d76002835c87c700143e543d1800a1ee21e7c0050e710ebe00283d08757001438e439b800a1c621bec0050d010dd600285aa869f001433d4349800a2ce21a2c0050cd50cde002870c866b001430e4323800a170a18fc0050b49033e00280ce863b001429c40c5800a0312179c005079d061e002818685e305f499a42ef800a14bc10242ed801e4c0a16bc03b178d0aae1a08dca854319bc2394273800a13b212dcf7b09ea192a0dfc00f037d071e2a4854f0ad6004c0fd915d20c605dc0e384a9118e16d4311423d831606344984203859e38420e2c0050a5e2d820e0c005032e110a0dfc01f118106ee0e288888363283c4eb89e504b6270a0cfc1010001056600285510d322e5c2ca413d8ad20c72036c1a511b20b5202ac04b03b201b40728edf027a4d8476c805501ba2a4209fc81f093104f603680e5250e3b7a036c06d1d460d440368ea3009607642ba406d9b7e012c0ec806d1dbe0014028852705f6037431a831f00d2306c01d83911a863b6468a90e90cae4e147568e93049e464a036c6db009607641bc8cc31db2015403c93bd069e350c2238ecb00f20bec823878f02763ab41f1404b800a076470f8117023200b40368edf009603949b8808f18aa0de45be815918e1023e002803d06a24a148f186350cf6123c265836f089e354a025c005009600b40368dbf047a04f40ec8e1f26ea044c08c8117002606ec62a83e925722cec7708c470b624a3429c820d007221d433d802906720b5a036c02d00da0704751406d98e2387c9ba813d07d200b46df81170caa01b495c8b3b1dc23f2c623406d800a076470f82fb01ba18d4105802d022604649b082ef26e100b6025813d26ea067c5be802d036206ec62a846b06820c1c397876b00da03746389371011e0d0421d8411076215e441284cf09a613449268e22811f076470f9375027a012c0cf8b7d036206ec62a846b00da195400985fd0406131c6338b5f05da02c4074406d868200b4183872d0f2e1ccc35d87290dea04fc0368c8506f2471481d819b011d06ee638800503b2387c01e81bf02324dc41a887130cf64904026848f089e0ea40dc83a2836304f49ba83d907d60fa410181bb18a9067e09e9375033e0fac1f4820318aa3fb4638419f800a387c01c8113023231ec00281d91c3e067c0898d0d009a06c20cfc0051c3e21d401c813d26ea044c0098c5508d60d040cf813b1a1a1aa40268272833f00142768e1e827f38640ee8da68097081c5be819f04124dd409e813f04060fac025922f1b7e3b7c5b28e7e8407370c66c8ee0833f2044104813d16fa00b4025813f26ea12b4101819f1dc21eec765419f83ba38c40cf8e26840736fc6e18db9033f17f4342404b800a04fc0ec8e1f06ba4dd408c8117049a148c08f81dd09a6445c0cf88110542370c6dc84af05e2168c1038b7d009608249358205190a36d428c849f0dba20643568c0883834a1c9b841bb90424dc20dbc00504320aaa0d8c71326e104fe0ec8207036246ec0fd813f06721d4c93b81b7007a30e41d79370836f076470f81131d5a014c19b81c1053106c6002813d040e2df401682091c3e06dc0ec835d26ea044c08c8117002631c4a01865325b20fd462a846b16be17941028bcf0532214c32b80d70e42228419480650f8606ec39487330eb61bac66081b1196a311a09fd1bb027e070605883ad26e106de1ec92d918e1)) (q (ReplayFast.packedGroup 6 0xfcc7478daf055e3a3214fc34b089906fe0df8dce8523004c2468497061109c68da8aa684db003c191425d8bce1e2212dc5b925fa10b2061c177018504260848019047d084634b8be283ff18ec32282f283e3003c2cb41df83be0a8405881f083bf077c4d18431134d07c60ef89a3134e10c44d381ff12b6316c4d281f103be268c2f489f30f6e1df413888ee83ff0a444c681f1134e077c31889a283e307c44c689a70522256c143897883bf07fc4c681f1134e077c4cb843903fe4a8c4c641ff91de077c4d3821103fe261c0ef8997134e064c12d8f0f134907fe0ff829f03be265c12e89a683ff077c4d385eb132e269413684f5131a09fc92541df83fe077a150d0bf13190a7e058898c8523269c8b2806704d909c6218939a842308444cb426d932e08444cb89a511de064c12d4211833209d4477868f08721e2c3bd879f228e269427a906712d225e4143827b12b60a444c341f183e2269a0efc1df131907fe4d3819900ce256c477806100ca004c0c980b1134a316c116899f064a4cdc4e48987200e25a40578f1904460cdc4428c0c83bf019c4ad81df0512269a0efc8ef00c2019c0ef899f212a0c944d38675139223bc0c881df133e1a5c16e87230d86040c95186c10e4e10dc04c896913420e8c11182cf181907c6142897883bf027c3e489a682d705ac16141cf963a10dc2158b24838b379c7b0411d9c660774776404983be3692000c001009242d43a481731a1500060cc81170002056c173869b08e100060288117021e004c08e8001056a08ca08ec117021e014416b811d04d6073a08ec2d700a200ec03481170332004c10781c5017611bc6ad8177042a02bc08e82e7216a199434d8497099e497422c837101ba07c47ef8fd11f6a39b47ee85a3096a1be20f8c2cb1831071616b810f00a2066426c80a7023a1262024c199020201220dbc5fd0066095442791810dce121c3c68c48828743e42618699066220b2098c7750ef61c3c7fc829f02ca02e2085c1990262050c159810a82870664173869b016221cc877813119f642d40258669028633ac6238801106a1d343028a21033626da0a1d3f3044104c60cc912c82172a5c26340f7944a277c13d89ce81cf3494108404fa4ae013c28040ad87463c646bd404583fe411a01fc04d0745003e02281d9007e003c1ec8ce11d3e13f46dd400f8a12142c187800f007e459402281d91b7634fc74f80ad15ba1f5495140ad815a15a400781b70e3d02b6022850b075209c201fc0450a1600fc02dcb8f085e10e4592403f808a003c8b2850b020607c40c4816f078607ac0f4928f0b3a2acc5da8439225e29340a18944803b2f0c163400f801e07a402285090a1607cc28281d9002607ac926805b1daa36ec7148e8f1d5600fc28e8eb109c6017c01d8415017639ec76382430039016e0f980130eaa043c02f8115097621441be820c807f15e476a8dbb1d1e30b412882431dae39ec00fc0cd18cd003e285805b007e003c00b801f187e02a408180ad03e6004c25d82fc815b004c2f880f6807f016c01f85090a1607cc0098103015a427c431845b07520cb41ca81eb00c604540e240ad80b6004c056805310a902b6285805b01ce032c00980ad0175039e00983f710a20cb41d48ebe80b7040c02d850b03e604c421340ad801a03da02dc03f002615a41d1817d015202b405d8422807f142c0f9801301ce00fc03c810b00b647ac431874106ee0ea202dc0e700f2004c01f810b03e6016c1c6832d10c64fc4014405b81ce004c282850b0666016c3a040e783e6039c10641318752218a073c5090a0a004c04190bd0a6622341e4836e808b142428581f3002609b4150905519262f142e282ed089a164c022813127762d62022c1f30a161424150905504da2f142c982ed01ce1d54076831f00890bb6136850b03e6162c2b48bc519620bb418942a1854209b428481f30a0a33845e285c50b26162c22390bd04190a8613680e70a12142c0f9850522221d545e285c50206164c2c583ab041909b607385090a1607cc2828013202609b4150875522ca0eec9dc82072336116c2c9815917510eee07382a10eaa040c0cb828f03e10dde1c884a28543459400981eb051e00e4150809310d50a86285828f0a12404c13681f30a0a004c9dc82072336164c2238535054221e416340e78a12142c0f980e720263af415e83a9072213b476840e78a12142c0f981d91daa32fc6dd8c4f06ee00bc961905501ce3ac476886e10dd234fc1ec81f907fe1d6c8488ec707763b5a2ccc87d1bad04c624f81308853188c84b426d83e619a42c5856904d90eee12a85a307762f24810843d0d410c7e18f8cc485e310a41ca82f08a03013425143ab9fa60eac85e44e987221c82244c24f19bd0f0e67081eb03b233c43df42fd851e0832138c1d904e227c40ec827103d63a2c17e8e9d1d7a2dd41ed888f1d750bf674e8db710e2074c3ab427183e63b0c6db85090a1614140ec80130af2322482a80e7197a34ec1ec8c252586122428c851d0a3e1b842548eaf1ca61d6c606843d07860eec75d426d8b324bd48cd42599f020dcc7d7404599c207a40f583d903e6142c0ec8bc50b8a3f4c2de8e3d008a090c5e283a9070609c45f98e1d04b209b2138c5ed0872313a0dbc5010bbd06a600f823104090336066863905f903362d882bb047e) (ReplayFast.packedGroup 6 0xf641b984b9047a35dc9968e6926ce0db49cc851f03ee09647dd8f99041e2ec42088d9724224134722423d87b207846e582d30de6122c6b98d2b1aea4e644e48bb08087411c31a80dd2772010c1a5919a80874ee400181e1208e18d406e833900e601d419a8273186e054c31082bd00863a62019c7712335009e19c93b9010a34cc0198e5b184633c47278e891d0a16fc8528373004e464c0ef901f021608f434385d482a7042c1218489049e2f7c41d8461019a4c44080815307ea11f2168cd45049e3a52161c4b105850aae155892d125217b2155ca33145209ec52042a3831a0644475429d850a2a2a145c4d7033e35646e14255998a127c5e74247848e3282129c8b91aaa35a41f58f96802b327c6da8db1002a0baa120c5a307ba104c1dc421d8026087415682a2846f0d441d84145853a05120e5c6b303963e9a02ed28f00ba47aa056c0ad0f2507e62b58569259505861ec81610a75074e4f1916a81fb004c07a885101da03f20d7c5410a6612ba0b8c351004501c6261817080a719d420e83a2807f014c01f406f80e22a5a011c2370045010e30292c4804739dc01180431d8a486c0374023804634ec6db8249017e05e403780431d8a3af41ec83f91d7630bc75487630c0505e60d78ec100863b1403784cb004634ec75e81d903a607e47128db700660c3c92c83391d5208dc73b82490efe1afc37086a302f2413211bc1d300de010c76284cb214507e66db80231a7600cc0e981d9035e3b040218ec500de132c75e830f24b2079419c82531d161814127918083a7010c762806f07fe3afa0d7cce100dd06162708793015a143a037cdb700de010c76284c30046074c74e8d3b030a0284176418586720b845b9406f871e008c0e98e9d1a7636dc03780a11ced01be01182ab1b6e3a740e9838f00863b142d8806f0096371a037c1e504be2dac6408752808707e403780431d3a36dc25e80231a7609540d7838f009606149b38e770fe23aea0d7c043004616fc66d81f903b2010c74e8db7004634ec19c8b731e2606bc95c41f980de010c74e80231a7636dc12a8ebd07d616fc2fd8bf305e60ce45b981eb1e2606be5e281f30a2901be6db84bd004634ec12a80331d7a3a2c300806f226206ba037c0231a763a2c6db8ebd07d618040218e9d04aa0aac0ec8b6d0e921e4c12b80ad00de1ccc3588483051501be2708c310ffa0ce446192fb1789010e75e8ce11d8217f40118d3b1b6e09542f640238046010c6db81171d7a3b0476285fd11623a2a021c7450046010c08b82368087008c1c78e9d1c12008c6db8ebd00863a745ba838f07b63afc75d806f00862dd475e8e9d07b63aec62b8ebe80873afc0fc8ebb0046045c11b804283f33af41ee87451d89010e0fc8eaf251636dc0118ec1096617d40218cbd196204ec41840239d7a0bf475d802307b60bfc74e402385fa3aec6db8ebd1d7e045c745824105a23b142d184bd0c0217443d687af0076338439886eb1d3a30c4011833916e6076488942d19b6e0bf475d8ebd09860b4473b83091d3a0b3c75484df069a05c2184cebf08064922168cdb71d7e045c74582410e8a4a941688e9d178a2cea120c25104863b1473b84c30806090217fd2551d7d0bf675f8ebd07ee0bf476282ff09824a2c5ba81171d16180406e8b1100262dcc0298de925ca176c2b0873a85ff045c1fb82ff24923a7217fc2fd1d8a36dc74582511d7a0bec1f38b3b19de4ef45e242fd819636dc2d7940109860bfc3a28e9d05fa01ba17fc5af07ee2e6217ecb73007637a400984a080df50047578ec30a3a33bc8f7843d1b3e1ca439a836100d601bc8198cbc85e73a747608d3b1d8a32ec179935117e50aae11b82ab1a750bce2778e9d05e60794838838f030a39da179c4ef0096389474e84d3071e3af43b985fd076d0bb673b8021819a0082170c4df02e10aae7458db71d3a3b041558ebc85bb0f649c490b90cc50b3e19d8603221a30c2161c341091646941fd42ad89c62142152c06100ca20aa14ec275033e0bfa0d2c1a500a20a841478351007a0c4425d820c846b125c2478170844303947f241e385e60a941cd419f84a2202a0b8c513001e143209cd1dd053903f626c8e0a815b07cc05380ad0ad621fc42c8039001e01949ff8cc5041a07ec0588ce1022e2a5413a84ef0532284426180fd0366085427f811f0e3e17b40b883d7235a04e4207417194e6271c34881e305c103f60f980a7015a15ac43f88590072003c03293ff198a228c4569048815b003c05880a700261d4c2838503015a19dc0b885a8815b003c3a983550ad60e140538339016221fc6708117152a004c00880d3015a336a008c01101ae03f441582c682e308d414c40ad972243e2053c0ad0b263a2c056869d0cce003c546856b10fe02b433380130e92458c0cf8171014e2a5c42882d682e315ac43f80130e92067c05686990d3a457416340ad83e64124007856b015a0d5401d8088815b05c40f9904919c20884007856b0f4a2a8c1aa93ff0ea62a5c2ce8749205e3c2c44980ad0b96157c7478a730906271a056c9dd015a0ea2110c1f32092003c2b584c306aa433c54b822082e305c40f99049001e15ac1aa858682e315ac0f99049001e0d5404481010ea600ec08d816f02e2447413482f3055a0e6a157c1930d890a861508bb91d2d0a866998e9123c6)))) (q (q (q (ReplayFast.packedGroup 6 0x17b414f84011876112413781de838f095c0e380e90aa211dc06e91490e3d071e07482570b22154406e82750a6e073c13081f9038e2c4c4cc8ad1150620220fcc94d11e224cc4a593331011071e12b80e90b22073c1308551035601b413a8537038e0a8c170808d05a60b2c0fc852f10120a72170c9af131e450c0c88c4285a702346e682cb84ea2bcc14a863715561f143e385eb0f661d3c941860906820e020e3c0e9035615440368537135a2bc459a818b011a1a2c8ab91611596071c29742a381d206ac2a8806d0b8e2bcc4d78691011a45840fc852f053b04840e38acc84c303a42a881ab00da09d429b85ed14e62a6c48f897b0d220a8c04691611012455c1c581c714c9095e06e80e9229215440368257052e09d423893891179095e17085de839f0a5c036c06d01d30984011406d81d2037426d85510a92008c0dc8591022e073c025806d24ce1d4c45d8c630a62110c16a825712ba106c2f684fb1cfe3b846a186c71da5073e08b80230b22136c009854901ba06e416a88d90bee154422180b1075209d493387530a62073c42086ff2319073e4fe835281d307cc67080e8835706ac5828067010506ae07c81a38672054a07cc08322ca2b74590829d20bd020e5028b21010603e458289410d1e064c21c84810f021c940d140f980460d5407c41a3816229ac56e40f99642020c011868f074a2c6c4a08a05009601441a5929b1392073a078c1b31071020e0418add03460b22041c08305822c8a041c941140a2c7c59080830a5e1bec169809d156e1e747d681ab0366066414980f88107008c1d88c510046250458f83ad2376020c0e780f1218242d2041cb210c5a2274303407b80f6020c1d142b580762a5c1d042ab8592262a113c67f1d41081607585fe83fb16dc01141d381d64f420a5c14b07c506d60fe895f036a089c0e98a1303fa257c48182b513d2184c44c817c83f31a4414286d683a7081451181d30d1207e2113d13113e9074e4af817d040a288c15f89f5139a171c14286b5249e28640e98a1e840b0b144af81fd902a07e64818369141506d61628a22834728141448b2082b70b144c7415781d62f1a0a5c23903f2131a0a3c17d0296068a019c18b011a00ca09fc20f044e216c311412d8236018415641118d12196c8ec40f3909a3032078c3ad266e0ec2075c2bf025a08240cb80f101d606d415c80f3022e04440bb880d0fa21254212412d81e611d40da80eb01e2065c106814705fe13e2088c1b5032e051c210813e81e706d4078819701e6051c1a740f381e603740ab820c81e703ac078819701e6051c0fe40f382b60ae407980f1032e055c10482c5025a43fc6c8848f00960bbc1028111036a03cc0cb84d90202040c155412d857203cc0cb812d279e0b2a096c2b924d61f340cb812d093e0b2e08782ee825b0ae493580eb01e6065c0099293059604b41ea810309b21fda165c66305962a2a17fc1fd09b2040421242ab874e1e9c74741b5822e06d48b280eb032e051c27c8067066a204c0114277832a064c49b421191420ea20dac06701e60bf4162805f00261694087870101d603c445081b5065e365c2e58e8f0bbe3b5c4018d610bd906d604c810f0bbe03640da84e70766084454188ab1d2d084613b8e8f10c210d4108843923f2252a13bc91504ee0aac21a821108321e2c3bc87671bba4b3c1f741b58bbe172c8b68e8f1156245413b82ab083208440c9831b036a17347d18fe1067a0fc217ec0670046003c1d842f38ad61fe2176c6631b060f4a158c19305610b3e1ed82ce85d3199c1e742e18aa20f92169c68d1be9009601283268037006400d4291852a0a42119c117046509ae17d87c284d315f41de425386e60c020f7c1ef0fdd078e080826a834f069c25d41c5877e09a40f14049838a094c0f0804885a307848bf880e84b34d2c65b418189d606042c883a0848f0dd49df41a18342067c1238cae84a72e0470a417d84a62894344817d12c224141b48a0c84a70aec4f58a0d04a624140be8961024220547bf4253a26202c44fb417d857e36120b7c17d02de03f454b423d8752008a0bcc3ad0045054e1d88022820f3384011810706a20a3c18a8c6920aa12449c18315018203b42f68cc50515041e1a892410996342a03bd1f7157d01ce29f8944806714f42914005a772000c0ec800500e600cc0f58077020e1efa03bc1eb1d0a3a241b981790bc23a52019c0050066411a039d04719c200ce03a807309fe3a4a002c033000a411c039807509fe3a3c1a08e848067001400181d9208e01cc03a828f09fe3a14013c0431b8d0016001904700e601d40bc828f09fe0a82001d047000605c431a4003a08e18d406e833900e601d419a807704e64ee461b80390006009c019936523262cf41ec82531b161b845d886f5000a0664021815307d235f42b2820f27c21e9a0a9cfb9182e4e646cb87a6808733b47474033a08e18d400180dd1d49009e06e82d0800709cc8238077000618d40398075066a009a001d0470c6a03740398075066a09cc9dc9257186e000c019877102a60ce462c40338006411c31a833900664d9475181e1138500ce823863501ba01cc03a833504e64ee461b81528007411c31a80dd00e601d419a807700d64ee492b8c37007200cc0018043047a093c30e423d83c20ba437186a50dc21a8c37a83391b8e) (ReplayFast.packedGroup 6 0x8f42b4800d270e082401e8cce801b098407582a10416073c31a826101d6004c02a81f3001a21aa0f9ca911c79073e0f9886d00c2004c032887b0416065c0758055152e16d408d881f0eba073c90886b30fbe07241a88595092e015434c8cfb190e4e8414041f38026098410580550b6a07cc0e6814283e7004c1308e8f053a07cc1aa82c50096051a105c20b04c3098414ec19701d644b2148c0b117bd0a2e95180b114e5082e10580131d1e07cc05884dc8417065c075816b152e082a0f9c0eb00c207ca138c24f0bd909be8dd823c84c302c43d3420b866e016c747406f847a15a402a81f10026017c130828f04160e8c3e6806f233d09860078063047a15a40098a9707460814137831104c109be11e8569152e0e8c0098063040a4ee402a800f04c2490410684cb00f6303420583c503050816102895710d5098602a823d0ad21c0c9dc8e910af63fa402e833f06823da2123c23d0ad2255c823828f00720846009886a841300e42b4805503e24e1a0e6cce1039301542cb418180aa07c2086c2c515b10176455827500aa280402e810d0147003c8d790ea80bb028c04e88e500ba060456b8ad308624a620c0c0a311ca0b7a086ca39148a0a1451540a3814624ba02ec2751156004c500818100c6072404280551402003c9c08023115604342fc801304ea365c3ed805d07260e3403a88df0f2a3c0c5a685b31da2181411041c98046004c0c0810d0bf2003c02a8d970fb60e4c1c688df1e064eac5a64181a51e072408685f9205e018c2c6802305e20354108417781d61b22051c93f050a246a036cb8b0b95015e07591b280ab1544036856900ae01541d180a902ee008c1d2801300b2154c2cd85db00de411c933845708ee0bb40d585cb1a0d01560368023074a163c02b92671d5a01b401183a50a4e153c02c8013014601542c8858f0ad2110c6348b19127e2c2c088899b057e0822051c06d0a4e008c2a78059002601540ec83a50b22163c2b4805700c62e2c9d182611d0e0f645dd405580da008c1c88527074a16442c7856900ae004c02c92670c6a02c42a78b8b048e0154743826126da111c02584a903020d1c74840558046015c03683a524ce163c756824700da149c011854f074a02c402c80130c6a499c2c8858f0ad215e455a8b4d1baa073446c8b5d01460d1c267846b00aa36f41688d40848f149c011859100ae004c03683a50ad2153c5c5863506de02c402c92670722163c19a820b01d63454229805111b2012c0be89ff0d1e3a3c5a88c6f04dd028e0368023074a016400983910b22163c2b4853711f6280c0be819318d216fc12380a30c1e060210fc0131ba9082645580590522087a0f9ca970a71015e01181f300ae0a2c02c881d03d9015e14581f3069609c4104901d00ad0a2e2c88589273200ec145832108850a2e0f980591a1509c602c81f303d9082620f81f309d601642a780570a9209c202bc05903da082402b427f8e26008a047c119011d08de11b802284031494106820118a507360e6878684df09bc1b4886684df262c4c2827f055509862e58e8e84af3c540ef424da61a2c0a122c53d03bd04e61cc82b90271079e1ec81e684370de46a8421783f62382105c1150076045c00984e3072211ba0f3c3af07a5063629e87a281e7322c079414388f201e466741098ab6027415740ad856a4e1a010c1fd0042003c26180b105320404084801316be02b453a4109898602c400782990202004c34c8109095646642b5879314e90426058800f0532130c0808a110026175c1aa814281eb06440c688f2805f0b1424784c1005e079c07a914b002e495c44040f581ea042401781e70a2a446c260869907524122084c02f0212099c16084c50982081c10b8455041603e46498b4c841700bc0f38514821300bc0f3883e805f07a401780f58a0e07f2017c8c30a2a03e407a82bb098a130424881090b1600bc22a82e91c7a0a2c626402f8af218b48228da90c3e32dc6d78e951d0a0b740178484821346444318109229503d6011874901ea070c3c940f585820d5428a80f51401073e270800f0eb9072e82c8b8281f3008c07ac0f506720b140078bee81eb0ce407a80a7046a163c0078635110103d600782d50672073c921858b27fe163c15d820b0436431c6498c7901f2016c6c7840f1b2e03d40e586ce8437082c19c81cf0576163c00782d52486162c34c864108aa13242fc8267041a349c08b871f023e171421982448417163c19c81cf248615e43168c4f1d3e3b5408b8c5f0e3e12120fccc4f1485073e31e826c838f071c16081c7039e26ac4a488d511ae2ccc1bd82b31591073e89882bf15dd071e8988aee8297196432f8582824b188c16340c1849a2fec1a08c5c80b30164036c0dd0479016606e820b0046071c16280e9018211dc8a4806d0b22136c2a480eb05720afc0078569002609d414a8197040a052c23380590b96157c38f8ce8818303a406083d900da071c0e780230b22152407582b9057e003c2b482c50026076413a8295032e1f9c03181130886052c45381c1024a12bc10d88a10782047c4228b570e364f0465441cf8032005c009818300d9071e08b802301d215440e384db039e030497941cf818201b414a829701d216442a885890886071c1ec8013001e09d422383c7081a21bc1d9820b03ca257408f84d51d5a)) (q (ReplayFast.packedGroup 6 0x130c01740e980fa13a2071c0550ec1036e02a8702808b00e402240cf822e055205bd287034902a61f687d680c7018c048c3550045013e106804f0401020e19c806382a6015e02b814d09fe044c0588063001e008411a93ff19c21d4c14c823d02ba065c075871f01062ffc6cb83950045020e11e80d5065206aa031c0d5010607240318295039e065c02b814d063a13fc089815d01d608f406780e9015214a410082ae8107065c02b814d063a038c02b814d019e02da02bc0eb004a17fc0128057058a03cc07780eb0162035414c875301b6199c2cb820d016e020c1ec812b0252097c02889c90aea024409c862f0c4e311a09cc83503f1020e02b80eb0bbe04e49c48083181a3c1209cc7530aea0c3c24886ce82531d4c8d385750255036e07580b1053203bc06a80f321d637fc3a982c5032e19b402b8129234e15d4095867504c617cc0dd80da82572e0c0e59277081504a602b80eb0cda065c058829901de035407990eb1bfe18d43a982c504ea177c2e581e7051609542af40f3801e009416a80eb032e057c09480570cda0b1400780ef01aa08d49ff862b2616167411e836f04ce2fac9e240ef81d6065c095802502bd03a603381e5115903861ac843e81ab015407440c780aa20ba048d251040e1712039c05501f2237a00dc3a50035006611c823b0032307a027c4c704320f8a00dc569070a073400d81c9069a405454b8021012215a4032828100aa07c40278c3708e23df49c48082809f006c0e4834d202a2a5c78f8055004a04e4106401b8076013c09e869d0d3219942b4801b00e602a49e28569003604f433286990d3a013c271807381d6105461380c72609013e02a8569003604f434c80eb0b2e043c10e8115069a136478f80bb08e203ca020c06702a50096020804f039203541d2834b00b20ce48ff802504e60b140a480eb02a20214058918d00c213fc089806707a2026414c90eb040e1a0c831825f01c2177c0778073106a3072039c07322be303a070c3390122179460140cf819e072206ac041009e07240128273029202dc067c4ff1d5a0e5411e40b7816e073c16a404f82a605e40278273058a009402080d5019e03ac0ae840f00460d2c78c80e103b2012c234816910ee123421440e184e60354077808501c20afc13a806711fa0f344f740e180ce06d2067c27301d60574207840902a2091c0b080cf01c20d5a123cb5f1a0103be13980eb004a0574204815100b20be475f816101c303bc18680ce81ab09cc16285df00b209cc0ae802501d6089c0d582f900f20ce40a480e106d603540b0c04f048d0356162813b01aa0e7408f863e81c30164012827302ba3afc17c8149072213fa020c1fd04e60104007814901c10106139815d06aa3afa012cce102e200940208273029205440e7834e804b09cc0ae80eb008205840a4815100b20ce478b920708160d3c02781e5052a054c04a91ff004a414c08f884509a9004e00986d880db004c03642af80261c520c1c013030504b6009812c8023004c00842ad80260ab2022c01300890a9600982a48557004c66e4095802602520a7c013029d0a8e00985b48383004c0e0429f80261bfa142c0130a9508ce00982328503004c252427180262282132c013111909860098a9c8177004c05d42478026221a110c0130ad9082e00988428413050c03a8eac840b3a9c88c8ee083e70ff4065c0cb03a5073e0a1815282b31dd4454410d85060a140be40fb80aa03ea05bc0b7028602c450040b7839e02dc15f810d016e0afc0e78a6d15ae239449781930b8e1b34569815909021cfc3ba877b0cba1c3c7fc81cf057e24bc0c981430046365c40380b905722af42c28dfe82b324bc0c98ad714da171c3668ad30bf2056443040b78162073c4c580b71ff21dec4729138816f073c4c5892f159e023405b816511ca3dfa0e7c2d900ba0b220a1d131028506ee26585dc8287050c8b28823001e01548ff81bb0bbe218476b41bb80ba24bc0c9882315ae1b345698a6d15b2056656b81590c2245ac56a4159a68245ca0a1c055001e0992051c05523fd01fe0ae800480df44c44f64029801e01d48b2802900de041c7568b4c8053004c02a800f23fe07c40dc8159047a4e0403a806300be4594006847108da091c442854d108600a442892eb06c600742aa4075801e347403f8075028501fe007807b80aa237a03ac23d00aa01d41c681f080eb018c02f800d002601d4238846d110a45ac337879480eb08f419580751a3a018c03d8311001e01548ff9339004a06ea03dd1651d22003c02e8ea11da20d0476c4075847a003c68e81d9001a004c02a810101461c1c3848eff205e237c0e49381072a0e34492818300ea0cd43ca88471e0628d41ec807b05422ebc3d5407b80aa3474007870711be003411e81c9071a1c249c08013072a24940c180a31dfe01d43ca902f108e28d40808f03066a0e0c03d8b63020e359c93b829b0aee11842e982211bda1814138407ba05e459402a801c80eb01d403f820c801b0034007806700f6008c11e806300ce15bc0818143a03607b203dc00d00ce08f4006806301d6004c02a856910d6081403d85a6801b065c02a820b04c20034095831d02862a440718e3c82870984105801300aa050c1a885b51c7a015403c82f682870984105801300aa07340a185b4801b09841058055039e) (ReplayFast.packedGroup 6 0x6e401f817d00de3ab46348117011d0136014800f00d201448898b53009602c40078ead00dd00a600780690162444c31a801100aa338401480710042159c11e803f015a00141368bdf068e324a014c0230b26162c0078057022e01a402684ff046a3384889863500aa08f401f80c3089e431c0144057802208d4670800f00d21d4c058804d0c6a082c8898055047a15a401f828106de001402e80f90052045419a807708a2101c03a4029802201546a590e3042601ca008c00f0072004431a80b5012d003602b800c80230244012800d0672003c02a857903920d4414793b900062d8c6d886211b8236d46d3837307c1003e03e8339005200940338011001e0794137400f80f6003c104407b830201ec1a8802880f7003c00880e3018e060402a835100ae335a02fd26b026e3032008c06700520224033814300be0154043820d001e036c03d80a3030209d402b81130232045c26c801d058e060c153801109fe3ef49658395084e2ca4041884525450226033814300aa021c106800f01b601ec0c0802900ae044c08c84d9058e060c15384ff25960e5475640878ad2019c11e407d80ce050a002c2fd000901e66f084a7154901b602a857900da37948528dda80db01542bc84fd03de42940434035806a003402a857900724e6400280a505f6000c9dc828f1bca376c45a804304a500d605282fb000a03546e483b1075a0ce41c1828f1a66010c01a83070e521cd4036904700064ee45b1806b1bca376c2cc8e5b06bd01b605282fb00720eb41d8828f152e010c0308339000a0a8c0a7807909ca012c5dd400586aa029417d80d5000a02248f085790b16164c11e8383196e38f474a846303563a2403e838d046a130c0368e8e80fb029403e8e96811307f41aa8635001a411a002c089000a36ba044cdaf23c2162c1aa823501aa0834055803b021e045404482ef10a60d3a055c0d5041a029425f835527fe47841ec87530c6a0bec69980b70dd21cc413580ab19a6332c45783471ea209b43dd8ee2816f2cf41248cc51ce502ae05283d905d632da002c1fd001a0012052ce8501030204011409b841e0a6c1194081816e33840f68ce106a202dc74782a1045630bc04040879c6e376c0ee8f428103075c5ac84a713fd01f61f38e8e80ef113c25793cd030d01d63318073992606aa005cae50d1e01cc005801b15b61d64498400b801601ce4988acf15ca10e4347807513de0ac40bd929b00ee026404e8aa915b615a451d807303be015c14e40738af224c444d889f22ba01cc55f837b15cd01d64988acf15ca10e43c2877b1ff21de43828193017202640b3809d147601dc40b859d155206cc03a827523cd01d6007810700ea3ab203bc931159e10e43c2877b1ff2064c05c809d14761a3c94d8adb02562b8a005c06713de019419c8ae30d2607f405289310326226c44f807d02d602ac00982a3041602f40ef847f1ffa0adc0cd87790eea1ddc045808702ca059c04d809f14761da43878f6f0d56002c37b87990e661cf43a3808101762b8403b80d115ce11c468d83d901ae0c0c112802323ee0d4455f81f503f608c455c8e5881a3077c22f81ab211604e205dc1930d2611fc3bd879f0eea1db444891410cbe185c0a5814109e6150a040c17f177a155c0a040778102035c2a291fb044a01dc573408187660f141e581ab15be10ac20b87911fb501f6032806115c624c408980bb0226046457186931262064c44d889f03be01f405e8109029213fc1a4812f15c22afc89c8ffd056e066c30c808b010e026c5b8813080fb01f4033806515c6004c1ae808109fe09c40bc408183be24c409a813315c22afc15b819b0c32027c51d8b4315b6088c78c83b3073e356c40e407d95c624c41ac80d10292004c040807d09fd05260ef811302322b8c349810909fe0d240978ae114b62afa084c56312610346089806500c202ee2b181c08157008c0528a9700ce27bc571893103260eb41a580ab02da065c05d8f19074628ec9fc87c1155102ee0ef869306b20d9457088910c22186457382bb157d02ae0528a9702d6019c40f8337181e09f474740a59262064c08a80a515c61a4c0a4815300ce004c08484e325364b1c56d908514763c64055839e814b00ec08781151262064c0a68adf02a2018400d806700462b6c4f787e50696424c2fc842301a2272435e8aa901763eb405284d905e628ea0a8c03b022e2b3c5728023005210e49cc8e8f1b2e09f20a6c03b022e24c40a68acf085e2b94747802904fa1d4c6ce82b1013a28ea0a6c9310326006c56d90931ff21dec4988193062e2b92084c11513de24c457181530292042460741498ac60312084cae30026138c5728931032613dc116810915b61d7c51d41398272020c53c869312320da4537413d864a040c10140fb93024b1c330847a8107020c4ba80fb14fa29bc8e5877b1ff21bc448c40fb8d3204f453680f901f504f609e868f0bd904f604189751232006c53788cd14e104e60418974816b00940064083858a020c0428649123229f405a91728107020c5368649058a29f434491730eea1ddc3b6879b027a04e453987e714ee29bc98a8a7900360ae453887eb14bd04f631986130572297a09cc2c5259e29f2041c083001a068a095c34306322a12094c22102f103ce0c88695210e11fa03ac06700e903be0758210805f))) (q (q (ReplayFast.packedGroup 6 0x1ddc3cd82b91f862b0a015c00b058a264c15d80910d2624dc3f98ac2804f007406a8339100621cc00784ad0012300c38f802723263a9c75180711a69009e3108d19172636fc6e18db12136439c05484870b4220941348158803b0ce40528043005634cc6d78c310e661bac3d0919300da36bc0158339001a010c06a80a5004e012c69981d92326042c1248e7301fe03340bb8035003900ae01d8043014a035419c806700c2043c08a802b1bca30c46e391930e521bd401b8f6304963bbc0ab8415025a03a4035837d1e8a00347308cd503de1484117809b03ed00de06a802b006e100c7ad403781aa00ac19c80a5008604546f281f31ea230c4394875b1b8e03ac01d8e8f05ae0d147778603244e3ce4208834d0b7607ba015cdaf014a045408780eb00c200ec02182fb1d1e035419c803718621cbc3b58049050a04b4074837d1996396c9b28aa5060a00ac03c800d019610ec20880ed080e20cc0a240ed8c5a0fdc2368625158d032e27b851080f3010c08a810f00c200ec024828506fa029417d80d5025a332c01b80e91cb600ac19c806b18621ca437a80670806003403c80cb030e0a94119820f236e397a065c62d01da019c01d8cfb0fa1012608a80eb00760d14024852d1d2101260e980bd0076055c065828f0672010c0528c310e521d6c747919303421abc0788f531d060b3c9138f3b08220d342dd804881e30ce402180a518621ca43ad8e8f04963b9c2d1824107723b94208834d0b760472021c0a505f63a3c1ec804301e2032c17a40f18086029474783db03e63a32074c061034d038e0148c9281b714f40074005800a03d206cc005038d035e00281b481a3001414640c7800a167a061c005070d03060028b36817700149f540b9800a201205bc0050a2902d6002869e816300144bf40ad800a29a2055c005147d029e0028ae88147001449a40a1800a248a04bc005132102460028afe811f00145294089800a243a043c0051541020e002896c81030014432407d800a21a203dc00515e901de0028a4a80eb0014580401b80b22f142e28c93003607940288119022605a403b852b03fe2d7a00dc059041a01645e285c5192614cc0df844f003501ce0b8849280e307840db400980120364685400982e231a40408071001208ac2f682511db90026004924080e3008c1a88dbd0456342a037c3390182001443981eb0a2901b60148ea7001a21cc1028059001e370c037804b00d901be439806f0232016a037c8731b86003477080291d4e44640ec8059001e01b63578025198d017e5e1801880b7134408f829905ca096a010c0250041006612f80188043008402d828f10e5016e10382c10bb2175c32980cd00b6017c3ae88bb00c2453c85a82ab02de402a02fd0cb0f4e00d601a802280b7125c13081748043001402d85ed0ca6175c2ec82c1027204141448e910532008402582670252188a02ec00502a5016e1478005004a07f46854057800a1172020c005008101560028178809b00141d6402b896e40dc3da400f800a3b5400782371d49003e01f800f1dc600ac1ed81f31d9900ae00281fd009a370476f85ad0055013608b803e801f00fc00781171d29003e002804d1c5e0f9c6e08037001d01361f3803f007601440268339068201a40f48ede809b00146e0803f022e3a5402a8b68801f0b0c007403f9daa35140148ea507d2013401f83391b8e3702026c03f00c2019c0148d45009a00340258dc11d4a3b541f4833901423a045bd848d06da007c771404d800a015201fced5000a00fc026805583fa16b2026c005007e00a47528d4503fa0fa40ec87531b823b7c025834100a202842258e80807f37040148ea51a8a3b541f4800d1dbe00ae1a08dc68053001411b40119392012a007c1fd1dbd00360fe8005804600340088055000a0d442e280b12262002a006c00d001d006e07484fe801f150401f400d803600160088055001a00a401e804d000a38f40588005009a0034014803d001e18d402e80230056004400780550b8a08342998bcf03c61e9a015c01100aa17143c780a71d590016002802b0162002a015c05b217d0016006804d005200ec081800502360664164800a800b00146cb800f00d90016026823d001a00a401e803b001e18d402a8a9700ae00ac02f8e8f0086016c0d5829f21c6133400293c480bf003c148402b80ae003c00680290076013454b816b007a00ac28c8497249a040c19b819900be09f42fc819d1e06359c9c481aa80bf01542bc80a51a66010c63b8de525723d8a02bc00d005200ec0268a9702d6015c24b924d066e066400582c9001e0034014803b009a2a5c0b58057092e493419b819917bd015e026823d00ae003c02f848d09d615c410f805b1d1e01b6058827c80bf0134007800d005200ec54b816b249a0cdc0cc800b00be27ec0be8bdf20bd017e007800d005200ec0268a9702d6493419b81990c6a015c0e4878f00be2f7c021c0430149017e007800d005200ec0268a9702d60cdc0cc800b031200ac5a68bdf014a3a3c1a0806d0d2e03c202bc4df00e10136058804d001609d4164404d801a00a401e801100aa1714011800f001a00a401d803d047a00fc6068533022604640088055072201dc27f8fe900be11442ce8d5b0812172a01fc01100aa0832014c00f00d2014488980b100520724025804d047a) (ReplayFast.packedGroup 6 0xc01a804b0332035415f82b3041a0084085823301d24f4410a80c4804f07642d5805104fd008608c811705260b0401a92bb19f6016a001c0030042009400e400585b644a4002402183b222ec03c400383b200342f181d900c200340f081db1c5a09d401c8021242207542b98c8701de000a010c10103b209d40bb8002802f037400780210186035c009801701e6002a010c01701ae004c010819b02fa002c47f80270069008606e801300420b1424e80d70ab605f40058029005623f2014c00f0052038c62786530c9e18042fe855c8057002c07980d6802f019c15f801301ae156c160801711ce258c0c98256802f0b04009818f01ae156c00b819b01ad005e4838f1511f9004e00b80410025009e21b92e8802f076400b80270056035406d808e805700ac00b89108057005c015802f058a25ba017c017011e076483580268057295400bc1d9002e009c01580890d1e0da415f80828057076427b8017057e009c01588e9031e41fc3bd879f0afe14f416089128057009c00b82bf20d606341608970804f0174009890d004e077c0c58a4d00ee13dc0358dfb149243040158a47266e074403c402b921a234403b4027857e005e00580370027004c898800a802723d40098951058226e408889b28027035400780d7058a26e429e89b280233a8c1bc8cc280170044009805d001600ac49b827715e22bec8818775210a1d443b68a41002e04040138af721a60ed42158ac302c60c640178aeb015e3c643a183590882264a017c5c12205009e49b93371b2e2a1c575401780ae004402e800b00262bc413b8693126e00ac57d9103210a290400b84f109e61dec3cf87750eda1d443bc8769116e22cc55782cd005e2bdc081802715d615645a4835b0632109c2c0804304b9009e0158afb00ba02bc01386110c322c0c15d8ac2802f24dc0158afb22061dec3cf87750eda1de43b488d102962bac0578017155e009c57b802f885609e2013d09508e6014c1d980e0802f00ac57d8101266e2bdc869812315861d0c4c9400b8022004c02b84f7001624cc21b83890ef21ecc073843709ee1a4c330806b0c19002e005801100ae13dc3d18017011a01ac0c9801100ae13dc00980fb086e056c06840179ffa0042009c011002600ac13b8afb002e2c0c8b987770f361ef40054017802600441628993001641ac49b401380ba05c401f800b01aa004c22f8016802700fc00580d50026005e01080e28027004402b84f7007e015402e800b01aa119424e92690ab600840118033002e194c18680bb06ce01841568013004e034c206401780160354019805d089e00fc3298dc500aa0dbc00b8027181a11940058045005e088c0244027855a13fc01340498b9e242a017c02f0309011622786531b8a003427f8258807f0124347801100ae13dc005800d008a00fc29e80e512722bf41ac8193056e498c0b2865f088900fe07580d5007d01260268045893a002c008805709ee41fc3bd879f0afe14f449c906b1329004602e807d0146064c048801100f610c43c287770ef61e6c7fc8049012e0184162807500c6021404a809301660114093809909fd018e15c87e70b86429c01a40498122028c34783690015004602e809100ae01c402e80570046012404b806300c20d2c008404981221a3c05180810156027402440818146017403e813d014e027c048868f009101f604880a301b201f404b8081010e01d407581970206046c13a88be810f01f41628096810301f404b82c5012201ec2f4807d012e0364051819300ea1f3c075819704ea44b405c407d81b202443478057006a028c21b87850ef21ecc3b38193050e037c2e486cd07de182c03d83b30bce427a03cc00d009501c600e806b850e00d202bc0d702fa015c15c82bb12b200d44fc85c718e6002a02bc9e101ae23e40c98057058a27e430993130015015e4f080d711f21a4c4ac81211efe002a024c5ef001500de44580358092015c16288eb031e00dc2f6806b027201c413a8483122a23dc01a89090ab63dec033891a80e301ac164813880d70b0402bc049006e035400789270a7a2472024c071058a01ac09c80490592120c03e80790082015a03ec049006e066c4b24079809201ac09c8037011a03cc516407181aa01240078037263e00dc03580f3027101ae160803700e20afc035898309362a4a038c04900d60b04518406b806e066c01b80d500924c74007404d8fce024c0128044809301ac02482c1006e0afc4c1906b1525012615f803701aa0124122800e80930acc01b820f00920354026800f0a7a298a026d1030eee1e6c7b787750e1e064c34991272412435c38b91f7011602fc8e286cb0ded012602482c500e2249c01b804d0272065483f87770f360ae448b8fc3123901c6026806ba1c204e2024c049009a04e487088ea809b01241ec8037057e23ac1598973058217b44c192ef214101262f68049031e00dc83f87810e4a44bc09c404985820f6409d8471086e3b42021c51b0c2218548204037a26204e41608087010201f405082b3057e02b41bd80b0806b0f7c0e180230fda08f2019c0290b8900ae0158b03126e024401a89930066290428b800a806700ac5818937012200d44c991cb0eee1d2c05a800b049a00cc046837f1586008c1ac8629042e013411492eb038a46ea01ac091001600ac581827720fe)) (q (ReplayFast.packedGroup 5 0x403c0be80f712aa09ec36889d0800306641738669021e00ac0098000800f045c002c005006a000c033810a800b000c14b8003000a0acc01a82c10bbe01b408f8a170032012a002c00500060afc139400581ba083400182e505c60acc1608005006a0a4c14b8061009e047c67d81d5009605f469385c503610016012830b006a000c06e82e505c60acc1608293052e0184027811f0fd2500c67d8b5f04ca07540258147002d000e001803500ce0022001c0670046002c06e801d00060b1406080eb00c20d4403281131b92070404c813b01ba0ce40078027005200848fc83e90d52001c05e821b012a006a001c067004609cc06e820d093a0a64080800b0672045c1a8811918c6003c00d8005004e00a401080310e460fa439986c3003e1aec0d780110006424c5e9401381fa004a001c003002900ae10782328053000c6d84027800636ea010c0031a31007e0018dbc8037000c64f40178006381a008c0031b690026086800a8007000c0b880030022002417d8035062a045c0cf80a4801300f40ab840519c2045c0044011800605c40018493006a047c001817100220094008800301aa490424784911786083411f823b0ea606a41318cf48023000c01a82fb014a01cc2444003802e045c00b801100ba0ce401a801d0486067c0f980031cea39ec36a8e78802f009c13a801100ba0ce401a8003023e304c6e38aa5044e01fc00d401180ba0ce401a8003002200ec0ab83d91b8e005c7538251022e007200bc00300ba0ce4008803b02ae0f646e380c901aa003c94a8b870536394400b828f1971005e25c800323fa41f45bf401180ba035400783390006009c13a80171b8e1abc5528011044e0fa403f8c94802f00d402e80d5001e12e40018621035a1ba43988029004e1b8437680230696007c03380170a8e083c010402780ba03540078339006a000c00e8027049e371c3578aa5044e3254816861c805318840378bfb0e3e0c1a013c035014a093c69a40219d3206f4710401181aa0af4627902d0cfd000e01481d90042002c013800301aa00ac19c801d03c20a0c007800d1d4600449b2402b83b201e4015805100520084005875300d200ec01a828310e62e1c675402b81aa000c106402980f2000c0148021006a046408981d926f601440b48117005a047c0158623005e033c02e402f872e233c67d914e805b016402f402b80b2047c092862310a60aa467d80468053009c00180c6804300d40cc81d90052078401680510042007408b829302d2016c90892bb02e604fc67d402180a201a401d8021021500a601a81d900521d4c05b804b00a201a401d810b0896311a014c00d03b2) (ReplayFast.packedGroup 1 0x5d001a00140758007003a00d4002800303320b04033806105ce0acc33380010096))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26564 : (runProg 6 (evenMask 217) (s26564,get4 s26564 0) p26564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h40 h46 h48 h68 h72 h76 h82 h86 h88 h90 h94 h102 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s26564 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4042 u72 72) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1057 86),(R Z5275 u124 124),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2180,(R (R Z6394 u24 24) u88 88),Z2180,Z2180⟩,⟨Z3087,(R Z7271 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z238 65),(R Z4480 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1403,(R Z5543 u90 90),Z1403,Z1403⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z6672,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨(R u127 Z3263 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4778 u72 72),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1733,Z5751,Z1733,Z1733⟩,⟨Z2671,(R Z7020 u40 40),Z2671,Z2671⟩,⟨Z3560,(R Z7605 u40 40),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5113 u90 90) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1950 u40 40) u46 46),Z6148,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7154 u40 40) u46 46),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3764,(R Z7754 u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4180,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1180 u88 88),(R Z5310 u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2236 u108 108),(R Z6432 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3162 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4520 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u94 Z1478 94),(R Z5585 u90 90),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2535 113),(R Z6904 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R (R (R Z7527 u24 24) u46 46) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4820 u72 72) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1788,(R (R Z5800 u102 102) u124 124),Z1788,Z1788⟩,⟨(R u49 Z2719 49),(R (R Z7046 u40 40) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3617,(R Z7626 u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5158 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2028,(R Z6194 u82 82),Z2028,Z2028⟩,⟨(R u49 Z2914 49),(R (R Z7184 u46 46) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3830,(R Z7788 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4322,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1287,(R Z5462 u124 124),Z1287,Z1287⟩,⟨(R (R Z2317 u46 46) u47 47),Z6488,(R (R Z2317 u46 46) u47 47),(R (R Z2317 u46 46) u47 47)⟩,⟨(R u94 Z3213 94),Z7359,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4584 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5658,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2568 113),(R (R (R Z6955 u24 24) u46 46) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3395,(R (R (R Z7549 u24 24) u40 40) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R (R Z4869 u72 72) u102 102),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z1832,Z6040,Z1832,Z1832⟩,⟨(R Z2777 u22 22),(R (R (R Z7091 u24 24) u46 46) u88 88),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3661,(R Z7663 u46 46),Z3661,Z3661⟩⟩,⟨⟨Z943,(R Z5225 u90 90),Z943,Z943⟩,⟨Z2113,Z6244,Z2113,Z2113⟩,⟨Z2971,(R (R (R Z7213 u24 24) u82 82) u88 88),Z2971,Z2971⟩,⟨Z3874,(R (R (R Z7823 u40 40) u46 46) u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),(R Z4400 u90 90),(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1370,(R Z5522 u90 90),Z1370,Z1370⟩,⟨Z2381,(R Z6586 u46 46),Z2381,Z2381⟩,⟨(R u63 Z3241 63),Z7432,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4704 u124 124),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1631 u24 24),(R Z5720 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2624 113),(R Z6997 u46 46),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3488,(R (R Z7565 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z728 15),(R Z5071 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1896,(R Z6104 u82 82),Z1896,Z1896⟩,⟨(R u63 Z2824 63),Z7131,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3703,Z7686,Z3703,Z3703⟩⟩,⟨⟨Z985,Z5247,Z985,Z985⟩,⟨Z2144,(R (R Z6362 u24 24) u88 88),Z2144,Z2144⟩,⟨(R (R Z3015 u90 90) u124 124),(R (R Z7234 u46 46) u82 82),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩,⟨(R Z3990 u72 72),(R Z7847 u108 108),(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4124,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R Z5280 u102 102),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨(R Z2184 u108 108),Z6402,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3093,(R (R Z7284 u82 82) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z256,Z4492,Z256,Z256⟩,⟨Z1412,(R Z5550 u90 90),Z1412,Z1412⟩,⟨(R u49 Z2518 49),(R Z6686 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7504 u24 24) u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4799 u72 72) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1737,(R Z5758 u102 102),Z1737,Z1737⟩,⟨Z2686,(R Z7028 u108 108),Z2686,Z2686⟩,⟨Z3582,Z7609,Z3582,Z3582⟩⟩,⟨⟨Z758,Z5128,Z758,Z758⟩,⟨(R (R Z2001 u40 40) u47 47),Z6158,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2888,Z7160,Z2888,Z2888⟩,⟨Z3771,(R Z7761 u108 108),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4197 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1239,(R Z5420 u90 90),Z1239,Z1239⟩,⟨Z2241,Z6446,Z2241,Z2241⟩,⟨(R u127 Z3166 127),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4532,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 Z1482 94),(R Z5599 u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2540 113),(R (R Z6912 u82 82) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R (R (R Z7532 u24 24) u40 40) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z646 79),(R Z4827 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1799,(R (R Z5816 u102 102) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2733 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3632,Z7644,Z3632,Z3632⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5165,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R Z6208 u40 40) u82 82),(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨(R u49 Z2932 49),(R Z7189 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3843,(R (R Z7799 u40 40) u46 46),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4364 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1296,(R Z5475 u102 102),Z1296,Z1296⟩,⟨Z2327,Z6538,Z2327,Z2327⟩,⟨Z3217,(R Z7392 u46 46),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z440 65),(R Z4618 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5690,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2573 113),Z6959,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3417,(R (R (R Z7553 u24 24) u46 46) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u94 Z705 94),(R Z4886 u72 72),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u68 Z1848 68),Z6052,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u86 Z2783 86),Z7097,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3671,(R Z7670 u40 40),Z3671,Z3671⟩⟩,⟨⟨Z952,(R Z5229 u90 90),Z952,Z952⟩,⟨Z2121,Z6272,Z2121,Z2121⟩,⟨Z2981,(R Z7219 u82 82),Z2981,Z2981⟩,⟨Z3879,(R (R Z7827 u40 40) u46 46),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),(R Z4411 u90 90),(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨Z1382,(R Z5529 u90 90),Z1382,Z1382⟩,⟨(R (R Z2396 u102 102) u112 112),Z6600,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3250 127),(R Z7463 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4753 u72 72),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1659,Z5729,Z1659,Z1659⟩,⟨(R u113 Z2635 113),(R Z7002 u40 40),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,(R Z7573 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5093 u102 102),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1918 u102 102),(R (R Z6116 u24 24) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),Z7135,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3719,(R Z7737 u46 46),Z3719,Z3719⟩⟩,⟨⟨(R u68 Z1006 68),Z5255,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2151,(R (R Z6370 u24 24) u88 88),Z2151,Z2151⟩,⟨(R u63 Z3024 63),(R Z7249 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4142,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1153 u24 24),Z5292,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,Z6414,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R (R Z7289 u46 46) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4508 u124 124),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1425,(R (R (R Z5557 u90 90) u102 102) u124 124),Z1425,Z1425⟩,⟨(R u113 Z2527 113),Z6710,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7508 u24 24) u46 46) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4811 u72 72) u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1760 u102 102),(R Z5772 u124 124),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2696,(R Z7032 u46 46),Z2696,Z2696⟩,⟨Z3591,(R (R Z7614 u40 40) u46 46),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z766 15),Z5145,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2007,(R Z6172 u82 82),Z2007,Z2007⟩,⟨Z2899,(R Z7166 u108 108),Z2899,Z2899⟩,⟨Z3794,(R Z7765 u46 46),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4206,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1273,(R Z5430 u90 90),Z1273,Z1273⟩,⟨(R u48 Z2248 48),Z6464,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3198 u46 46),(R (R Z7319 u24 24) u88 88),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R Z349 u72 72),Z4544,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1499,Z5607,Z1499,Z1499⟩,⟨(R u49 Z2544 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3328,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4850 u72 72) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1813,(R Z5850 u124 124),Z1813,Z1813⟩,⟨(R u113 Z2744 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3639,(R Z7648 u46 46),Z3639,Z3639⟩⟩,⟨⟨(R Z889 u22 22),(R Z5208 u90 90),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R Z6218 u46 46) u82 82),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨(R u113 Z2947 113),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3854,Z7805,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4376 u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1303,Z5493,Z1303,Z1303⟩,⟨Z2339,(R Z6552 u108 108),Z2339,Z2339⟩,⟨(R u94 Z3221 94),(R (R Z7401 u24 24) u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u65 Z449 65),Z4649,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5710,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6977 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3452,(R (R (R (R Z7557 u24 24) u46 46) u88 88) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u94 Z711 94),Z5058,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u68 Z1857 68),Z6068,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u86 Z2794 86),Z7101,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3680,Z7676,Z3680,Z3680⟩⟩,⟨⟨Z965,Z5235,Z965,Z965⟩,⟨Z2131,(R (R Z6294 u24 24) u88 88),Z2131,Z2131⟩,⟨Z2989,(R (R Z7223 u46 46) u82 82),Z2989,Z2989⟩,⟨Z3886,(R (R Z7833 u46 46) u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4426,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1392,(R Z5534 u90 90),Z1392,Z1392⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z6636 u40 40) u108 108),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3254 127),(R Z7483 u46 46),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4761 u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5736 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2654,Z7010,Z2654,Z2654⟩,⟨Z3505,(R Z7592 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z745 79),Z5101,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,Z6130,Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z7144,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3739,Z7742,Z3739,Z3739⟩⟩,⟨⟨Z1037,Z5261,Z1037,Z1037⟩,⟨(R Z2162 u46 46),(R (R Z6378 u24 24) u88 88),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u127 Z3056 127),(R Z7255 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4010 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4160,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1171,Z5300,Z1171,Z1171⟩,⟨(R Z2212 u47 47),(R Z6424 u40 40),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3140 63),(R (R Z7293 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z300,Z4516,Z300,Z300⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5569 u90 90),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u113 Z2531 113),(R Z6896 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R (R Z4815 u72 72) u90 90),(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨Z1765,(R Z5788 u124 124),Z1765,Z1765⟩,⟨Z2700,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2700,Z2700⟩,⟨Z3613,(R Z7619 u46 46),Z3613,Z3613⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5150,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2016,(R Z6182 u82 82),Z2016,Z2016⟩,⟨(R Z2909 u88 88),Z7172,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3816,(R Z7771 u108 108),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4246 u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1282 u90 90),Z5454,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u48 Z2259 48),(R Z6476 u108 108),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3208,(R Z7339 u46 46),Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),(R Z4548 u124 124),(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z5623 u102 102) u124 124),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2548 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3378,(R (R Z7545 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z669,(R Z4858 u72 72),Z669,Z669⟩,⟨Z1818,(R (R Z5898 u24 24) u88 88),Z1818,Z1818⟩,⟨Z2755,(R (R Z7087 u24 24) u88 88),Z2755,Z2755⟩,⟨Z3647,Z7658,Z3647,Z3647⟩⟩,⟨⟨Z934,Z5221,Z934,Z934⟩,⟨Z2107,(R Z6230 u82 82),Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3864,(R Z7810 u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4388 u90 90) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,(R Z5511 u90 90),Z1343,Z1343⟩,⟨Z2344,Z6568,Z2344,Z2344⟩,⟨(R u63 Z3232 63),Z7424,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z459,(R Z4668 u124 124),Z459,Z459⟩,⟨Z1606,Z5716,Z1606,Z1606⟩,⟨(R u49 Z2610 49),Z6992,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R (R (R Z7561 u24 24) u46 46) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z715,Z5062,Z715,Z715⟩,⟨Z1871,(R Z6086 u46 46),Z1871,Z1871⟩,⟨(R u63 Z2814 63),Z7106,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3686,(R Z7682 u46 46),Z3686,Z3686⟩⟩,⟨⟨Z970,Z5241,Z970,Z970⟩,⟨Z2136,(R (R Z6350 u24 24) u88 88),Z2136,Z2136⟩,⟨Z3008,(R Z7229 u82 82),Z3008,Z3008⟩,⟨(R Z3978 u72 72),Z7841,(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4464 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1396,(R Z5539 u90 90),Z1396,Z1396⟩,⟨(R u48 (R (R (R Z2475 u40 40) u46 46) u47 47) 48),(R Z6656 u108 108),(R u48 (R (R (R Z2475 u40 40) u46 46) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u46 46) u47 47) 48)⟩,⟨(R u127 Z3259 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z512,(R Z4773 u72 72),Z512,Z512⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5742,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2666,(R Z7016 u40 40),Z2666,Z2666⟩,⟨Z3525,(R Z7600 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5106 u90 90) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1943,Z6138,Z1943,Z1943⟩,⟨Z2859,(R Z7148 u46 46),Z2859,Z2859⟩,⟨Z3760,Z7747,Z3760,Z3760⟩⟩,⟨⟨(R Z1048 u22 22),Z5267,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2170,(R (R (R Z6386 u24 24) u46 46) u88 88),Z2170,Z2170⟩,⟨(R u127 Z3063 127),(R (R Z7267 u82 82) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4030 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4044 u72 72) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1064,Z5276,Z1064,Z1064⟩,⟨Z2181,(R (R Z6396 u24 24) u88 88),Z2181,Z2181⟩,⟨Z3088,(R (R (R Z7274 u40 40) u46 46) u82 82),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z239 65),Z4482,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1405,(R Z5544 u90 90),Z1405,Z1405⟩,⟨(R u49 Z2509 49),(R Z6678 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,(R (R Z7500 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4781 u72 72),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1734,(R Z5752 u124 124),Z1734,Z1734⟩,⟨Z2679,Z7024,Z2679,Z2679⟩,⟨Z3572,Z7606,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z754 79),(R Z5114 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1977,(R Z6150 u108 108),Z1977,Z1977⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7157 u40 40),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3765,(R Z7755 u46 46),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4184 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1181,Z5311,Z1181,Z1181⟩,⟨(R Z2237 u108 108),(R Z6434 u46 46),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4522,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u94 Z1479 94),(R (R Z5586 u90 90) u124 124),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2536 113),(R Z6905 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R (R Z7528 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4823 u72 72) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1789,(R Z5801 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2727 113),(R (R Z7048 u82 82) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3618,(R Z7627 u46 46),Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5159 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,(R Z6196 u82 82),Z2029,Z2029⟩,⟨(R u49 Z2920 49),(R Z7186 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3831,(R Z7790 u108 108),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4326,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1290,Z5463,Z1290,Z1290⟩,⟨(R (R Z2318 u46 46) u47 47),Z6490,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3214,Z7361,Z3214,Z3214⟩⟩,⟨⟨(R u1 Z426 1),(R Z4596 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1542 94),(R Z5661 u124 124),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2569 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3397,(R (R (R Z7550 u24 24) u40 40) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R (R Z4870 u72 72) u102 102),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R (R Z1843 u4 4) u40 40),Z6042,(R (R Z1843 u4 4) u40 40),(R (R Z1843 u4 4) u40 40)⟩,⟨(R Z2778 u22 22),(R (R Z7092 u24 24) u88 88),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3665,Z7664,Z3665,Z3665⟩⟩,⟨⟨Z948,(R (R Z5226 u90 90) u102 102),Z948,Z948⟩,⟨Z2115,Z6248,Z2115,Z2115⟩,⟨Z2972,(R (R (R Z7214 u24 24) u82 82) u88 88),Z2972,Z2972⟩,⟨Z3875,(R (R Z7824 u40 40) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),(R Z4402 u90 90),(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1371,(R (R Z5523 u90 90) u102 102),Z1371,Z1371⟩,⟨Z2384,(R Z6588 u46 46),Z2384,Z2384⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7444,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z482 u12 12),Z4726,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u94 Z1644 94),(R Z5722 u102 102),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2632 113),Z6998,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,(R (R Z7566 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z731 15),Z5072,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1911,Z6108,Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R Z7132 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3706,Z7687,Z3706,Z3706⟩⟩,⟨⟨(R (R Z995 u4 4) u24 24),Z5248,(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z2145,(R (R Z6364 u24 24) u88 88),Z2145,Z2145⟩,⟨(R Z3016 u90 90),(R Z7235 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨(R (R Z3994 u72 72) u90 90),(R Z7848 u108 108),(R (R Z3994 u72 72) u90 90),(R (R Z3994 u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4134 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z5282 u102 102),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R Z2185 u108 108),Z6404,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3094,(R (R Z7286 u82 82) u108 108),Z3094,Z3094⟩⟩,⟨⟨Z258,Z4496,Z258,Z258⟩,⟨(R Z1417 u12 12),(R (R Z5552 u90 90) u102 102),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R u49 Z2524 49),(R Z6688 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),(R (R (R Z7505 u24 24) u40 40) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4802 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1752,(R (R Z5759 u102 102) u124 124),Z1752,Z1752⟩,⟨Z2692,(R Z7029 u108 108),Z2692,Z2692⟩,⟨Z3585,Z7611,Z3585,Z3585⟩⟩,⟨⟨(R u15 Z760 15),Z5138,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6162,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2891,Z7161,Z2891,Z2891⟩,⟨Z3773,(R Z7762 u108 108),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z35,(R Z4198 u90 90),Z35,Z35⟩,⟨Z1242,(R Z5421 u90 90),Z1242,Z1242⟩,⟨(R u48 Z2243 48),Z6448,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3175,(R (R (R Z7316 u24 24) u46 46) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z343 79),Z4534,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1490,Z5601,Z1490,Z1490⟩,⟨Z2541,(R Z6914 u82 82),Z2541,Z2541⟩,⟨Z3325,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z647 79),(R Z4828 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1808,(R Z5821 u124 124),Z1808,Z1808⟩,⟨(R u113 Z2738 113),Z7060,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3633,(R Z7645 u40 40),Z3633,Z3633⟩⟩,⟨⟨(R Z886 u22 22),Z5175,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z6212 u82 82),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u113 Z2940 113),(R (R Z7197 u82 82) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3847,(R Z7800 u40 40),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4366,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1297,(R Z5478 u102 102),Z1297,Z1297⟩,⟨Z2328,(R Z6544 u40 40),Z2328,Z2328⟩,⟨(R u94 Z3218 94),Z7395,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4620 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5691 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),Z6972,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,(R (R Z7554 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨Z706,(R (R Z4887 u72 72) u124 124),Z706,Z706⟩,⟨(R u68 Z1851 68),Z6054,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u86 Z2788 86),Z7098,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3672,(R Z7671 u40 40),Z3672,Z3672⟩⟩,⟨⟨Z960,(R Z5230 u90 90),Z960,Z960⟩,⟨Z2122,(R Z6276 u108 108),Z2122,Z2122⟩,⟨Z2983,(R (R Z7220 u40 40) u82 82),Z2983,Z2983⟩,⟨Z3880,(R (R Z7828 u40 40) u46 46),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z194,(R Z4418 u90 90),Z194,Z194⟩,⟨Z1388,(R (R Z5530 u90 90) u124 124),Z1388,Z1388⟩,⟨(R Z2397 u112 112),(R Z6612 u108 108),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3251 127),Z7476,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4754 u72 72) u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5730 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),(R Z7004 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,(R Z7574 u46 46),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z742 79),Z5095,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),Z6118,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),Z7136,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3729,Z7739,Z3729,Z3729⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5256 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2152,(R (R Z6372 u24 24) u88 88),Z2152,Z2152⟩,⟨(R u63 Z3025 63),(R (R Z7252 u82 82) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4004 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4146,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1154 u24 24),Z5295,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,Z6416,Z2191,Z2191⟩,⟨(R u63 Z3128 63),(R Z7290 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u86 Z281 86),Z4510,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u76 Z1426 76),(R (R Z5558 u90 90) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2528 113),(R Z6884 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7509 u24 24) u88 88),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z4812 u72 72),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨(R Z1761 u102 102),Z5773,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2697 u124 124),Z7035,(R Z2697 u124 124),(R Z2697 u124 124)⟩,⟨Z3593,(R Z7615 u40 40),Z3593,Z3593⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5146 u124 124),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2009,(R (R (R Z6177 u24 24) u82 82) u88 88),Z2009,Z2009⟩,⟨Z2902,(R Z7167 u46 46),Z2902,Z2902⟩,⟨Z3797,Z7766,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4210,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1274,Z5432,Z1274,Z1274⟩,⟨Z2250,(R Z6468 u40 40),Z2250,Z2250⟩,⟨(R (R Z3200 u30 30) u46 46),Z7320,(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R Z4545 u124 124),(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5608 u102 102),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2545 49),Z6931,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3335,(R (R (R Z7542 u24 24) u46 46) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z658 79),(R Z4852 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1814,Z5851,Z1814,Z1814⟩,⟨(R u113 Z2745 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3641,Z7650,Z3641,Z3641⟩⟩,⟨⟨Z917,(R Z5213 u102 102),Z917,Z917⟩,⟨Z2083,(R (R Z6220 u46 46) u82 82),Z2083,Z2083⟩,⟨(R u113 Z2952 113),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3860,Z7806,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4378 u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1304,(R Z5506 u124 124),Z1304,Z1304⟩,⟨Z2341,Z6558,Z2341,Z2341⟩,⟨(R u94 Z3222 94),(R (R (R Z7404 u24 24) u40 40) u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u65 Z450 65),Z4652,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5711,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6978 u46 46),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3454,(R (R (R Z7558 u24 24) u88 88) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z712,(R Z5059 u90 90),Z712,Z712⟩,⟨(R u68 Z1860 68),Z6080,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u86 Z2797 86),(R Z7102 u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3682,Z7677,Z3682,Z3682⟩⟩,⟨⟨Z966,Z5236,Z966,Z966⟩,⟨Z2133,Z6310,Z2133,Z2133⟩,⟨Z2990,(R Z7224 u82 82),Z2990,Z2990⟩,⟨Z3927,(R Z7835 u108 108),Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4436 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1393,(R Z5535 u90 90),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6640 u40 40) u46 46),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4765 u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5737,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2660,(R Z7011 u108 108),Z2660,Z2660⟩,⟨Z3510,Z7596,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z746 79),(R Z5103 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1930,Z6132,Z1930,Z1930⟩,⟨(R u127 Z2850 127),(R Z7145 u40 40),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3756,(R Z7743 u108 108),Z3756,Z3756⟩⟩,⟨⟨Z1038,Z5262,Z1038,Z1038⟩,⟨Z2167,(R (R Z6380 u24 24) u88 88),Z2167,Z2167⟩,⟨(R u127 Z3057 127),(R Z7256 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4012 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4168,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1176 u88 88),(R Z5301 u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2214 u47 47),Z6426,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3151 127),Z7297,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4517 u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1447,(R Z5571 u90 90),Z1447,Z1447⟩,⟨(R u113 Z2532 113),Z6898,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3294 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4816 u72 72) u90 90),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1770,(R Z5789 u102 102),Z1770,Z1770⟩,⟨(R u49 Z2705 49),(R Z7040 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3614,Z7620,Z3614,Z3614⟩⟩,⟨⟨Z811,(R Z5155 u124 124),Z811,Z811⟩,⟨Z2024,(R Z6184 u82 82),Z2024,Z2024⟩,⟨(R Z2910 u88 88),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3823,Z7774,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4248 u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1283 u90 90),(R Z5455 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2266 u12 12),(R Z6480 u46 46),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3209,Z7341,Z3209,Z3209⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z4550,(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5636 u124 124),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2549 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,(R (R (R Z7546 u24 24) u40 40) u88 88),Z3380,Z3380⟩⟩,⟨⟨Z671,(R (R Z4859 u72 72) u102 102),Z671,Z671⟩,⟨Z1820,Z5902,Z1820,Z1820⟩,⟨Z2761,(R (R (R Z7088 u24 24) u40 40) u88 88),Z2761,Z2761⟩,⟨Z3649,Z7659,Z3649,Z3649⟩⟩,⟨⟨Z935,(R Z5222 u90 90),Z935,Z935⟩,⟨Z2108,(R Z6232 u82 82),Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3866,(R Z7811 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4392 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1364,(R Z5514 u90 90),Z1364,Z1364⟩,⟨Z2345,(R Z6576 u40 40),Z2345,Z2345⟩,⟨(R u63 Z3234 63),Z7426,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z465,Z4676,Z465,Z465⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5717 u102 102),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2621 113),(R Z6994 u40 40),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3460,(R (R (R Z7562 u24 24) u46 46) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u94 Z716 94),(R Z5064 u102 102),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1873,Z6098,Z1873,Z1873⟩,⟨(R u63 Z2815 63),(R Z7111 u40 40),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3697,(R Z7683 u46 46),Z3697,Z3697⟩⟩,⟨⟨Z972,Z5244,Z972,Z972⟩,⟨Z2138,(R (R Z6352 u24 24) u88 88),Z2138,Z2138⟩,⟨(R Z3012 u124 124),(R Z7230 u82 82),(R Z3012 u124 124),(R Z3012 u124 124)⟩,⟨(R Z3980 u72 72),(R (R Z7843 u46 46) u108 108),(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4468,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1398,(R (R Z5540 u90 90) u124 124),Z1398,Z1398⟩,⟨(R u48 (R (R (R Z2476 u40 40) u46 46) u47 47) 48),(R Z6660 u46 46),(R u48 (R (R (R Z2476 u40 40) u46 46) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u46 46) u47 47) 48)⟩,⟨(R u127 Z3260 127),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4774 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1712,(R Z5745 u124 124),Z1712,Z1712⟩,⟨Z2667,(R (R Z7017 u40 40) u108 108),Z2667,Z2667⟩,⟨Z3536,(R Z7601 u46 46),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z750 79),(R Z5108 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z6142 u40 40),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z2860,Z7149,Z2860,Z2860⟩,⟨Z3761,(R (R Z7749 u40 40) u108 108),Z3761,Z3761⟩⟩,⟨⟨(R u86 Z1051 86),(R Z5268 u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2171,(R (R (R Z6388 u24 24) u46 46) u88 88),Z2171,Z2171⟩,⟨(R Z3068 u124 124),(R (R Z7268 u46 46) u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩,(R Z4032 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4046 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1075,(R Z5278 u102 102),Z1075,Z1075⟩,⟨Z2182,(R (R Z6398 u24 24) u88 88),Z2182,Z2182⟩,⟨Z3091,(R (R Z7277 u40 40) u82 82),Z3091,Z3091⟩⟩,⟨⟨Z247,Z4484,Z247,Z247⟩,⟨Z1407,(R Z5545 u90 90),Z1407,Z1407⟩,⟨(R u49 Z2510 49),(R Z6682 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),(R (R Z7502 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4782 u72 72) u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1735,(R Z5754 u102 102),Z1735,Z1735⟩,⟨Z2680,Z7025,Z2680,Z2680⟩,⟨Z3575,(R Z7607 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z755 79),Z5117,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1989,(R Z6152 u108 108),Z1989,Z1989⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7158 u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3767,Z7757,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4186,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1235,(R Z5312 u124 124),Z1235,Z1235⟩,⟨(R Z2238 u108 108),Z6438,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3164 127),(R (R (R Z7313 u24 24) u40 40) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4524,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 Z1480 94),(R Z5589 u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2537 113),(R Z6907 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R (R Z7529 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4824 u72 72) u90 90) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1796,(R (R Z5805 u102 102) u124 124),Z1796,Z1796⟩,⟨(R u113 Z2731 113),(R Z7050 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3619,(R Z7629 u46 46),Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5162 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2062,(R Z6200 u82 82),Z2062,Z2062⟩,⟨(R u49 Z2921 49),(R Z7187 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3832,(R Z7797 u40 40),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z88,Z4328,Z88,Z88⟩,⟨Z1291,(R Z5471 u124 124),Z1291,Z1291⟩,⟨(R (R Z2319 u46 46) u47 47),Z6492,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3215,(R Z7372 u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z434 65),(R Z4600 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5663 u102 102),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2570 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3399,(R (R (R Z7551 u24 24) u40 40) u88 88),Z3399,Z3399⟩⟩,⟨⟨Z702,(R (R (R Z4874 u72 72) u102 102) u124 124),Z702,Z702⟩,⟨Z1845,(R (R Z6046 u24 24) u88 88),Z1845,Z1845⟩,⟨(R Z2779 u22 22),(R (R Z7093 u24 24) u88 88),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3668,Z7665,Z3668,Z3668⟩⟩,⟨⟨Z949,(R Z5227 u90 90),Z949,Z949⟩,⟨Z2116,Z6256,Z2116,Z2116⟩,⟨Z2977,(R Z7217 u82 82),Z2977,Z2977⟩,⟨Z3876,(R (R Z7825 u40 40) u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R Z4409 u90 90),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1375,(R Z5525 u90 90),Z1375,Z1375⟩,⟨Z2393,Z6594,Z2393,Z2393⟩,⟨(R u127 Z3248 127),(R Z7448 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4732 u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u94 Z1645 94),(R (R Z5723 u102 102) u124 124),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2633 113),Z7000,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,Z7569,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z732 15),(R Z5088 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1912,Z6110,Z1912,Z1912⟩,⟨(R u127 Z2834 127),(R Z7133 u46 46),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3708,Z7733,Z3708,Z3708⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5249 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2146,(R (R Z6366 u24 24) u88 88),Z2146,Z2146⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z7236 u82 82),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩,⟨(R (R Z3996 u72 72) u90 90),(R Z7849 u46 46),(R (R Z3996 u72 72) u90 90),(R (R Z3996 u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4136 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z5283 u102 102) u124 124),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R Z2186 u108 108),Z6410,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3096,(R (R Z7287 u46 46) u82 82),Z3096,Z3096⟩⟩,⟨⟨Z262,Z4502,Z262,Z262⟩,⟨(R Z1418 u12 12),(R (R Z5553 u90 90) u102 102),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u113 Z2525 113),(R Z6690 u46 46),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4804 u72 72) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1758,(R Z5760 u102 102),Z1758,Z1758⟩,⟨(R Z2694 u124 124),(R Z7030 u108 108),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3587,(R Z7612 u40 40),Z3587,Z3587⟩⟩,⟨⟨(R u15 Z761 15),(R Z5139 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2004,Z6166,Z2004,Z2004⟩,⟨Z2896,(R (R Z7163 u46 46) u108 108),Z2896,Z2896⟩,⟨Z3774,(R Z7763 u46 46),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4199 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1248,(R (R Z5422 u90 90) u102 102),Z1248,Z1248⟩,⟨Z2245,Z6454,Z2245,Z2245⟩,⟨Z3177,(R (R Z7317 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z344 79),Z4536,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1491,Z5605,Z1491,Z1491⟩,⟨(R u49 Z2542 49),(R Z6915 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,(R (R Z7536 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4836 u72 72) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1809,Z5822,Z1809,Z1809⟩,⟨(R u113 Z2739 113),Z7065,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3635,Z7646,Z3635,Z3635⟩⟩,⟨⟨(R Z887 u22 22),(R Z5176 u124 124),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R Z6214 u82 82) u108 108),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R u113 Z2943 113),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3848,(R Z7801 u40 40),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4372 u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1298,(R (R Z5479 u102 102) u124 124),Z1298,Z1298⟩,⟨Z2329,Z6546,Z2329,Z2329⟩,⟨(R u94 Z3219 94),Z7396,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4644 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5692,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2593 u82 82),Z6974,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3420,(R (R Z7555 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u94 Z707 94),(R Z4888 u72 72),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u68 Z1854 68),Z6056,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2790,Z7099,Z2790,Z2790⟩,⟨Z3675,(R Z7672 u40 40),Z3675,Z3675⟩⟩,⟨⟨Z961,(R Z5232 u90 90),Z961,Z961⟩,⟨Z2128,(R Z6280 u46 46),Z2128,Z2128⟩,⟨Z2984,(R Z7221 u82 82),Z2984,Z2984⟩,⟨Z3881,(R (R Z7829 u40 40) u46 46),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4420 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1389,(R Z5532 u90 90),Z1389,Z1389⟩,⟨(R (R Z2398 u102 102) u112 112),Z6626,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3252 127),(R (R Z7479 u46 46) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4757 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5731,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,Z7007,Z2645,Z2645⟩,⟨Z3498,Z7575,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z743 79),Z5099,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),Z6120,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),(R Z7140 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3733,Z7740,Z3733,Z3733⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),Z5258,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2156,(R (R (R Z6374 u24 24) u40 40) u88 88),Z2156,Z2156⟩,⟨(R u63 Z3036 63),(R (R Z7253 u46 46) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4006 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4148,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1167,(R Z5296 u124 124),Z1167,Z1167⟩,⟨(R Z2210 u47 47),Z6418,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3136 63),(R Z7291 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u86 Z290 86),Z4512,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u76 Z1428 76),(R Z5560 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2529 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),(R (R Z7510 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R (R Z4813 u72 72) u90 90),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1762,(R Z5777 u124 124),Z1762,Z1762⟩,⟨(R Z2698 u124 124),Z7036,(R Z2698 u124 124),(R Z2698 u124 124)⟩,⟨Z3595,(R Z7617 u40 40),Z3595,Z3595⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5147,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2010,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2010,Z2010⟩,⟨(R Z2907 u88 88),(R Z7168 u46 46),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3810,Z7767,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4230,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1277,(R Z5441 u124 124),Z1277,Z1277⟩,⟨(R u48 Z2253 48),Z6472,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3201 u30 30) u46 46),Z7331,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R Z4546 u124 124),(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨(R u94 Z1529 94),(R Z5615 u124 124),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2546 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3341,(R (R Z7543 u24 24) u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z659 79),(R Z4856 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1815,(R Z5852 u124 124),Z1815,Z1815⟩,⟨Z2750,(R (R Z7085 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3642,Z7651,Z3642,Z3642⟩⟩,⟨⟨Z922,Z5215,Z922,Z922⟩,⟨Z2084,(R Z6222 u82 82),Z2084,Z2084⟩,⟨(R u113 Z2953 113),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3861,(R (R Z7808 u46 46) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4380 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1308,(R Z5508 u124 124),Z1308,Z1308⟩,⟨Z2342,Z6562,Z2342,Z2342⟩,⟨(R u94 Z3223 94),(R (R (R Z7407 u24 24) u46 46) u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u65 Z452 65),Z4661,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5712,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2606 49),Z6980,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3455,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u94 Z713 94),Z5060,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u68 Z1863 68),(R Z6082 u108 108),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2800 u102 102),(R Z7103 u46 46),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3683,(R Z7680 u108 108),Z3683,Z3683⟩⟩,⟨⟨Z967,Z5237,Z967,Z967⟩,⟨Z2134,Z6326,Z2134,Z2134⟩,⟨Z2991,(R Z7226 u82 82),Z2991,Z2991⟩,⟨Z3930,(R Z7836 u108 108),Z3930,Z3930⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4458,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1394,(R Z5536 u90 90),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6652 u40 40),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4769 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5740,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2664,(R Z7012 u46 46),Z2664,Z2664⟩,⟨Z3517,(R Z7598 u40 40),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z747 79),(R Z5104 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1931,Z6134,Z1931,Z1931⟩,⟨(R u127 Z2852 127),Z7146,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3758,(R Z7744 u46 46),Z3758,Z3758⟩⟩,⟨⟨(R Z1044 u22 22),Z5265,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2168,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2168,Z2168⟩,⟨(R u127 Z3061 127),(R (R Z7260 u82 82) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4020 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4172,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1177 u88 88),Z5302,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2229,Z6428,Z2229,Z2229⟩,⟨(R u127 Z3152 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4518 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1470 u30 30),(R Z5572 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2533 113),Z6900,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3299 127),(R (R (R Z7524 u24 24) u40 40) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z618,(R (R (R Z4817 u72 72) u90 90) u102 102),Z618,Z618⟩,⟨Z1785,(R Z5796 u102 102),Z1785,Z1785⟩,⟨(R u49 Z2706 49),(R Z7043 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3615,Z7622,Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5156,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2025,(R Z6186 u82 82),Z2025,Z2025⟩,⟨(R Z2911 u88 88),(R Z7175 u82 82),(R Z2911 u88 88),(R Z2911 u88 88)⟩,⟨Z3826,(R Z7782 u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4314 u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1285 u90 90),Z5457,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2295,Z6482,Z2295,Z2295⟩,⟨(R u94 Z3210 94),Z7342,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z406,Z4552,Z406,Z406⟩,⟨(R u94 Z1536 94),Z5653,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2550 49),(R (R (R Z6952 u24 24) u40 40) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3392,(R (R (R (R Z7547 u24 24) u40 40) u88 88) u108 108),Z3392,Z3392⟩⟩,⟨⟨Z676,(R Z4861 u72 72),Z676,Z676⟩,⟨Z1821,Z6030,Z1821,Z1821⟩,⟨Z2767,(R (R Z7089 u24 24) u88 88),Z2767,Z2767⟩,⟨Z3651,(R Z7660 u40 40),Z3651,Z3651⟩⟩,⟨⟨Z940,(R Z5223 u90 90),Z940,Z940⟩,⟨Z2110,(R (R Z6238 u24 24) u88 88),Z2110,Z2110⟩,⟨Z2961,(R (R (R (R Z7211 u24 24) u46 46) u82 82) u88 88),Z2961,Z2961⟩,⟨Z3868,(R Z7813 u46 46),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4397 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1366,(R Z5518 u90 90),Z1366,Z1366⟩,⟨Z2347,Z6580,Z2347,Z2347⟩,⟨(R u63 Z3237 63),(R Z7429 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z476,(R Z4688 u124 124),Z476,Z476⟩,⟨(R Z1629 u30 30),(R Z5718 u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2622 113),Z6995,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,(R (R (R Z7563 u24 24) u46 46) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u94 Z717 94),Z5066,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1886,Z6100,Z1886,Z1886⟩,⟨(R u63 Z2820 63),Z7115,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3699,(R Z7684 u46 46),Z3699,Z3699⟩⟩,⟨⟨Z974,(R Z5245 u124 124),Z974,Z974⟩,⟨Z2139,(R (R Z6354 u24 24) u88 88),Z2139,Z2139⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z7231 u40 40) u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,⟨(R Z3982 u72 72),(R (R Z7844 u46 46) u108 108),(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4470,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1399,(R Z5541 u90 90),Z1399,Z1399⟩,⟨(R u48 (R (R Z2477 u46 46) u47 47) 48),Z6662,(R u48 (R (R Z2477 u46 46) u47 47) 48),(R u48 (R (R Z2477 u46 46) u47 47) 48)⟩,⟨(R u127 Z3261 127),(R (R (R Z7497 u24 24) u46 46) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4775 u72 72) u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1723,Z5746,Z1723,Z1723⟩,⟨Z2668,(R (R Z7018 u40 40) u46 46),Z2668,Z2668⟩,⟨Z3553,Z7602,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z751 79),(R Z5109 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z6144 u40 40),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z2870,Z7150,Z2870,Z2870⟩,⟨Z3762,(R (R Z7750 u40 40) u46 46),Z3762,Z3762⟩⟩,⟨⟨(R u86 Z1052 86),Z5270,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2172,(R (R Z6390 u24 24) u88 88),Z2172,Z2172⟩,⟨Z3085,(R Z7269 u82 82),Z3085,Z3085⟩,(R Z4038 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4048 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z5279 u102 102),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R Z2183 u108 108),(R (R Z6400 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3092,(R (R (R Z7283 u46 46) u82 82) u108 108),Z3092,Z3092⟩⟩,⟨⟨Z249,Z4488,Z249,Z249⟩,⟨Z1409,(R Z5548 u90 90),Z1409,Z1409⟩,⟨(R u49 Z2515 49),(R Z6684 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4783 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1736,(R Z5755 u102 102),Z1736,Z1736⟩,⟨Z2685,(R (R Z7027 u46 46) u108 108),Z2685,Z2685⟩,⟨Z3578,(R Z7608 u46 46),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z757 79),(R Z5118 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z6154 u46 46),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z2886,(R Z7159 u46 46),Z2886,Z2886⟩,⟨Z3769,(R (R Z7759 u46 46) u108 108),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4188,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1236,(R Z5418 u90 90),Z1236,Z1236⟩,⟨(R Z2240 u108 108),Z6442,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z7314 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4528,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1481 94),Z5598,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2538 113),(R Z6909 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,(R (R Z7530 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4825 u72 72) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1798,(R (R Z5814 u102 102) u124 124),Z1798,Z1798⟩,⟨(R u113 Z2732 113),(R Z7052 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3620,Z7631,Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5163 u102 102) u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z6204 u82 82),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u49 Z2929 49),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3842,(R (R Z7798 u40 40) u108 108),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4362 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1292,(R Z5473 u102 102),Z1292,Z1292⟩,⟨Z2326,Z6536,Z2326,Z2326⟩,⟨(R u94 Z3216 94),(R (R Z7379 u40 40) u46 46),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4616 u102 102) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R Z5678 u102 102) u124 124),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2572 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3412,(R (R (R Z7552 u24 24) u88 88) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u94 Z703 94),(R Z4876 u72 72),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1847,Z6050,Z1847,Z1847⟩,⟨Z2781,(R (R Z7094 u24 24) u88 88),Z2781,Z2781⟩,⟨Z3670,(R (R Z7668 u40 40) u108 108),Z3670,Z3670⟩⟩,⟨⟨Z950,(R Z5228 u90 90),Z950,Z950⟩,⟨Z2119,Z6260,Z2119,Z2119⟩,⟨Z2978,(R Z7218 u82 82),Z2978,Z2978⟩,⟨Z3878,(R (R Z7826 u40 40) u108 108),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),(R Z4410 u90 90),(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨Z1376,(R Z5526 u90 90),Z1376,Z1376⟩,⟨(R (R Z2395 u102 102) u112 112),Z6598,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3249 127),Z7450,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z484,(R Z4751 u72 72),Z484,Z484⟩,⟨(R Z1657 u88 88),(R Z5724 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2634 113),Z7001,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,Z7572,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z735 15),Z5091,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1913,(R (R Z6114 u24 24) u88 88),Z1913,Z1913⟩,⟨(R u127 Z2837 127),Z7134,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3710,(R Z7736 u108 108),Z3710,Z3710⟩⟩,⟨⟨Z1005,Z5252,Z1005,Z1005⟩,⟨Z2150,(R (R Z6368 u24 24) u88 88),Z2150,Z2150⟩,⟨Z3018,(R Z7237 u82 82),Z3018,Z3018⟩,⟨(R Z4000 u72 72),(R Z7850 u46 46),(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4140,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R Z5284 u102 102),Z1129,Z1129⟩,⟨(R Z2188 u108 108),Z6412,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3124,(R (R Z7288 u46 46) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z270 u22 22),Z4504,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1420 u12 12),(R (R Z5554 u90 90) u102 102),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u113 Z2526 113),Z6706,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4810 u72 72),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R Z1759 u102 102),Z5768,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2695 u124 124),(R Z7031 u46 46),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3589,(R (R Z7613 u40 40) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5141,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2006,Z6168,Z2006,Z2006⟩,⟨Z2897,(R Z7165 u108 108),Z2897,Z2897⟩,⟨Z3793,(R Z7764 u46 46),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4202,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1259,(R Z5424 u90 90),Z1259,Z1259⟩,⟨(R u48 Z2247 48),Z6460,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3182,(R (R Z7318 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z346 79),Z4542,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1492,(R Z5606 u124 124),Z1492,Z1492⟩,⟨(R u49 Z2543 49),(R Z6916 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3327,(R (R (R Z7539 u24 24) u40 40) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z656 79),(R Z4849 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1812,(R Z5841 u124 124),Z1812,Z1812⟩,⟨(R u113 Z2743 113),Z7080,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3637,(R Z7647 u108 108),Z3637,Z3637⟩⟩,⟨⟨Z888,Z5177,Z888,Z888⟩,⟨(R (R Z2081 u72 72) u112 112),(R (R Z6216 u82 82) u108 108),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨(R u113 Z2946 113),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3849,(R Z7803 u108 108),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4374 u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1302,(R Z5492 u124 124),Z1302,Z1302⟩,⟨Z2330,Z6548,Z2330,Z2330⟩,⟨Z3220,(R (R Z7399 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z447 65),Z4648,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5708 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,(R Z6975 u40 40),Z2594,Z2594⟩,⟨Z3451,(R (R Z7556 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z708,(R (R Z4903 u72 72) u124 124),Z708,Z708⟩,⟨Z1856,Z6062,Z1856,Z1856⟩,⟨(R u86 Z2792 86),(R Z7100 u40 40),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3677,Z7675,Z3677,Z3677⟩⟩,⟨⟨Z964,(R Z5234 u90 90),Z964,Z964⟩,⟨Z2130,Z6292,Z2130,Z2130⟩,⟨Z2986,(R (R Z7222 u82 82) u108 108),Z2986,Z2986⟩,⟨Z3882,(R Z7831 u40 40),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4424,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1390,(R (R Z5533 u90 90) u102 102),Z1390,Z1390⟩,⟨(R Z2399 u102 102),(R Z6632 u40 40),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3253 127),(R Z7482 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z492,(R (R Z4759 u72 72) u102 102),Z492,Z492⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5735,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,(R Z7009 u40 40),Z2647,Z2647⟩,⟨Z3500,Z7576,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z744 79),(R Z5100 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),Z6122,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),Z7142,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3735,(R Z7741 u40 40),Z3735,Z3735⟩⟩,⟨⟨Z1023,(R Z5259 u102 102),Z1023,Z1023⟩,⟨(R Z2159 u46 46),(R (R (R Z6376 u24 24) u40 40) u88 88),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 Z3037 63),(R Z7254 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4008 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4156 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1168,Z5297,Z1168,Z1168⟩,⟨(R Z2211 u47 47),(R Z6422 u40 40),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 Z3138 63),(R Z7292 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4514,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u76 Z1437 76),(R Z5566 u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2530 113),Z6891,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7511 u24 24) u88 88),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R (R Z4814 u72 72) u90 90),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨(R Z1763 u102 102),(R Z5781 u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2699 u124 124),(R Z7037 u82 82),(R Z2699 u124 124),(R Z2699 u124 124)⟩,⟨Z3596,(R Z7618 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5148 u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2013,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2013,Z2013⟩,⟨(R Z2908 u88 88),Z7171,(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨Z3813,Z7768,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4242,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1280,Z5447,Z1280,Z1280⟩,⟨(R u48 Z2254 48),(R Z6474 u108 108),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3203 u30 30) u46 46),Z7335,(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4547 u124 124),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 Z1530 94),(R Z5618 u102 102),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2547 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3375,(R (R Z7544 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4857 u72 72) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1817,(R Z5872 u124 124),Z1817,Z1817⟩,⟨Z2753,(R (R Z7086 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3644,(R Z7655 u108 108),Z3644,Z3644⟩⟩,⟨⟨Z925,(R Z5220 u124 124),Z925,Z925⟩,⟨Z2105,(R Z6228 u82 82),Z2105,Z2105⟩,⟨(R u113 Z2955 113),(R (R (R (R Z7208 u24 24) u40 40) u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3863,(R Z7809 u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4386 u90 90) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,(R Z5510 u90 90),Z1341,Z1341⟩,⟨Z2343,Z6566,Z2343,Z2343⟩,⟨Z3224,(R Z7416 u40 40),Z3224,Z3224⟩⟩,⟨⟨Z455,Z4663,Z455,Z455⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5715 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2608 49),Z6981,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3456,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u94 Z714 94),Z5061,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1865 u108 108),(R Z6084 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u63 Z2808 63),Z7104,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3684,(R Z7681 u108 108),Z3684,Z3684⟩⟩,⟨⟨Z969,(R Z5238 u102 102),Z969,Z969⟩,⟨Z2135,Z6346,Z2135,Z2135⟩,⟨Z2997,(R Z7228 u82 82),Z2997,Z2997⟩,⟨Z3931,(R Z7839 u46 46),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4462 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1395,(R Z5537 u90 90),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6654 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),(R (R (R Z7494 u24 24) u40 40) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4770 u72 72) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5741 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2665,Z7015,Z2665,Z2665⟩,⟨Z3524,Z7599,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z748 79),(R Z5105 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1934,Z6136,Z1934,Z1934⟩,⟨Z2855,(R Z7147 u108 108),Z2855,Z2855⟩,⟨Z3759,Z7745,Z3759,Z3759⟩⟩,⟨⟨(R Z1046 u22 22),(R Z5266 u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2169,(R (R (R Z6384 u24 24) u88 88) u108 108),Z2169,Z2169⟩,⟨(R u127 Z3062 127),(R Z7264 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4178,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1179 u88 88),Z5304,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2230,(R Z6430 u108 108),Z2230,Z2230⟩,⟨(R u127 Z3153 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4519 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1471 u30 30),(R Z5576 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2534 113),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R (R Z3316 u112 112) u124 124),(R (R (R Z7526 u24 24) u88 88) u108 108),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4819 u72 72) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1786,(R Z5799 u102 102),Z1786,Z1786⟩,⟨(R u49 Z2707 49),(R Z7044 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3616,(R (R Z7623 u46 46) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5157 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2027,(R Z6188 u82 82),Z2027,Z2027⟩,⟨Z2912,(R Z7178 u82 82),Z2912,Z2912⟩,⟨Z3829,(R (R Z7787 u46 46) u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4318,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1286 u90 90),Z5461,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6486,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u94 Z3212 94),(R Z7357 u108 108),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u1 Z414 1),Z4568,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5654 u102 102),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2551 49),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3393,(R (R (R (R Z7548 u24 24) u40 40) u46 46) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z682,(R (R Z4866 u72 72) u124 124),Z682,Z682⟩,⟨Z1826,(R Z6036 u82 82),Z1826,Z1826⟩,⟨(R Z2776 u22 22),(R (R (R Z7090 u24 24) u88 88) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3656,(R Z7662 u108 108),Z3656,Z3656⟩⟩,⟨⟨Z941,(R Z5224 u90 90),Z941,Z941⟩,⟨Z2112,(R (R Z6240 u24 24) u88 88),Z2112,Z2112⟩,⟨Z2965,(R (R (R Z7212 u24 24) u82 82) u88 88),Z2965,Z2965⟩,⟨Z3873,Z7817,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R Z4399 u90 90),(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1369,(R Z5521 u90 90),Z1369,Z1369⟩,⟨Z2380,(R Z6584 u108 108),Z2380,Z2380⟩,⟨(R u63 Z3238 63),(R Z7430 u46 46),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z478,Z4692,Z478,Z478⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5719 u102 102),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2623 113),(R Z6996 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3467,(R (R Z7564 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z719,Z5070,Z719,Z719⟩,⟨Z1894,(R Z6102 u82 82),Z1894,Z1894⟩,⟨(R u63 Z2823 63),Z7129,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3701,Z7685,Z3701,Z3701⟩⟩,⟨⟨Z979,Z5246,Z979,Z979⟩,⟨Z2140,(R (R Z6356 u24 24) u88 88),Z2140,Z2140⟩,⟨(R (R Z3014 u90 90) u124 124),(R (R Z7233 u82 82) u108 108),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩,⟨(R Z3984 u72 72),(R (R Z7845 u46 46) u108 108),(R Z3984 u72 72),(R Z3984 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4472,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1401,(R (R Z5542 u90 90) u102 102),Z1401,Z1401⟩,⟨(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48),Z6670,(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48),(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48)⟩,⟨(R u127 Z3262 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4777 u72 72),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1729,(R Z5750 u124 124),Z1729,Z1729⟩,⟨Z2670,(R Z7019 u40 40),Z2670,Z2670⟩,⟨Z3555,Z7604,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z752 79),(R Z5112 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1948 u40 40) u46 46),Z6146,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7151,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3763,(R Z7752 u40 40),Z3763,Z3763⟩⟩,⟨⟨(R u86 Z1053 86),Z5271,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2179,(R (R Z6392 u24 24) u88 88),Z2179,Z2179⟩,⟨Z3086,(R Z7270 u82 82),Z3086,Z3086⟩,(R Z4040 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26564 ok26564)
