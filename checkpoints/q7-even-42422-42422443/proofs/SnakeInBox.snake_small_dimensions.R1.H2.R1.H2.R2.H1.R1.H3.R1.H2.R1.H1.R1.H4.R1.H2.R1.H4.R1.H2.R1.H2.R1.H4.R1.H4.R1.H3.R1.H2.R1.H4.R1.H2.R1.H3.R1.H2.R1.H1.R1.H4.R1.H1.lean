import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s30770 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178869) (lf 57349) (lf 57349)) (node (lf 417827) (lf 702645107706527768) (lf 417827) (lf 417827)) (node (lf 1843407) (lf 9150566944242804670516) (lf 1843407) (lf 1843407)) (node (lf 16577781975) (lf 846753701934104588) (lf 16577781975) (lf 16577781975))) (node (node (lf 13490004101) (lf 900809546141335580) (lf 13490004101) (lf 13490004101)) (node (lf 31339638579221) (lf 7896134288639582126104) (lf 31339638579221) (lf 31339638579221)) (node (lf 1126021967331803290) (lf 1008919573745631310) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153060609606910140) (lf 108864268189756) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10182836931263069331474) (lf 1008913531129298998) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 102816351084699) (lf 8265123215508996046876) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449927719) (lf 13154115652) (lf 7449927719) (lf 7449927719)) (node (lf 3457297) (lf 1044938474623041596) (lf 3457297) (lf 3457297))) (node (node (lf 14698111123) (lf 1116976278524854288) (lf 14698111123) (lf 14698111123)) (node (lf 127008023109831) (lf 819754091852234798) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407344877774) (lf 129749620613212) (lf 131407344877774) (lf 131407344877774)) (lf 3260741))) (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 15570616456) (lf 837753097467297816) (lf 15570616456) (lf 15570616456)) (node (lf 8929206034056095482002) (lf 963870383332311094) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283625) (lf 6567806583544469602324) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13624500363) (lf 98959536521251) (lf 13624500363) (lf 13624500363)) (node (lf 134702859460757) (lf 1116976278525575192) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827035) (lf 1135026961187209306) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 129755660517446) (lf 2056439) (lf 2056439))) (node (node (lf 12147925125) (lf 1008916278633300040) (lf 12147925125) (lf 12147925125)) (node (lf 68723570810909) (lf 123151745138732) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642313) (lf 882796792805621798) (lf 66528037642313) (lf 66528037642313)) (lf 3490079)) (node (node (lf 85837127663781805736280076) (lf 123151745122320) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259970569) (lf 1135009369000722478) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846332147) (lf 97865662087176) (lf 16846332147) (lf 16846332147)) (lf 3457359))) (node (node (node (lf 10000375941) (lf 117658683621392) (lf 10000375941) (lf 10000375941)) (node (lf 1351112876580225036) (lf 83570400280600) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 103367511432038389123694614) (lf 8265105217603160948794) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980599003) (lf 11140825126) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301739535) (lf 136347495268387) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 981870486713909276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 122604674056200) (lf 1925349) (lf 1925349)) (node (lf 2105597) (lf 882796790993584166) (lf 2105597) (lf 2105597))) (node (node (lf 14429642887) (lf 117658683834454) (lf 14429642887) (lf 14429642887)) (node (lf 2105505) (lf 100063074762796) (lf 2105505) (lf 2105505)) (node (lf 7181262891) (lf 1099000916571226162) (lf 7181262891) (lf 7181262891)) (lf 3359023)) (node (node (lf 221207) (lf 1008905279020367888) (lf 221207) (lf 221207)) (node (lf 12175256455500754599946) (lf 1117012562409111598) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104933028083) (lf 7231790286609372577804) (lf 139104933028083) (lf 139104933028083)) (lf 3277149))) (node (node (node (lf 11208417415) (lf 878304192119652376) (lf 11208417415) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 819738702581776408) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510157849) (lf 9150548940839411433544) (lf 6510157849) (lf 6510157849)) (node (lf 114852675792889672658419804) (lf 111062620389426) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5570453523) (lf 138549404860462) (lf 5570453523) (lf 5570453523)) (node (lf 1405189058262908980) (lf 7379535384781250838556) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 7852597349) (lf 9932890132) (lf 7852597349) (lf 7852597349)) (node (lf 3416479) (lf 7231970451485188653106) (lf 3416479) (lf 3416479))) (node (node (lf 720660063086346376) (lf 1135030264486920288) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1646789) (lf 1117005965339246636) (lf 1646789) (lf 1646789)) (node (lf 68727060930605) (lf 1004413780866187334) (lf 68727060930605) (lf 68727060930605)) (lf 3178809)) (node (node (lf 1318945) (lf 1117002666804314128) (lf 1318945) (lf 1318945)) (node (lf 1613965) (lf 9297996781644673400884) (lf 1613965) (lf 1613965)) (node (lf 9298276040563618513076) (lf 6936723446222775697420) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3260777)))) (node (node (node (node (lf 548869) (lf 3277175) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 6862891440528599253016) (lf 1368103) (lf 1368103)) (node (lf 50033618214931) (lf 9298167918430513791028) (lf 50033618214931) (lf 50033618214931)) (node (lf 2039929) (lf 8707754992490189996044) (lf 2039929) (lf 2039929))) (node (node (lf 2885787659) (lf 981874339434151964) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412501) (lf 9298086838244058185752) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605853) (lf 9150566962934502342742) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056879) (lf 127555966140476) (lf 1056879) (lf 1056879))) (node (node (lf 86321931657363) (lf 1135014320695902262) (lf 86321931657363) (lf 86321931657363)) (node (lf 1126003273486450842) (lf 9150593952646429409308) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16577798375) (lf 13556768842) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 7453376426261984362564) (lf 3293461) (lf 3293461))) (node (node (lf 8043618171440365453450) (lf 810733698323546128) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486430125394151096454) (lf 1008905279020367918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13577380161132323242088) (lf 5460866824533992112136) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3211591))) (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 981868287690637336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16443285653) (lf 9298140897932261146678) (lf 16443285653) (lf 16443285653)) (node (lf 136905708437736) (lf 8707709960891962720276) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 15944059559941) (lf 102265520603180) (lf 15944059559941) (lf 15944059559941)) (node (lf 1098981675319574676) (lf 810733698323677212) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8657838173) (lf 9298276029010826690656) (lf 8657838173) (lf 8657838173)) (node (lf 2023647) (lf 127557442535506) (lf 2023647) (lf 2023647))) (node (node (lf 1677910023) (lf 109958679560259) (lf 1677910023) (lf 1677910023)) (node (lf 16980091067) (lf 819754091852234796) (lf 16980091067) (lf 16980091067)) (node (lf 16712016103) (lf 1099000915765919782) (lf 16712016103) (lf 16712016103)) (lf 3227943)) (node (node (lf 103914386186381) (lf 98959536537616) (lf 103914386186381) (lf 103914386186381)) (node (lf 110514274869385) (lf 109958679560238) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577880243) (lf 108860778528776) (lf 16577880243) (lf 16577880243)) (lf 3195219))) (node (node (node (lf 1105927) (lf 136350381572112) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 6862999526919656341528) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108007568553951430) (lf 9150566947541339553850) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 11408965674) (lf 16846250203) (lf 16846250203))) (node (node (lf 113259295359110) (lf 138549404860460) (lf 113259295359110) (lf 113259295359110)) (node (lf 135801968418967) (lf 6862999529118679597084) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925351) (lf 9395757068) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 891803991859052582) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 1135024766928781398) (lf 13745439023113) (lf 13745439023113)) (node (lf 614467) (lf 981886979388424236) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 134155384815672) (lf 15906726059) (lf 15906726059)) (lf 3506479)) (node (node (lf 778255) (lf 900819985864507408) (lf 778255) (lf 778255)) (node (lf 15772278987) (lf 1135030259721961518) (lf 15772278987) (lf 15772278987)) (node (lf 139104664576181) (lf 97865930522636) (lf 139104664576181) (lf 139104664576181)) (lf 3473761))) (node (node (node (lf 1122313) (lf 1008913529116033048) (lf 1122313) (lf 1122313)) (node (lf 133602945179827) (lf 7896044216647034552344) (lf 133602945179827) (lf 133602945179827)) (node (lf 1549291054145536024) (lf 9150566955237920948296) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 114852565098911132447113276) (lf 129754318340146) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161191059) (lf 981891933230809140) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 7896107269240841109532) (lf 1531963) (lf 1531963)) (node (lf 7852564549) (lf 909808494965243924) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 1098981670956531768) (lf 3178761) (lf 3178761))) (node (node (lf 87971199090824) (lf 138551552344176) (lf 87971199090824) (lf 87971199090824)) (node (lf 1613957) (lf 1117010363385823276) (lf 1613957) (lf 1613957)) (node (lf 16980484331) (lf 1062958370959122502) (lf 16980484331) (lf 16980484331)) (lf 3326265)) (node (node (lf 2214797329) (lf 1008923970718318608) (lf 2214797329) (lf 2214797329)) (node (lf 61028197556295) (lf 900818889037381684) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147447) (lf 765688906225369100) (lf 8121147447) (lf 8121147447)) (lf 3244397)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 8043483061248158040088) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12470512451469747699730) (lf 7896044233139708969014) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147449) (lf 97866467393556) (lf 8121147449) (lf 8121147449))) (node (node (lf 9597722763) (lf 89620667564060) (lf 9597722763) (lf 9597722763)) (node (lf 64325524299797) (lf 9298122867041077215256) (lf 64325524299797) (lf 64325524299797)) (node (lf 1567320846287716380) (lf 9298167937122211463254) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1007711) (lf 111063828348996) (lf 1007711) (lf 1007711))) (node (node (lf 86321931657349) (lf 1008908582051905594) (lf 86321931657349) (lf 86321931657349)) (node (lf 33539064504365) (lf 9298275991627431346204) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040911015) (lf 778332) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 1062960569982353482) (lf 3440925) (lf 3440925))) (node (node (lf 51129505521685) (lf 1116978477548142608) (lf 51129505521685) (lf 51129505521685)) (node (lf 4899528773) (lf 981884780365135918) (lf 4899528773) (lf 4899528773)) (node (lf 1657395039200706664) (lf 7231754255613330292744) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3342663))) (node (node (node (lf 1409359877) (lf 89620666875920) (lf 1409359877) (lf 1409359877)) (node (lf 128655344099490) (lf 1134990677302935576) (lf 128655344099490) (lf 128655344099490)) (node (lf 134154513055892) (lf 1116992771199991862) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389615731) (lf 93469628776486) (lf 8389615731) (lf 8389615731))) (node (node (lf 9887652997285959254020) (lf 109964249595948) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339772796951) (lf 1008892084880769052) (lf 31339772796951) (lf 31339772796951)) (node (lf 843877) (lf 9127583752) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 129757942218856) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838921751) (lf 1135017068199903304) (lf 5838921751) (lf 5838921751)) (node (lf 16980091061) (lf 963869282075574316) (lf 16980091061) (lf 16980091061)) (node (lf 15638241481) (lf 1004418177033715754) (lf 15638241481) (lf 15638241481)) (lf 3195179)) (node (node (lf 103914386137229) (lf 123151745138704) (lf 103914386137229) (lf 103914386137229)) (node (lf 15638012101) (lf 1008919572671741998) (lf 15638012101) (lf 15638012101)) (node (lf 9224480056519836713138) (lf 129751499767816) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3178841))) (node (node (node (lf 4764803079) (lf 83565836787736) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 8043591147639215128600) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 9298167921729048674362) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 11409260586) (lf 2072701) (lf 2072701))) (node (node (lf 1224988445433233416) (lf 109962102112302) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135252212596886) (lf 8043591149838238384156) (lf 135252212596886) (lf 135252212596886)) (node (lf 1990891) (lf 1004400582834143244) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 1062942977796014122) (lf 3227907) (lf 3227907))) (node (node (lf 1677893641) (lf 1117012565295038554) (lf 1677893641) (lf 1677893641)) (node (lf 1663171) (lf 1135009369000722476) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 1004413780731969604) (lf 16846250155) (lf 16846250155)) (lf 3277107)) (node (node (lf 1319055) (lf 900822184887795728) (lf 1319055) (lf 1319055)) (node (lf 15772246155) (lf 8264961099116549947444) (lf 15772246155) (lf 15772246155)) (node (lf 139104933028021) (lf 108861046964236) (lf 139104933028021) (lf 139104933028021)) (lf 3162467))) (node (node (node (lf 9740205138888510980100) (lf 1116999920173121560) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 133603213598867) (lf 9150422813661565763608) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626206978123) (lf 9298167929425630068808) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067180221) (lf 13288128568) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14161240211) (lf 1135006070465789987) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 9150485866255372320796) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16443613413) (lf 14966636582) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 7305793462074738245692) (lf 3326217) (lf 3326217))) (node (node (lf 6107144219) (lf 83565970915344) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821735768226848834) (lf 1117012562409111596) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584211051) (lf 122609103241290) (lf 7584211051) (lf 7584211051)) (lf 3473723)) (node (node (lf 1319069) (lf 1008926169741606928) (lf 1319069) (lf 1319069)) (node (lf 13893198023) (lf 927840486801653812) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 8707664920497642422284) (lf 7986667575) (lf 7986667575)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 1368201) (lf 9297861658262689251352) (lf 1368201) (lf 1368201)) (node (lf 14430134419) (lf 8265042165009354391606) (lf 14430134419) (lf 14430134419)) (node (lf 8658034745) (lf 9932865556) (lf 8658034745) (lf 8658034745))) (node (node (lf 11476787339) (lf 1135014318951071772) (lf 11476787339) (lf 11476787339)) (node (lf 11363716799950966136852) (lf 9298140881439586730008) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 778331) (lf 1008926170815397978) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 129755526299716) (lf 2105595) (lf 2105595))) (node (node (lf 12147957909) (lf 1135009371618508858) (lf 12147957909) (lf 12147957909)) (node (lf 68723570860077) (lf 109955994992684) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870068535266164902) (lf 15838576735) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359007)) (node (node (lf 51131384569869) (lf 102258474057744) (lf 51131384569869) (lf 51131384569869)) (node (lf 4899528713) (lf 981886979388424238) (lf 4899528713) (lf 4899528713)) (node (lf 7986896947) (lf 6936642379230459625480) (lf 7986896947) (lf 7986896947)) (lf 3260747))) (node (node (node (lf 4630683653) (lf 100066497314832) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898317) (lf 927825091356901400) (lf 33538124898317) (lf 33538124898317)) (node (lf 5839151175) (lf 900822187572265018) (lf 5839151175) (lf 5839151175)) (node (lf 8255332411) (lf 107763280150566) (lf 8255332411) (lf 8255332411))) (node (node (lf 1171471) (lf 119857706909740) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 810733698323693596) (lf 65424633258023) (lf 65424633258023)) (node (lf 942183) (lf 1004410478170505224) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 765703199876530214) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429659287) (lf 1135020366734786638) (lf 14429659287) (lf 14429659287)) (node (lf 516151) (lf 1116991671687872556) (lf 516151) (lf 516151)) (node (lf 7315742795) (lf 1004410480989077554) (lf 7315742795) (lf 7315742795)) (lf 3326251)) (node (node (lf 846764701413228684) (lf 900818886352863248) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1663051) (lf 117655261069358) (lf 1663051) (lf 1663051)) (node (lf 13724936103172250681444) (lf 846751502910849032) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3391835))) (node (node (node (lf 11208302727) (lf 89620398587928) (lf 11208302727) (lf 11208302727)) (node (lf 63225610018867) (lf 9297969744653746339864) (lf 63225610018867) (lf 63225610018867)) (node (lf 8120885321) (lf 9150512912042392404040) (lf 8120885321) (lf 8120885321)) (node (lf 68727329366109) (lf 11945836594) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1204243) (lf 123156241842222) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 9297969746852769595420) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990819) (lf 1004418175020449804) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 846774590507515954) (lf 3293443) (lf 3293443))) (node (node (lf 3825410057) (lf 123158389456992) (lf 3825410057) (lf 3825410057)) (node (lf 1459205866317692932) (lf 1117002666804314156) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 68727060930667) (lf 1044942872669577284) (lf 68727060930667) (lf 68727060930667)) (lf 3359031)) (node (node (lf 1826971) (lf 963880277192015888) (lf 1826971) (lf 1826971)) (node (lf 1941707) (lf 8043618184630142189620) (lf 1941707) (lf 1941707)) (node (lf 16980549861) (lf 127552744914956) (lf 16980549861) (lf 16980549861)) (lf 3309923))) (node (node (node (lf 10268778631) (lf 89620667023388) (lf 10268778631) (lf 10268778631)) (node (lf 8929061900174174208146) (lf 8265042148516679974936) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 120410684874907) (lf 8043744299713359953998) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664527037) (lf 15570108472) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15944596496403) (lf 837769597188259894) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916399648923) (lf 8265105201110486532124) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892455) (lf 516152) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 8707746011679214305340) (lf 3326221) (lf 3326221))) (node (node (lf 10537361547) (lf 963853888912556048) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821735768159698950) (lf 1135030259721961516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927727) (lf 115455097012306) (lf 7449927727) (lf 7449927727)) (lf 3547567)) (node (node (lf 1843361) (lf 1117015860944044048) (lf 1843361) (lf 1843361)) (node (lf 13893165199) (lf 9150548929844295155764) (lf 13893165199) (lf 13893165199)) (node (lf 16712130775) (lf 945832893065134092) (lf 16712130775) (lf 16712130775)) (lf 3457393))))) (node (node (node (node (node (lf 90117) (lf 3277173) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 702645107840745496) (lf 1368227) (lf 1368227)) (node (lf 1843401) (lf 9298140896832749518900) (lf 1843401) (lf 1843401)) (node (lf 16577781943) (lf 8707709956493916209164) (lf 16577781943) (lf 16577781943))) (node (node (lf 13490135177) (lf 900827138327379996) (lf 13490135177) (lf 13490135177)) (node (lf 64325255864371) (lf 8265069170114444247064) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956382669815962) (lf 9150593980134220103758) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703804) (lf 111063291478076) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10182836929063844724740) (lf 100066497790006) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138001260109995) (lf 981870488190664732) (lf 138001260109995) (lf 138001260109995)) (node (lf 7986798631) (lf 14966882372) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 1062952873400959036) (lf 3490065) (lf 3490065))) (node (node (lf 12550627467) (lf 1134990677302771728) (lf 12550627467) (lf 12550627467)) (node (lf 118211393151111) (lf 900818886352863278) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129856946281) (lf 134155384815708) (lf 62129856946281) (lf 62129856946281)) (lf 3293509))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 900803493190008856) (lf 1400875) (lf 1400875)) (node (lf 16443400389) (lf 9298122883533751631926) (lf 16443400389) (lf 16443400389)) (node (lf 1153058410315284712) (lf 801722101290909716) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7453250302387237781643) (lf 98966985670700) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103366241173652) (lf 1134990677303492632) (lf 103366241173652) (lf 103366241173652)) (node (lf 1827031) (lf 9298276025712291807322) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 134153707094086) (lf 2056431) (lf 2056431))) (node (node (lf 6641530511650192507012) (lf 1008916280780783688) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 68723570745373) (lf 7516569644) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282160193960349040712) (lf 1004410480183771174) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3522847)) (node (node (lf 85837127663781805736230924) (lf 7516553232) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7047028745) (lf 963880277192015918) (lf 7047028745) (lf 7047028745)) (node (lf 16443662547) (lf 9127264264) (lf 16443662547) (lf 16443662547)) (lf 3490127))) (node (node (node (lf 13221601413) (lf 119857706909712) (lf 13221601413) (lf 13221601413)) (node (lf 1351139265865949226) (lf 1116976278525034520) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 135804116164807) (lf 9298122885732774887482) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 129753513033766) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301985295) (lf 136350381572140) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 1008892084880785436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990885) (lf 1044909887320743944) (lf 1990885) (lf 1990885)) (node (lf 17249018081) (lf 7231970444888118886438) (lf 17249018081) (lf 17249018081))) (node (node (lf 14429905047) (lf 1117010366271782998) (lf 14429905047) (lf 14429905047)) (node (lf 17181409440) (lf 1116992771199516716) (lf 17181409440) (lf 17181409440)) (node (lf 16040960235) (lf 122608700391480) (lf 16040960235) (lf 16040960235)) (lf 3408175)) (node (node (lf 221199) (lf 98963563118608) (lf 221199) (lf 221199)) (node (lf 12175328513094792527882) (lf 1135026961187029038) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712114419) (lf 8707529812508821061644) (lf 16712114419) (lf 16712114419)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 963859940656201752) (lf 13355901063) (lf 13355901063)) (node (lf 92487031319405306755432466) (lf 9297978751853001097240) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120967193) (lf 9298122893429356281928) (lf 8120967193) (lf 8120967193)) (node (lf 114852675792889672658419772) (lf 115460666966066) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10134659219) (lf 819754099167117364) (lf 10134659219) (lf 10134659219)) (node (lf 11511308765289750364184) (lf 7896044218846057807900) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 7047258181) (lf 14966489108) (lf 7047258181) (lf 7047258181)) (node (lf 3449251) (lf 103360267518008) (lf 3449251) (lf 3449251))) (node (node (lf 87971199107220) (lf 136350381572208) (lf 87971199107220) (lf 87971199107220)) (node (lf 15369576645) (lf 1135020364117164076) (lf 15369576645) (lf 15369576645)) (node (lf 13429788193594314408036) (lf 1004418178912763974) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3227961)) (node (node (lf 2214830105) (lf 1135017065582231568) (lf 2214830105) (lf 2214830105)) (node (lf 1941645) (lf 7896107282434980642868) (lf 1941645) (lf 1941645)) (node (lf 2023543) (lf 7305658327697637818380) (lf 2023543) (lf 2023543)) (lf 3309929)))) (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (node (lf 56628540203047) (lf 7379400274593406222360) (lf 56628540203047) (lf 56628540203047)) (node (lf 63227757748243) (lf 1116991671688364084) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147509) (lf 1062926485121892364) (lf 8121147509) (lf 8121147509))) (node (node (lf 5033271307) (lf 981891931620196380) (lf 5033271307) (lf 5033271307)) (node (lf 33538930286613) (lf 8265105198911463276568) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057693) (lf 9298140915524447191126) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 129754989428796) (lf 1056863) (lf 1056863))) (node (node (lf 10268876947) (lf 900822190994817082) (lf 10268876947) (lf 10268876947)) (node (lf 1126003273486385306) (lf 9298167905236374257692) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15638257863) (lf 14966931530) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 9002920942854914785348) (lf 3326229) (lf 3326229))) (node (node (lf 1286173) (lf 900805692213133328) (lf 1286173) (lf 1286173)) (node (lf 8486466154191170060422) (lf 98963563118638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1657386792662171752) (lf 76974940848136) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3227975))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 1008889885857513496) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16376283332) (lf 1008906379606097974) (lf 16376283332) (lf 16376283332)) (node (lf 140754200477928) (lf 882786896999645204) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 24740957921293) (lf 109955994976291) (lf 24740957921293) (lf 24740957921293)) (node (lf 134153036538004) (lf 900805692213264412) (lf 134153036538004) (lf 134153036538004)) (node (lf 6510321697) (lf 1135043453861691504) (lf 6510321697) (lf 6510321697)) (node (lf 1958111) (lf 15570108508) (lf 1958111) (lf 1958111))) (node (node (lf 3691192343) (lf 1117002669690388552) (lf 3691192343) (lf 3691192343)) (node (lf 103916399665309) (lf 837768490630152236) (lf 103916399665309) (lf 103916399665309)) (node (lf 15638257865) (lf 1004400584847409194) (lf 15638257865) (lf 15638257865)) (lf 3309863)) (node (node (lf 88521223348365) (lf 102258474074128) (lf 88521223348365) (lf 88521223348365)) (node (lf 15638012103) (lf 1117002666804314158) (lf 15638012103) (lf 15638012103)) (node (lf 16846315731) (lf 115457848393736) (lf 16846315731) (lf 16846315731)) (lf 3227987))) (node (node (node (lf 1006706695) (lf 136352529055760) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810471) (lf 7379508360984463310872) (lf 61026049810471) (lf 61026049810471)) (node (lf 999917328870719638) (lf 9298140900131284402234) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 103365502009386) (lf 16846250171) (lf 16846250171))) (node (node (lf 9346855575561) (lf 98966985670702) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968320663) (lf 7379508363183486566428) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990887) (lf 9396019212) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 801734195918815274) (lf 3187075) (lf 3187075))) (node (node (lf 31337759301641) (lf 1008926174237950042) (lf 31337759301641) (lf 31337759301641)) (node (lf 680003) (lf 1008908577555300396) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 891820484734795844) (lf 16040943819) (lf 16040943819)) (lf 3522863)) (node (node (lf 86441664369572614215221262) (lf 963870381587218448) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893197963) (lf 136347495825454) (lf 13893197963) (lf 13893197963)) (node (lf 16443662517) (lf 9395699724) (lf 16443662517) (lf 16443662517)) (lf 3490145))) (node (node (node (lf 13745036271621) (lf 83570400190488) (lf 13745036271621) (lf 13745036271621)) (node (lf 102816485367955) (lf 8043618169236979400728) (lf 102816485367955) (lf 102816485367955)) (node (lf 1549304248285069336) (lf 9298140907827865796680) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 114852675792886373586534460) (lf 134152364916786) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12013723795) (lf 1008905283517022260) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 8043681221830785957916) (lf 33539064487979) (lf 33539064487979)) (node (lf 15906709733) (lf 122605479362580) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 129749620588600) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 1135043456478969976) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1135024762163740716) (lf 1630279) (lf 1630279)) (node (lf 16980484325) (lf 1099000917913403462) (lf 16980484325) (lf 16980484325)) (lf 3359035)) (node (node (lf 6509830169) (lf 117655261069328) (lf 6509830169) (lf 6509830169)) (node (lf 43435743043599) (lf 9298059832039456702516) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896983) (lf 6936741460621285212172) (lf 7986896983) (lf 7986896983)) (lf 3260781)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 12282290311) (lf 8264843990133075312664) (lf 12282290311) (lf 12282290311)) (node (lf 12470512453668770955282) (lf 8264979114614571089974) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121131113) (lf 9932570644) (lf 8121131113) (lf 8121131113))) (node (node (lf 10403029131) (lf 1116982328255512604) (lf 10403029131) (lf 10403029131)) (node (lf 11363464596172608782356) (lf 8265123213309972791320) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1567320846489067548) (lf 1117010363386036310) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 974959) (lf 115461874925636) (lf 974959) (lf 974959))) (node (node (lf 99516339658901) (lf 1008913531397734458) (lf 99516339658901) (lf 99516339658901)) (node (lf 33539064504349) (lf 98959536537644) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781959) (lf 1826908) (lf 16577781959) (lf 16577781959)) (node (lf 3473693) (lf 1062977062656868444) (lf 3473693) (lf 3473693))) (node (node (lf 33537050976269) (lf 1134992876326060048) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729259987013) (lf 1008906378532012078) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990771) (lf 630578720796672008) (lf 1990771) (lf 1990771)) (lf 3162443))) (node (node (node (lf 4630585349) (lf 10939105296) (lf 4630585349) (lf 4630585349)) (node (lf 128654337392778) (lf 810731499300438040) (lf 128654337392778) (lf 128654337392778)) (node (lf 134154513055892) (lf 9298276005921082507318) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389615707) (lf 97867675353126) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537246859) (lf 113260637044780) (lf 10537246859) (lf 10537246859)) (node (lf 31339772698647) (lf 85769423519772) (lf 31339772698647) (lf 31339772698647)) (node (lf 876645) (lf 14966390792) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 134155988795496) (lf 8658067569) (lf 8658067569))) (node (node (lf 10268893331) (lf 1135017070347386952) (lf 10268893331) (lf 10268893331)) (node (lf 16980091037) (lf 981883680853491756) (lf 16980091037) (lf 16980091037)) (node (lf 16712016073) (lf 122606955757610) (lf 16712016073) (lf 16712016073)) (lf 3244331)) (node (node (lf 6936696433977169445004) (lf 136347495284752) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13490495625) (lf 1117005965339246638) (lf 13490495625) (lf 13490495625)) (node (lf 2007157) (lf 134149546344456) (lf 2007157) (lf 2007157)) (lf 3211609))) (node (node (node (lf 4765048839) (lf 89620398571544) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 8264952076524132401176) (lf 1466419) (lf 1466419)) (node (lf 6510272585) (lf 1116994970223247418) (lf 6510272585) (lf 6510272585)) (node (lf 68727732084845) (lf 127554758180906) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1224996691971784716) (lf 117658683621422) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135252212498582) (lf 8264952078723155656732) (lf 135252212498582) (lf 135252212498582)) (node (lf 1925315) (lf 882782499154460684) (lf 1925315) (lf 1925315)) (node (lf 3252619) (lf 1098971775351849002) (lf 3252619) (lf 3252619))) (node (node (lf 3825410069) (lf 1117012567442522202) (lf 3825410069) (lf 3825410069)) (node (lf 1728707) (lf 963880277192015916) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 1004418178778546244) (lf 15772246187) (lf 15772246187)) (lf 3375413)) (node (node (lf 1826977) (lf 1008908577555300368) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 819754095744565300) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712114405) (lf 111060070252556) (lf 16712114405) (lf 16712114405)) (lf 3195235))) (node (node (node (lf 9740205143286557491204) (lf 1134996726496591896) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6863008549520194945170) (lf 9297996766251510611992) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133398212635) (lf 1117002666804641864) (lf 51133398212635) (lf 51133398212635)) (node (lf 141304224719085) (lf 13556596792) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14161436819) (lf 1135006073083625524) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 9298059818845317169180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906676933) (lf 14966669354) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 7748515319844572790844) (lf 3178765) (lf 3178765))) (node (node (lf 3959644179) (lf 810731499300257808) (lf 3959644179) (lf 3959644179)) (node (lf 98530627489893313900199942) (lf 1135026961187029036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211047) (lf 1044946171204460618) (lf 7584211047) (lf 7584211047)) (lf 3506491)) (node (node (lf 15100813469) (lf 1117012562409111568) (lf 15100813469) (lf 15100813469)) (node (lf 16040714443) (lf 9298086853637220974644) (lf 16040714443) (lf 16040714443)) (node (lf 113038991888536552793096246) (lf 9002812825677532119052) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 1908903) (lf 83565971079192) (lf 1908903) (lf 1908903)) (node (lf 16309248211) (lf 900819988549009462) (lf 16309248211) (lf 16309248211)) (node (lf 8121032761) (lf 127553281785876) (lf 8121032761) (lf 8121032761))) (node (node (lf 13624270987) (lf 3087368227) (lf 13624270987) (lf 13624270987)) (node (lf 103915996995733) (lf 1008889886931681304) (lf 103915996995733) (lf 103915996995733)) (node (lf 778327) (lf 9150593986731289870426) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 134153572876356) (lf 2105591) (lf 2105591))) (node (node (lf 99516339626117) (lf 1135014320964337722) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723570860061) (lf 113254932529196) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908841) (lf 15839518828) (lf 1908841) (lf 1908841)) (lf 3408159)) (node (node (lf 85835946946058649289785356) (lf 109955994976272) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259986953) (lf 1008908577555300398) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255332403) (lf 666607517815701512) (lf 8255332403) (lf 8255332403)) (lf 3293515))) (node (node (node (lf 9463472261) (lf 102265520603152) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723179) (lf 963853888912736280) (lf 59927477723179) (lf 59927477723179)) (node (lf 7986667603) (lf 9150485882748046737466) (lf 7986667603) (lf 7986667603)) (node (lf 8255135803) (lf 108862791794726) (lf 8255135803) (lf 8255135803))) (node (node (lf 1140973579) (lf 123156241842220) (lf 1140973579) (lf 1140973579)) (node (lf 65424633258007) (lf 837755296490569756) (lf 65424633258007) (lf 65424633258007)) (node (lf 942187) (lf 909801897895477256) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 6936741474914936373286) (lf 8657969249) (lf 8657969249))) (node (node (lf 12282159251) (lf 981902379597906006) (lf 12282159251) (lf 12282159251)) (node (lf 516143) (lf 1135006070465789996) (lf 516143) (lf 516143)) (node (lf 7315742763) (lf 1004411580500721714) (lf 7315742763) (lf 7315742763)) (lf 3375405)) (node (node (lf 846763051944411276) (lf 927840484519739408) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 58829979639883) (lf 1117010363385823278) (lf 58829979639883) (lf 58829979639883)) (node (lf 112434676557187077582389300) (lf 8560136001704948105224) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3490139))) (node (node (node (lf 13355786375) (lf 107212584632344) (lf 13355786375) (lf 13355786375)) (node (lf 32439150206995) (lf 6863008534118911098904) (lf 32439150206995) (lf 32439150206995)) (node (lf 5839069209) (lf 8043744296414825070664) (lf 5839069209) (lf 5839069209)) (node (lf 68727329366077) (lf 103366038880306) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1543675923) (lf 123158389325870) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136281) (lf 7379517370382741323804) (lf 66524279136281) (lf 66524279136281)) (node (lf 8929278100447367282850) (lf 76972190040076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 882803388063350834) (lf 3318163) (lf 3318163))) (node (node (lf 84122774184073) (lf 1117015863829921888) (lf 84122774184073) (lf 84122774184073)) (node (lf 11953940559313576148996) (lf 1135017065582231596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129722712109) (lf 1062957271447494724) (lf 62129722712109) (lf 62129722712109)) (lf 3408183)) (node (node (lf 1237135) (lf 981894675969933328) (lf 1237135) (lf 1237135)) (node (lf 1663117) (lf 8264979113515059462196) (lf 1663117) (lf 1663117)) (node (lf 139104664461493) (lf 129751768203276) (lf 139104664461493) (lf 139104664461493)) (lf 3342691))) (node (node (node (lf 110511187370119) (lf 810737553593761820) (lf 110511187370119) (lf 110511187370119)) (node (lf 8929061901273685835922) (lf 900803495874592792) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126021967331868874) (lf 8265105228598277226574) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606975724) (lf 15838576696) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 15944596496389) (lf 900819991971561526) (lf 15944596496389) (lf 15944596496389)) (node (lf 138001394393267) (lf 963856089681149980) (lf 138001394393267) (lf 138001394393267)) (node (lf 7986815079) (lf 778296) (lf 7986815079) (lf 7986815079)) (node (lf 3375377) (lf 891816086486958140) (lf 3375377) (lf 3375377))) (node (node (lf 12550643867) (lf 981868287690473488) (lf 12550643867) (lf 12550643867)) (node (lf 118211393167559) (lf 136347495825452) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449731119) (lf 122609640112210) (lf 7449731119) (lf 7449731119)) (lf 3178821)) (node (node (lf 1335331) (lf 1135030259721961488) (lf 1335331) (lf 1335331)) (node (lf 16040714383) (lf 9298122882434240004148) (lf 16040714383) (lf 16040714383)) (node (lf 16712130743) (lf 76971988418572) (lf 16712130743) (lf 16712130743)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3309941) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 6641530511643681980440) (lf 1400995) (lf 1400995)) (node (lf 15034073288) (lf 1008905280094470196) (lf 15034073288) (lf 15034073288)) (node (lf 16577650871) (lf 882782498953134092) (lf 16577650871) (lf 16577650871))) (node (node (lf 900803497552822404) (lf 927831143905607708) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538661834773) (lf 927825093638864920) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725987057755) (lf 9298167932724164952142) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609204256956) (lf 115461338054716) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10182836931262867980292) (lf 1116992774085738550) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 846779546229620890) (lf 9150566931048665137180) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6912794663) (lf 13288333382) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 1098981670956793916) (lf 3522833) (lf 3522833))) (node (node (lf 14698111115) (lf 85764859985936) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489772093634) (lf 927840484519739438) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 70926084186217) (lf 1062977062656868447) (lf 70926084186217) (lf 70926084186217)) (lf 3342661))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 32438747504683) (lf 927825091356885016) (lf 32438747504683) (lf 32438747504683)) (node (lf 14161584277) (lf 8265123229802647207990) (lf 14161584277) (lf 14161584277)) (node (lf 1153058410315284712) (lf 846758097833099284) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1155085) (lf 98960543219756) (lf 1155085) (lf 1155085)) (node (lf 134153036538034) (lf 9298275989428408090648) (lf 134153036538034) (lf 134153036538034)) (node (lf 1827023) (lf 1117015860944175200) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 115462277578826) (lf 2056415) (lf 2056415))) (node (node (lf 1237015) (lf 109958679560227) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 136347495284780) (lf 12685107381) (lf 12685107381)) (node (lf 13282196222757368004680) (lf 909818390569893926) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3162407)) (node (node (lf 86322065875085) (lf 136347495268368) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490512069) (lf 981894675969933358) (lf 13490512069) (lf 13490512069)) (node (lf 16443662515) (lf 103363220307976) (lf 16443662515) (lf 16443662515)) (lf 3539279))) (node (node (node (lf 13221666949) (lf 123156241842192) (lf 13221666949) (lf 13221666949)) (node (lf 11068532865973856059404) (lf 1134990677302951960) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 118211661586583) (lf 8265123232001670463546) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 134151559610406) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892706443) (lf 136347495456812) (lf 13892706443) (lf 13892706443)) (node (lf 100617327796375) (lf 85769423536156) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876163) (lf 1062924286098661384) (lf 1876163) (lf 1876163)) (node (lf 2105593) (lf 7453376409769309945894) (lf 2105593) (lf 2105593))) (node (node (lf 7896026202252887867526) (lf 1117010368419266646) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 565315) (lf 900822184887795756) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 122609640030264) (lf 16846266603) (lf 16846266603)) (lf 3440943)) (node (node (lf 778267) (lf 1116991671687872528) (lf 778267) (lf 778267)) (node (lf 12175328519691862294538) (lf 123152819290158) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136905641320629) (lf 91268860657676) (lf 136905641320629) (lf 136905641320629)) (lf 3375457))) (node (node (node (lf 13356032135) (lf 963877532842246168) (lf 13356032135) (lf 13356032135)) (node (lf 102816619602099) (lf 7379535382582227583000) (lf 102816619602099) (lf 102816619602099)) (node (lf 8120770585) (lf 8265123239698251857992) (lf 8120770585) (lf 8120770585)) (node (lf 114852675792889672658288700) (lf 11946131506) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10403094675) (lf 837768497676632116) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058262908952) (lf 8264979100320919928860) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 7852630117) (lf 882786897200971796) (lf 7852630117) (lf 7852630117)) (node (lf 3482023) (lf 1044938474622779448) (lf 3482023) (lf 3482023))) (node (node (lf 84122707067016) (lf 136352529055856) (lf 84122707067016) (lf 84122707067016)) (node (lf 13490495621) (lf 1008923970718318636) (lf 13490495621) (lf 13490495621)) (node (lf 13429734148749317144620) (lf 122608834805830) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3277113)) (node (node (lf 2214830097) (lf 1008919572671741968) (lf 2214830097) (lf 2214830097)) (node (lf 129755929673868) (lf 8043681235024925491252) (lf 129755929673868) (lf 129755929673868)) (node (lf 8121147507) (lf 8707610877302113878028) (lf 8121147507) (lf 8121147507)) (lf 3178861)))) (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 10846928735012479320070) (lf 7600761203478323494936) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12470512453668972421186) (lf 1135006070466281524) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147497) (lf 9003074034455920082956) (lf 8121147497) (lf 8121147497))) (node (node (lf 2885902347) (lf 1008895937198424092) (lf 2885902347) (lf 2885902347)) (node (lf 64325524332597) (lf 963853890657894424) (lf 64325524332597) (lf 64325524332597)) (node (lf 1567320846489067610) (lf 1008923971792142422) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1007735) (lf 134153036005436) (lf 1007735) (lf 1007735))) (node (node (lf 10537312403) (lf 927843788759089210) (lf 10537312403) (lf 10537312403)) (node (lf 1126002723126591642) (lf 1116978477548830748) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15638257831) (lf 14093639762) (lf 15638257831) (lf 15638257831)) (node (lf 3375389) (lf 1062957271447470148) (lf 3375389) (lf 3375389))) (node (node (lf 51129237069845) (lf 981870486713761808) (lf 51129237069845) (lf 51129237069845)) (node (lf 8486466157489704943750) (lf 1116991671687872558) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657395039200723052) (lf 630578718380752904) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3260743))) (node (node (node (lf 1089541) (lf 10939293740) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 83570400264216) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14094467220) (lf 9150593966940080570422) (lf 14094467220) (lf 14094467220)) (node (lf 140754200461544) (lf 909808494763917332) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 9887580933094851559428) (lf 109962102112300) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1499191) (lf 963856087935975452) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 122608700391487) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153058960071049438) (lf 15838576732) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 5838675991) (lf 1117002671837872200) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021045) (lf 900818886352863276) (lf 139100906021045) (lf 139100906021045)) (node (lf 136904835899593) (lf 1004410480452206634) (lf 136904835899593) (lf 136904835899593)) (lf 3326247)) (node (node (lf 103914654638229) (lf 109955994992656) (lf 103914654638229) (lf 103914654638229)) (node (lf 13490512009) (lf 1135017065582231598) (lf 13490512009) (lf 13490512009)) (node (lf 16846315699) (lf 9127559176) (lf 16846315699) (lf 16846315699)) (lf 3277139))) (node (node (node (lf 1543577607) (lf 138549404860432) (lf 1543577607) (lf 1543577607)) (node (lf 11142328850567594852390) (lf 7600869289869380583448) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1108007568553951382) (lf 1008908578629353530) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 107763548586026) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143082815497) (lf 100066497314862) (lf 18143082815497) (lf 18143082815497)) (node (lf 100617260679318) (lf 7600869292068403839004) (lf 100617260679318) (lf 100617260679318)) (node (lf 1892547) (lf 14966423564) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 6936777505910978658346) (lf 3195139) (lf 3195139))) (node (node (lf 1677910025) (lf 1008926176385433690) (lf 1677910025) (lf 1677910025)) (node (lf 1614019) (lf 102262098051116) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 1004411581708681284) (lf 16040943787) (lf 16040943787)) (lf 3162419)) (node (node (lf 1319067) (lf 1008906378532012048) (lf 1319067) (lf 1319067)) (node (lf 15772377291) (lf 138546787516462) (lf 15772377291) (lf 15772377291)) (node (lf 139104933028069) (lf 103363488743436) (lf 139104933028069) (lf 139104933028069)) (lf 3514795))) (node (node (node (lf 40133315338245) (lf 89620399128600) (lf 40133315338245) (lf 40133315338245)) (node (lf 133603213615283) (lf 8264979098121896673304) (lf 133603213615283) (lf 133603213615283)) (node (lf 1794139) (lf 1008916275210747976) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 12616958008) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14161207443) (lf 1008913530995081268) (lf 14161207443) (lf 14161207443)) (node (lf 67623924949035) (lf 8265042150715703230492) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443580645) (lf 1062930883168428052) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 1062977062656868408) (lf 3227913) (lf 3227913))) (node (node (lf 1946378259) (lf 702645106632753168) (lf 1946378259) (lf 1946378259)) (node (lf 47834057990151) (lf 1008926169741606956) (lf 47834057990151) (lf 47834057990151)) (node (lf 138554371817700) (lf 945866978798223434) (lf 138554371817700) (lf 138554371817700)) (lf 3391803)) (node (node (lf 6509830161) (lf 1117010363385823248) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339945998) (lf 8043708256622689763380) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896951) (lf 801717703244398604) (lf 7986896951) (lf 7986896951)) (lf 3309933)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 15503646887) (lf 702645112269930520) (lf 15503646887) (lf 15503646887)) (node (lf 14698602707) (lf 9297996782744185028662) (lf 14698602707) (lf 14698602707)) (node (lf 66528306077753) (lf 103364025614356) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11476770955) (lf 1116999920441557020) (lf 11476770955) (lf 11476770955)) (node (lf 11363716799950966136882) (lf 981868289167409176) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1826911) (lf 1135024762163953750) (lf 1826911) (lf 1826911)) (node (lf 909407) (lf 13154091076) (lf 909407) (lf 909407))) (node (node (lf 10537345173) (lf 102265521045562) (lf 10537345173) (lf 10537345173)) (node (lf 68723570860085) (lf 100059182383148) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781927) (lf 15570108511) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 1099008059235991644) (lf 3490077) (lf 3490077))) (node (node (lf 51129237020685) (lf 3087368208) (lf 51129237020685) (lf 51129237020685)) (node (lf 40136939708425) (lf 100063074762798) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852679251) (lf 8559919828922833928200) (lf 7852679251) (lf 7852679251)) (lf 3195211))) (node (node (node (lf 1409392645) (lf 10939121680) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578863022218) (lf 819738698689396760) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16376168596) (lf 7896107285733515526202) (lf 16376168596) (lf 16376168596)) (node (lf 8389615675) (lf 11140530214) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537246853) (lf 117658683621420) (lf 10537246853) (lf 10537246853)) (node (lf 65424767508519) (lf 1116978477548273692) (lf 65424767508519) (lf 65424767508519)) (node (lf 942181) (lf 122604673761288) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 134156257230956) (lf 8658067553) (lf 8658067553))) (node (node (lf 10268893319) (lf 1008919577168183374) (lf 10268893319) (lf 10268893319)) (node (lf 1135011022429913244) (lf 1008905279020367916) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1117020816129425608) (lf 1062972119015325738) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3260715)) (node (node (lf 720662262378037388) (lf 819754091852234768) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15638012041) (lf 1135020364117164078) (lf 15638012041) (lf 15638012041)) (node (lf 68727597867109) (lf 801715504221143048) (lf 68727597867109) (lf 68727597867109)) (lf 3277145))) (node (node (node (lf 9597689991) (lf 83567380365336) (lf 9597689991) (lf 9597689991)) (node (lf 32439284441139) (lf 810731503327019032) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120967255) (lf 9298276008120105762874) (lf 8120967255) (lf 8120967255)) (node (lf 68727732019293) (lf 129753781469226) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1224996691971784712) (lf 117660831105070) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1107986125593821334) (lf 810733702350274588) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925283) (lf 1004410478438940684) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 846770194608521258) (lf 3260675) (lf 3260675))) (node (node (lf 2214797321) (lf 1135026965952036954) (lf 2214797321) (lf 2214797321)) (node (lf 1613893) (lf 1008916274136809516) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 107758515617860) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391797)) (node (node (lf 1269911) (lf 1116994970222805008) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 7379535397975390371892) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905641205941) (lf 115458116829196) (lf 136905641205941) (lf 136905641205941)) (lf 3228003))) (node (node (node (lf 9740205143287027277830) (lf 1135014318682636312) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8929061901273753084066) (lf 7896107267041817853976) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357961242) (lf 1135017065582559304) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719037) (lf 14093533240) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7748434236364146507923) (lf 1135006070465912884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 8265069172313467502620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443547845) (lf 11945893938) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 882808887232200764) (lf 3244301) (lf 3244301))) (node (node (lf 6107389979) (lf 819738698689216528) (lf 6107389979) (lf 6107389979)) (node (lf 98531217785703672605851654) (lf 123152819290156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211023) (lf 1062960569982378058) (lf 7584211023) (lf 7584211023)) (lf 3522875)) (node (node (lf 1319065) (lf 1135026961187029008) (lf 1319065) (lf 1319065)) (node (lf 13893197967) (lf 8265105214304626065460) (lf 13893197967) (lf 13893197967)) (node (lf 16712130803) (lf 846753699786588172) (lf 16712130803) (lf 16712130803)) (lf 3408241)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 15637733513) (lf 810731499300421656) (lf 15637733513) (lf 15637733513)) (node (lf 14698569875) (lf 8265069186607118663734) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445950943288) (lf 129752305074196) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11476885643) (lf 10939121708) (lf 11476885643) (lf 11476885643)) (node (lf 134702859460787) (lf 9150593950447406153752) (lf 134702859460787) (lf 134702859460787)) (node (lf 778319) (lf 9298167939321234718810) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 111063962566726) (lf 2105583) (lf 2105583))) (node (node (lf 10537312389) (lf 963880282359513160) (lf 10537312389) (lf 10537312389)) (node (lf 33538661785629) (lf 117653515911212) (lf 33538661785629) (lf 33538661785629)) (node (lf 66528037642343) (lf 16375513183) (lf 66528037642343) (lf 66528037642343)) (lf 3440927)) (node (node (lf 85837127537679366701088780) (lf 117653515894800) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7047028805) (lf 102262098051118) (lf 7047028805) (lf 7047028805)) (node (lf 7718199347) (lf 91268592222216) (lf 7718199347) (lf 7718199347)) (lf 3342667))) (node (node (node (lf 10000343173) (lf 109962102112272) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964941) (lf 981868287690653720) (lf 59926403964941) (lf 59926403964941)) (node (lf 7986667591) (lf 9298059835337991585850) (lf 7986667591) (lf 7986667591)) (node (lf 16980599027) (lf 111061815083046) (lf 16980599027) (lf 16980599027))) (node (node (lf 1140973575) (lf 123158389325868) (lf 1140973575) (lf 1140973575)) (node (lf 65424633159703) (lf 900805692213280796) (lf 65424633159703) (lf 65424633159703)) (node (lf 106994141370981130044981282) (lf 1004413776705437704) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 7305676356389798494246) (lf 17249050873) (lf 17249050873))) (node (node (lf 14429642899) (lf 1008923975214694486) (lf 14429642899) (lf 14429642899)) (node (lf 1548449) (lf 963870381587218476) (lf 1548449) (lf 1548449)) (node (lf 7449960491) (lf 1004418177570586674) (lf 7449960491) (lf 7449960491)) (lf 3391789)) (node (node (lf 846764701413179532) (lf 963869282075574288) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 50033081278475) (lf 1135024762163740718) (lf 50033081278475) (lf 50033081278475)) (node (lf 13724918087124272316468) (lf 81373255860236) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3178845))) (node (node (node (lf 11208351879) (lf 819744752580083736) (lf 11208351879) (lf 11208351879)) (node (lf 63225878470707) (lf 7379517368183718068248) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120885273) (lf 8265105225299742343240) (lf 8120885273) (lf 8120885273)) (node (lf 68727329235005) (lf 107764085456946) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3422724115) (lf 10939662382) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119897) (lf 8264961085922410414108) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876069) (lf 1062926485121916940) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 97862709346354) (lf 3326211) (lf 3326211))) (node (node (lf 88520954912905) (lf 1117015865977405536) (lf 88520954912905) (lf 88520954912905)) (node (lf 11953940559313576148996) (lf 1008919572671741996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68727060930661) (lf 1099000917779185732) (lf 68727060930661) (lf 68727060930661)) (lf 3424567)) (node (node (lf 1826967) (lf 1008916274136809488) (lf 1826967) (lf 1826967)) (node (lf 15906463885) (lf 837768494254080052) (lf 15906463885) (lf 15906463885)) (node (lf 16980549813) (lf 134149814779916) (lf 16980549813) (lf 16980549813)) (lf 3178857))) (node (node (node (lf 13490004103) (lf 819744752848519196) (lf 13490004103) (lf 13490004103)) (node (lf 1482805) (lf 9150485864056349065240) (lf 1482805) (lf 1482805)) (node (lf 999919527894007962) (lf 9150548944137946316878) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 9445872513900345131196) (lf 16375513144) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 29139004497941) (lf 963870386754863158) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399583387) (lf 9150548916650155622428) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047274567) (lf 1826872) (lf 7047274567) (lf 7047274567)) (node (lf 3408145) (lf 909830484996472892) (lf 3408145) (lf 3408145))) (node (node (lf 14698127515) (lf 1008889885857349648) (lf 14698127515) (lf 14698127515)) (node (lf 127008023060679) (lf 138546787516460) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943823) (lf 1062964968028889170) (lf 16040943823) (lf 16040943823)) (lf 3195205)) (node (node (lf 319523) (lf 136347495825424) (lf 319523) (lf 319523)) (node (lf 8781650092016033906830) (lf 8265123228703135580212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880279) (lf 1044912086343680012) (lf 16577880279) (lf 16577880279)) (lf 3506545))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 1466531) (lf 6715317487938654404632) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 9150593965840568942644) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 8560172032700990390284) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1138699) (lf 963877533110681628) (lf 1138699) (lf 1138699)) (node (lf 64325524299827) (lf 9150512885654113337368) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332555816989) (lf 8265123247394833252438) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 12617220156) (lf 1056891) (lf 1056891))) (node (node (lf 10182836931263069331460) (lf 1135007172595253302) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1126003273486450858) (lf 1008892085954936860) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16040927463) (lf 14966898758) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 9003056046445689634876) (lf 3178773) (lf 3178773))) (node (node (lf 14698373275) (lf 85764994203664) (lf 14698373275) (lf 14698373275)) (node (lf 7896134315035445444742) (lf 981883680853491758) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13577380161132323242088) (lf 1099008066416705644) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162439))) (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 963853888912719896) (lf 58827831894059) (lf 58827831894059)) (node (lf 16443400341) (lf 9150566945342316298294) (lf 16443400341) (lf 16443400341)) (node (lf 140754200477940) (lf 81370034929684) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 15944059559947) (lf 100066497314860) (lf 15944059559947) (lf 15944059559947)) (node (lf 134152566751380) (lf 85764994334748) (lf 134152566751380) (lf 134152566751380)) (node (lf 1843297) (lf 1135030259722092640) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 127556905664586) (lf 2023663) (lf 2023663))) (node (node (lf 1677910035) (lf 109962102440008) (lf 1677910035) (lf 1677910035)) (node (lf 12685107357) (lf 138546786975788) (lf 12685107357) (lf 12685107357)) (node (lf 136904835915977) (lf 122606687322150) (lf 136904835915977) (lf 136904835915977)) (lf 3211559)) (node (node (lf 103914386186389) (lf 138546786959376) (lf 103914386186389) (lf 103914386186389)) (node (lf 128106595147973) (lf 1008916274136809518) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577880275) (lf 107761266884616) (lf 16577880275) (lf 16577880275)) (lf 3162451))) (node (node (node (lf 882786900221427845) (lf 10939662352) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1351139265865949196) (lf 6715425574329711493144) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 135804116066455) (lf 981886980865081402) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 97867943788586) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892706439) (lf 136352529055788) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418983) (lf 1116978477548290076) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 1099000913752653832) (lf 1876131) (lf 1876131)) (node (lf 2105569) (lf 7748524314949199642662) (lf 2105569) (lf 2105569))) (node (node (lf 1253401) (lf 1135024764781297750) (lf 1253401) (lf 1253401)) (node (lf 581699) (lf 963872580610506796) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 129749620613176) (lf 15906726091) (lf 15906726091)) (lf 3457327)) (node (node (lf 516111) (lf 1135006070465789968) (lf 516111) (lf 516111)) (node (lf 14698537163) (lf 1117015860944044078) (lf 14698537163) (lf 14698537163)) (node (lf 16980549875) (lf 93467883945996) (lf 16980549875) (lf 16980549875)) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 981891931351760920) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617462112403) (lf 7600896311467144855576) (lf 100617462112403) (lf 100617462112403)) (node (lf 1549304248956272712) (lf 981894677446475848) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 114852675792889672121417788) (lf 127555295051826) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12013707411) (lf 963877534721294388) (lf 12013707411) (lf 12013707411)) (node (lf 1405189058262892568) (lf 9150422815860589019164) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 7315693637) (lf 1004411578487455764) (lf 7315693637) (lf 7315693637)) (node (lf 3383707) (lf 1062952873400696888) (lf 3383707) (lf 3383707))) (node (node (lf 87971199107208) (lf 138549404860528) (lf 87971199107208) (lf 87971199107208)) (node (lf 1876165) (lf 117655261069356) (lf 1876165) (lf 1876165)) (node (lf 13429788191944845590572) (lf 1044943972181205062) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309881)) (node (node (lf 6509830173) (lf 1117005965339246608) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 8265042163909842763828) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 6567806579146423091212) (lf 8121147479) (lf 8121147479)) (lf 3195245)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 10847144907794593103878) (lf 7895909108658213191704) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12470404365078690807826) (lf 9298276004821570879540) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528440295481) (lf 93468420816916) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5033517067) (lf 1008913529384468508) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864341) (lf 9150548914451132366872) (lf 64325255864341) (lf 64325255864341)) (node (lf 1567305453124927516) (lf 9150593984532266614870) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1007727) (lf 108864805060676) (lf 1007727) (lf 1007727))) (node (node (lf 12147925139) (lf 963877535123947578) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 1134992876326748188) (lf 1548349) (lf 1548349)) (node (lf 16040911047) (lf 14966997074) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 9003074065242245660740) (lf 3391773) (lf 3391773))) (node (node (lf 51129237069837) (lf 1008892084880637968) (lf 51129237069837) (lf 51129237069837)) (node (lf 1646665) (lf 1135006070465789998) (lf 1646665) (lf 1646665)) (node (lf 1657395039200723048) (lf 6936606350433440595976) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3293511))) (node (node (node (lf 872488965) (lf 89620398407696) (lf 872488965) (lf 872488965)) (node (lf 102266058326154) (lf 1116976278525018136) (lf 102266058326154) (lf 102266058326154)) (node (lf 16376283284) (lf 9298167919530025418806) (lf 16376283284) (lf 16376283284)) (node (lf 2056315) (lf 1062930883168403476) (lf 2056315) (lf 2056315))) (node (node (lf 9887652990688889487364) (lf 109955995164716) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339772796967) (lf 981870486713892892) (lf 31339772796967) (lf 31339772796967)) (node (lf 140752589668512) (lf 1004384089891045384) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105473) (lf 16375513180) (lf 2105473) (lf 2105473))) (node (node (lf 3691175955) (lf 1135017065582231587) (lf 3691175955) (lf 3691175955)) (node (lf 12685058205) (lf 927840484519739436) (lf 12685058205) (lf 12685058205)) (node (lf 16712016101) (lf 1004413778987139114) (lf 16712016101) (lf 16712016101)) (lf 3162411)) (node (node (lf 103914654638221) (lf 117653515911184) (lf 103914654638221) (lf 103914654638221)) (node (lf 128106595147913) (lf 981897974504865838) (lf 128106595147913) (lf 128106595147913)) (node (lf 16309182643) (lf 127552476479496) (lf 16309182643) (lf 16309182643)) (lf 3424599))) (node (node (node (lf 2617319431) (lf 734172511369134104) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 7896017195049270280216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108007568553853078) (lf 9150593969139103825978) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298289549712696230074) (lf 108863060230186) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10035172900632860393480) (lf 102265520603182) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135252212596902) (lf 7896017197248293535772) (lf 135252212596902) (lf 135252212596902)) (node (lf 1892515) (lf 765688908842614796) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 801734198334734378) (lf 3219847) (lf 3219847))) (node (node (lf 31337759285257) (lf 119857707090010) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 1116994970222805036) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 909834883244310596) (lf 16846250187) (lf 16846250187)) (lf 3227955)) (node (node (lf 1319063) (lf 1116992771199516688) (lf 1319063) (lf 1319063)) (node (lf 14698504331) (lf 1135043453861691438) (lf 14698504331) (lf 14698504331)) (node (lf 16980582645) (lf 107761535320076) (lf 16980582645) (lf 16980582645)) (lf 3539297))) (node (node (node (lf 40133852274697) (lf 83570400452632) (lf 40133852274697) (lf 40133852274697)) (node (lf 102816619585683) (lf 837753101091291160) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 9150593976835685220424) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 13153894456) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12013756563) (lf 98966986162228) (lf 12013756563) (lf 12013756563)) (node (lf 94902964506261946789871642) (lf 900805694897848348) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15638241477) (lf 1099000914557960212) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 1099008059235991608) (lf 3293449) (lf 3293449))) (node (node (lf 3959660571) (lf 83565836697616) (lf 3959660571) (lf 3959660571)) (node (lf 56630687883271) (lf 119854284357676) (lf 56630687883271) (lf 56630687883271)) (node (lf 1957999) (lf 111057050501194) (lf 1957999) (lf 1957999)) (lf 3440955)) (node (node (lf 10805813401) (lf 1135024762163740688) (lf 10805813401) (lf 10805813401)) (node (lf 12322920488879339913230) (lf 8265069185507607035956) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986798647) (lf 6936777489418304241676) (lf 7986798647) (lf 7986798647)) (lf 3342701)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 9150287705672744402968) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16309215443) (lf 7896107283534492270646) (lf 16309215443) (lf 16309215443)) (node (lf 8121131065) (lf 107762072190996) (lf 8121131065) (lf 8121131065))) (node (node (lf 13624254603) (lf 1134996726765027356) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 9150566928849641881624) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794719) (lf 9298276023513268551766) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 127556503011396) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268876933) (lf 1116994973108994106) (lf 10268876933) (lf 10268876933)) (node (lf 33539064438813) (lf 102258474074156) (lf 33539064438813) (lf 33539064438813)) (node (lf 15503777959) (lf 15571083368) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 9003074085033454960744) (lf 3522845) (lf 3522845))) (node (node (lf 51131384569877) (lf 98959536521232) (lf 51131384569877) (lf 51131384569877)) (node (lf 7047028807) (lf 1116992771199516718) (lf 7047028807) (lf 7047028807)) (node (lf 7852679219) (lf 81372987424776) (lf 7852679219) (lf 7852679219)) (lf 3244363))) (node (node (node (lf 4630618117) (lf 98966985670672) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578863022218) (lf 837753097467314200) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1761367) (lf 8265042167208377647162) (lf 1761367) (lf 1761367)) (node (lf 8255332443) (lf 103365233573926) (lf 8255332443) (lf 8255332443))) (node (node (lf 85771370446980) (lf 117660831105068) (lf 85771370446980) (lf 85771370446980)) (node (lf 30239992635415) (lf 1134992876326191132) (lf 30239992635415) (lf 30239992635415)) (node (lf 876647) (lf 882780300131205128) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 6567806593440074252326) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282175639) (lf 113260637323342) (lf 12282175639) (lf 12282175639)) (node (lf 516155) (lf 98963563118636) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 882803389875388466) (lf 1925227) (lf 1925227)) (lf 3309867)) (node (node (lf 846764701413228692) (lf 837768490630152208) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1044945627757707400) (lf 1008923970718318638) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727597867061) (lf 7231970428395444469768) (lf 68727597867061) (lf 68727597867061)) (lf 3359067))) (node (node (node (lf 10134560903) (lf 107212584615960) (lf 10134560903) (lf 10134560903)) (node (lf 30240126951443) (lf 9150395792063801491480) (lf 30240126951443) (lf 30240126951443)) (node (lf 6510272537) (lf 8043708267617806041160) (lf 6510272537) (lf 6510272537)) (node (lf 70926889558125) (lf 134151828045866) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1224996691971768328) (lf 119857706909742) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339772813337) (lf 9150395794262824747036) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990851) (lf 909804096918732812) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 8707709972986590625834) (lf 3285391) (lf 3285391))) (node (node (lf 3825475609) (lf 123156241973344) (lf 3825475609) (lf 3825475609)) (node (lf 1459221259681833026) (lf 109958679560236) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1941613) (lf 122608700588100) (lf 1941613) (lf 1941613)) (lf 3424565)) (node (node (lf 1269903) (lf 1135009369000722448) (lf 1269903) (lf 1269903)) (node (lf 1663173) (lf 7600896326860307644468) (lf 1663173) (lf 1663173)) (node (lf 16712114357) (lf 9395994636) (lf 16712114357) (lf 16712114357)) (lf 3260771))) (node (node (node (lf 9740205143287027277828) (lf 89620667007004) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8929043885775664726162) (lf 8043681219631762702360) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608357357895706) (lf 9298276015816687157320) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224653501) (lf 753720) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1220629) (lf 1135014320561684532) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 9150512887853136592924) (lf 103916399648939) (lf 103916399648939)) (node (lf 1099008067021611204) (lf 14966734898) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293453) (lf 8560172059089269456956) (lf 3293453) (lf 3293453))) (node (node (lf 10537361555) (lf 837753097467133968) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821732469624815622) (lf 1117015860944044076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584210991) (lf 1099000918181838922) (lf 7584210991) (lf 7584210991)) (lf 3350935)) (node (node (lf 15100813465) (lf 123152819290128) (lf 15100813465) (lf 15100813465)) (node (lf 16040714439) (lf 963869283820683316) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 891789696731381772) (lf 16712130791) (lf 16712130791)) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 1908873) (lf 819738698689380376) (lf 1908873) (lf 1908873)) (node (lf 16309182611) (lf 8265105215404137693238) (lf 16309182611) (lf 16309182611)) (node (lf 136905775554793) (lf 134150351650836) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13624369291) (lf 4496670764) (lf 13624369291) (lf 13624369291)) (node (lf 134702322573461) (lf 9298167903037351002136) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843423) (lf 1117012562409291866) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 127556637229126) (lf 2105567) (lf 2105567))) (node (node (lf 12147990677) (lf 963880284506996808) (lf 12147990677) (lf 12147990677)) (node (lf 68723570810925) (lf 119852807602220) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642341) (lf 16376389748) (lf 66528037642341) (lf 66528037642341)) (lf 3473695)) (node (node (lf 85837127663781805736280084) (lf 119852807585808) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4899512329) (lf 1116994970222805038) (lf 4899512329) (lf 4899512329)) (node (lf 16577896691) (lf 93467615510536) (lf 16577896691) (lf 16577896691)) (lf 3359055))) (node (node (node (lf 13221568645) (lf 113260637044752) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723149) (lf 1008889885857529880) (lf 59927477723149) (lf 59927477723149)) (node (lf 5839052823) (lf 8265069188806141919290) (lf 5839052823) (lf 5839052823)) (node (lf 16980599019) (lf 115459861659686) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154255887) (lf 10939662380) (lf 3154255887) (lf 3154255887)) (node (lf 93694038668630720082395158) (lf 963856087935991836) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892581) (lf 1004418174752014344) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 801731996895559718) (lf 17249050849) (lf 17249050849))) (node (node (lf 12282159239) (lf 1008923977362178134) (lf 12282159239) (lf 12282159239)) (node (lf 2105533) (lf 1008906378532012076) (lf 2105533) (lf 2105533)) (node (lf 8255266859) (lf 1062972119552196658) (lf 8255266859) (lf 8255266859)) (lf 3457325)) (node (node (lf 270351) (lf 981883680853491728) (lf 270351) (lf 270351)) (node (lf 12175328519692063694914) (lf 1008926169741606958) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13724936101522781798452) (lf 666609714423037964) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3244381))) (node (node (node (lf 13355835527) (lf 837759151089598488) (lf 13355835527) (lf 13355835527)) (node (lf 63225878437907) (lf 8264961083723387158552) (lf 63225878437907) (lf 63225878437907)) (node (lf 8120967241) (lf 963880278936961096) (lf 8120967241) (lf 8120967241)) (node (lf 68726792364093) (lf 108863597101106) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570207763) (lf 136350381572142) (lf 5570207763) (lf 5570207763)) (node (lf 1405154423445291032) (lf 9150404801462079504412) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 7315726437) (lf 1099000914021089292) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 1044932977064607794) (lf 3350935) (lf 3350935))) (node (node (lf 720660063086346376) (lf 1135030262339436640) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1459221259480481796) (lf 113257214492716) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129722662957) (lf 909835982755938374) (lf 62129722662957) (lf 62129722662957)) (lf 3522871)) (node (node (lf 999887088542466190) (lf 109958679560208) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1941701) (lf 9150422829054728552500) (lf 1941701) (lf 1941701)) (node (lf 16443547829) (lf 747674507715854348) (lf 16443547829) (lf 16443547829)) (lf 3211625))) (node (node (node (lf 10268778629) (lf 837759151358033948) (lf 10268778629) (lf 10268778629)) (node (lf 33538930286643) (lf 9298059816646293913624) (lf 33538930286643) (lf 33538930286643)) (node (lf 1126021967331868826) (lf 8265123242996786741326) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609606975676) (lf 107764756545596) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10182728842672787832836) (lf 963877534855512118) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001394393259) (lf 9298122869240100470812) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047274535) (lf 14966816828) (lf 7047274535) (lf 7047274535)) (node (lf 3440913) (lf 945859282015502396) (lf 3440913) (lf 3440913))) (node (node (lf 12550627475) (lf 83570400100368) (lf 12550627475) (lf 12550627475)) (node (lf 118210990497927) (lf 1135043453861691436) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911055) (lf 1099000918718709842) (lf 16040911055) (lf 16040911055)) (lf 3227973)) (node (node (lf 352291) (lf 1135043453861691408) (lf 352291) (lf 352291)) (node (lf 1695945) (lf 981883682330198068) (lf 1695945) (lf 1695945)) (node (lf 16577880247) (lf 1098955282677432332) (lf 16577880247) (lf 16577880247)) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p30770 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2da2dfc6d7100616fa365c22b0e5e1b2c3bd835e8f2718140a182d08e5b024c39647898f26203c3bd472d803a005404880850e4f05740ad81de8e4b13a401c835e8dcf16b432682788db718140a1844c8d0b02c43c9880f0de51a0e30f86210d5916ee320847e8a7b025405b42eb8a72159a14cc4b90a4908b63258306838f025411940e38246008c05b406d81ca038c0ef40078182001c11683e1045a00cc175406b80d20882004c5250f361c92003c06b017e01b406080b9038e001c1f0800884c708ec728400989be00cc018802d0012000c6818e1707b60a6474a853907861e4c3ca86cb0d9e1f743f288010e4e1e246ea86e71c723a3c101834f00ca145c7938263034a06ac059872c800f0f8400345018d061a64342420d80c600aa003c0331d2e3d2c7a4803307b60a6429e87950d9e1c9c3c986cb100214e474a8e970062385c00380011e8e083c1068e8f096212e427c82ad075614d43048e6f055e39747928e9b0db619642dd8223051a14040d88e7e9e4b081c14f8f249e9300cc74b8f491e97086c71c4f4980663a5c27684dd098e131426083db053214f43ca86cf0e4e14e40188e171a0600b400380011e8e083474782ad07561b6c1118095046a14040bd81ab03be3cc407180631e6a051236dc0330062385c72686db1cfe06c455e453d8012000c29e472d9e6a077a36fc6df0e593d1e00480070002141410783751e8b1cac3c7c7c30f1d3d0e34b858f10423c2e41187f29d23203c3c947878d961e1a6eac007000213fc10747ad8f0e1e6e40787dc80d701ac1f081c68caf203c397406b838e00cc03582eb87c63a62035c03300d638e40e38657031601b406080b9005a002400184df07b60a6474a853907861e4c3ca86cb0d9e1f743f288010f121b9c747834f00ca145c793826385d63a6c13180330062385c681802d1cfe02dc15080230126048c09c833d03bd0bae26f86590dc2185473742638cbe159c11d82ea838f00cc0178dcf04c603040e346d38a7e1e520e3c02f0066373c004800307ae374c29c83c30f2e1b4c3d581c68ed304e40ef47518dbe1da236dc009000e000c11d82290e5e1cdc36586db0fca1e6c2b383c30cb63c2a3a7c6d70f591b9e004800109fa0dd2372c5250dc71b3c3ef46e18a4a12e42dc465780d60304116803307c238e410d8e968ac71b5c3a8453f8d9e1e22035c18b018201ac28041c7806600bc0188009000a36f46e7842508520f5c6ea8dd71bba374c2ca81c68a7b14e41e14501806600b411682eb816e02541f08e4c845b00cc0178031001200140018dbd1b9e109421483d707be37546eb8ddd1ba6376c2ca846f0a720f0c2098797100e1eaa035c06b031602fc060822d006600b4004800700061b8c2a08229078609661718736845b00cc01780310012000c6de8dcf08520f5c1ef8dd71bba374c6ed84e50cb215041e1856703931e4c40787e4838f11bc209406b817e01b40e481c7000e0004035825909fe083c39287270d961b3c3ee87310fa608b4259853b0a7a14fc29185250d6e16343f986e71042183434b422d817e071c0e181bf005e00c40048007000608b418b819b0e1a1c4c37386e50ed61cfc17982470c72137c25e4259831602fc0608033005a002400380030002096410787270d9e1e5417580b7012e0a642a083c285d700cc01780090006373c175853b07ae0f0c6e94259831602fc0608033005e00b40048007000612dc12c8317047608b439b86db0f363a44175cdcf04c70f7c6ed42598a06140425c84b7096201ac0c580bf0182071c0e181bf006600bc018802d0012001c001819b0e1a1c3c38986e70dc21b943b588210fea1cfc123825904c60304019802f006200240018dbd1b9e10a46ee861707ae195c6e9880507860b8e36d879a84c702dc04b829907861e4c3cd86cb0db61f9439b822d05e61a1c31a858f0ac50966019802f0e9d01ae12c80bf00d600cc01780070002098c10787250d961d847a1874e84c702fc03581c9038e070c0df8033005e00c4280850304c60bac176819b0e1a1b9c41086970e9e1864171474f8e9e372a7a1c2af05bd1d3e1f08e6e85c7001c00082af05c61d3c1064f41901e1c923a7c725101e1d82131c4b9096e001c002800304c608b43a78f3f900e1cca12cc1c3037e00bc018831d03361c4c372873f048e14ec12c8001017e001c10687270d9e1e54017818b018200cc016800900060f0c3718dcf07ae374a32bc6570b713cf627f85249d230f0c37147118012001420846e3816e025c14cc3e11d210966017831d0062070c0df819b0e261b9439f82470a761c4437187570e1e1b843fa870d0dce208405f80070006000415c82af04b2095414c822d09ca1cbc39886cb0d9e1f944008727041e13fc28086570ac6163c35b85b88caf07240e386570ca61a5a79dc0d71e731f2479bc7fb0e013cd609e814100553cce09f813b00553cc609a813300553cbe05f80d49e5b071c0e1863505ea199c795c76b1046204a067c0ab019d3ca6101822e9e4f0e2c1ff838c9e4b039c2d282769e47073c0ea81b89e3f07bc09b81669e3b07440eb81b8850f0a1c78e8f1f1d190a1e143828d04fe39aa790c69902f60c2278fc2831cb53c7673682879cfa0a1c72c4f1b80ba01840ef4359868a0d6278ccf191e3600bc6de4f1b9b2e3c6601880351b15) (ReplayFast.packedGroup 6 0x1b5e01d86d68f871af47ab41c7840a071a127c33b049d08ae0ff822a845307fc11444ad892e12b21b8c34706e10dde1a3837685870ce4161421183fa0842107c1fd041d094619d825087870d241e142bf86720afa178c33705e1093619d824c8f770d3c793477980720d62208c34b08210dce1a3837286eb0d1c1ba4379868e0de2206c34b0819103e1a5840e88ef126423b43ed893a0fb238ec7790e391dd63bc87748ebf1de43af474b8ef21d2a382c7790e09072e3e681ca8e2b1f3438a47a38f9a1e8a3bbc7cd0f751c0e3e6870280231ddc00846f98eee1be2378c7770de11b663e186d88def1f0c37b47f98ff61fe23d0c7fb0f411d1e3fd87468e7f1fec39f4757901a1d5a3d7c80d0f5d1fc640b88148f73205c3dc476d902e1db23aac8170ea91cf640b873c8faf208c3eb46dd90461b723dbc8230f6d1e7e411879e8ed7208c3b5475990461d622f9c7f10be5200e3f888028f831fc43e047b58fe21ed23b2c7f10ec91efe40387be8f2f201c3cb46f5900e1bd23d9c8110f651f4640787d08d93203c36447a7901e1e9a34bc8270d2d202641586968fb7209434b47d990521a5a3ebc8210d2d17ce40485f2897b1f5c25e47d58faa12f23e9c7d309791f463e884bc8e471f6c25e47218fb212f20e5c72103951c7e38f81ca8e3b1c8c0e547198e3a072a36ec7190395004636e80108db31b6400846d58daa0042368c6d100211b3636680108d931b24008470f83ce125c25687c7102e1c3c0b7819f102a18d433287c510461dac14482f29ff70fc41ea42ef866e0bba179c33705e50bd619b82f488eb126423a4441893611021f7c49d07dd0f061a483c0878b0d241e243bf86920efa209c34b08253f961028fe48b7712842dd44af893e12ba7e3c6a31f8d3e662518f989f9f08147e74ff983da3e1a7c0c5af1f0107ce0f98f589ea3016c7a846e7840e1b9a7adc3371eb51bae1a386ea9ebf12847af43fd894a0ff2117c205045d08ce10282329fef0814118447b894211ea1eac35107a9085e10182169e5302647944273840e09ca13bc20704ed10861a9842087170d3c1c5445189461142227c4a3089d1136251844c84f7081c13d4275840e09d213cc20704f108de1028236871b0d3c1c64389869e0e221c2c34f07090e1e1a783868893128c224444b8946112a241c4a1090511fe250847e88fb128423e4481894212027efc34f1fbd08d610282348db7128c36d41bd840e06f27fac4ed0bc13fce2128e749fe304540b0471b8e36072a7f7c03906b93fb626585e08ebb20343ae4feb80ba077a7f4c5bd06ba3f9e3c188049fcb02641194fe38a2a14343124fe180b201941db4fdf80ca145c1c6435d868a0d727eec5fb1fb704dc1684fd982de067a7ebc1e70f9e067c38bc7790e2d36e63218306833b02ac7b3819c9b3304dc166480b901a202a6c7cd8f1b32065c0cc8d889b33366c0c98d929b1f36646c781951b713f5634d86a10cf53f4e1a2803902063e3c1ae4fd1894618041be844e9f9f0d442a984da9f9b010429e44af83ee12ba39cc53b011212f411487db0eee1ce27e5cfc303de07540db4fc983060c2a7e3c69d0a861a027e2c5150a221ab2130c20104c13f0e0f7815e9f83190c1844fbf8d820d0a7dec4fd00a2149403987e30ddf1f0c3774fbb83ea3ee619883429e17163c3a0cf0b0e813ede05f82508a07140c2cc82b9097a084436f87da9f6b190c1854fb382f606e211ac553014208d27d8c6b10b6e19927d7c4e30a493eb60ff808904551b2e11e86ca9f573c9c1db4fa993f202ac5844fa796e22c1405589f29f4b119462e4fa388ba115c22d8c6e9f43285c4c080ab145d3e7e0ac81511b7d3e7635086990c553e6e35986649f3304e42264f97806e0d7a7cac1cd03aa05827c9c5a308590d7e273835e8d97139c29d834503fe022401b86ca8f071f0c3c14f91839a07540b347098f861c223efc4f10cf21782392c345032a1c943ef8f8f8f0a1c2e3bb870a8e671324265864e8e531b1c0fc83428e031b04340412f83da1aec24b8577067602fc17487c50f92208c3fd87190e82208438087f91f1a094406980d50b1a163c11184ff009e0224017853b09be08ac39b87330f86201c36c87d50e52004425e8211025e17b40e5869702d618bc1854f8d8aee0cec05f824e9f17205440b87f49f1315dc2b0858c9f0f125c35d84ac8cb7139432d85669f0b3dac35e86ac9f07023c114474d901e1d320b4ce9909ca3a6a0b2c165039e05a27c0c0f308410b0619c82c09eff1b3c3be435b80660d6a7bec4a31e6a00ac0bb81de9ef7208c3a04f79892e12b40ce8f778f8e3dd640b870e9ee707d47b8c13902cd3dbe2c78f6d9e161e7a7b5c63f0c7a136a7b4c54b0b013d9e0e180d29ecb19043404f6382e211da7b0c5770b1d3d7e322841b08fd1f2e3e687ca9ebb0104036802a8c5b04dc3164f5b8c7605d41794f59893e12ba7abc5cf0cfd06f62d780f304ed06ee0dd81cd03793d3e25e8f4f0acd1f7e14480dd02091bae282805306ed1b3e40886ea8c5b07d40b342998efa1b3c3ef82988c5318b434d86289eab19642b34f538f0e1dea1abc34506ad3d4626284bf075a0e227a7c7e5101e1f427a6c34506bd3d2e0fa81629e9307bc0b14f47836202da6eac0b7034a06ac0ef47e986b6159c3cdc77f0e5f201c3f446d7835e)) (q (ReplayFast.packedGroup 6 0x283a892c4150891311e31a8633188d448e0bd830aa24305f41e68480a23f416c873802aa23b07c47df502582f2031481250cb8262432a88dc2252085446629a8220a22f06b4036511584fa438414350a3a1460d72889c549046544460ba910f8ed60bd2886d0c7030e411c185510b8c764342859c16f0c76121c17a90b303412e363eb8b8c9e4f079438187151e4d44261ea83e4a20f03040f29105a0ee3ce679c80d2a0ff1aec0f6907ea207042c08b802a8e3f1c7c0695101807602da87fc41508994006800819aa1fb13c42f050fb809e084287cc1e720ed43de3198666a1eb0a3c14482c0a1e742cc0cf50f184f21b9c2d7847ea1df00f404250ed82760b32875c0bf2016203a3d0c7a10f9143a616685ff04f1439e0bb810d0369439612a8f5aa1c7095417950d982624362870c0e704e5437e0a1844ea1bb04e422750db9f06199286cc49b066e17c412a82c10ebe2022796c2251e593e2635a8f88a1af3e0c25650c9a1921054350847ea1ab0d4c1a8847ca1a705f4086841d036a0f6c23e50d1844a3e3485882f4a19f08947c650cd82f606da412c1d5026a04cc814905b1049432e2f882c0a193105423e844d079e3cd2863c3cf218b06142404f579eae059c0b281171e613d5e03c807f1e623d5a605c5750df61c0c3cf87fd1815430e00f8122a1831acc0f28561217f02ac41450bd8e3a1e9285dc1310be220aa85cd00901a942de31a8633189142d640f81a0a1671c543b950b18eda1d0a80fc561203d42be02080b68e1f122c38747d38dc61f4a856c0831ee53d561f783ed09fa3d541e250ab82e60bca854c6f90f09429e115804f214b1b6439b46d18f2e1b42851c52521431b8c3be509f807a3cec015509d8a260e2a84dc641205542667ba81a0a12f04dc0b15047846608bc2a990469f7b3ef4407509584460c2a3dcc7b90f8d424e06080d2a0ff15d406088288ac704a409382610ac61b52607c16f181d41b63a0858ca09b05dc0bc802a981f0c6c8364c0b87de0e5c2c74c0782fa06e238fcf370e3d2e363f9858c938b41fc4e24b3983de04540b149c5938a301a56bc177021a06da52bc42907c9271659c8c0b138a2b5c8268b8d03e2295c7df8c0ea10715dc05f87a50f3e1c143a587f32105295e35d81ed21223fe42b08a57014a41e2848c577017e1f143e48f7b1e6e1fe4841cf8d2106034a847c69b0d421a023f7c6f90fdd42362fe86aca11715ec1f650898b521ab2843c57b049d42160f88fb2a10708f42c64f5585c61c82600c03701612fe6325830a94af41347918f55090a07340f78c0114ae115c5fc9081882a11fc350844c9eab41342428f55037141fe8268728a0fb1afc7ac507b8646380a83cc0bf0aee20a22b2c31b0ac92f7e05f80d295af2f7c56b5077891641d635a84ac97bf413439489c517be301a839c2231f192f7e0f2904d18162ce45c686bb015602fc2bb905510522f7c2ab8561181e41c63218700a0df05bc836c63505e941ae0de8308a0d315247fb476989461da2833c6412069419608881090055417611282f4a09b4134199905ca0c704540b250618c82417e0be902aa0bb303c605904d061e0c9c59c8bdf20222e3282dc0b5023a06d2826cc0b138a2b5c0f2904d15ae0ca459c8b8d17be41660559054a0af19048195055817e08940698f8d20a73dec37d50519e660b4a827c0c307dd413656b8c0f167227145c68c0b2097079405580bf0aee1acc80bc561105117be245857889071934241457983ce02ac7fc90170f92070c79b80d28acb18d40b7833709161ad40f384970f8a1f1c3b58f750fe20bd4179819f0342199c3328821011214ec2cb80dd0aca1f9432b874d0fa208a413085ef0af21f5a80ac575202909c6323817f04e20c32824c1bd0619411e0c38480a08b3dd438d481f8e2e207a821c1750c760bd2820c1a11ffe034a81fc361085540f60e881db02c140ee09b82d2a0730f1c23e503787c210b27c4cf89095940d60be8480a067105423d50318aea0fb2817c517071511de0b884890c6611da816c777103940ae1e38480a02f079c80b502983de04540da50278aea406c1f650258796028a80fc6b3203e3fe2808c635101e15dc11287f31ef61dac808824e9e5b18d43338f2d10263dec12750238ffa163a810c3c70d13061c32684808b231a9c227458b8b221a242c5501f8f8e1f243f887f90cce1a3c2c6501d814a406e1dc83e4a03315ac2ec867aa02f3fe47bb81a0a02b03041f64fe79fce0d5a809c641090140460e182f4a01f12b4806c7cb0ff9402e3ff80d4a0131e7c37d50078af60942802c7ff0b1d400e0d0900181ae3ffe79b87129ffb1d3c3c04fe98c6611d27decf8b0ccd3ede0ed81669f13199c7c1c7f10f8d3de67fc8f3901a93d9e3e584ac9ec71e0c3904f578056042c0b14f5582fa300279dc05500ae077a123c73f048d3c9e7b381a09bab3cec7fc482b83961f62414c0d30b1a1ffe38287fe904f13a47f44825816600aa411c0c101a91dd63ba87ce8e7b03cc2d7827884871cf412148218cca1394333419d83ca067240bc0411ba91ce60ff87388fd30d143f446e189c21b82281c1fd0a0520561cd8fbc9023079c7bc480f8d663e22406c4e51ea9033e0f280ce8463080c118480786763eda1afc34506bd0d6e1a2835a8e4b00e439247fb8a823e0a3e6c4991ec5) (ReplayFast.packedGroup 6 0x11bc6a98d3118fa164c3e943eb9aba184c2708349195a128c25084a51fbe353427e839707d62a5c2378d5306a63e046988d3918fa164c10087d2952f127c25184a11912326c22b8083152d1256239847110550fae24f84a3092a128425283ea84af345c6ae861301160d2465686a90d3e188c24f84a3092a12842528cb9005e0e8c12b8d231fbe35341db83eb98b231bc6348c6107d60fa425584a908e611c421f843d1055095e1d18d5d0c26138425184a103fa13fc02785250fba1f847a086c9100643ec21583531f0234c469c859304ae16f2660c6a919fe1a7c31184091a2e34a43098d33198134a668b8d4109fe13f46944d419a2e1aa434f8623198234d630d8d489a6713fc27e8d2f894612946788fdf1a0d34a625184a51a523f7c6b54cc1806e138c1a280a5093e128c0ec84a1198235dc7a6877b1d2234bc21583531f02350410087d118fa322464d8457152e40a47d34c7d893e128c25283bb190631f4243845715ee04548ff4d31894612848f04d2f8946128425d8593236647846bf4cc1806e138c7a68781100633042154d2781ce09e2660c4e30946128407484210b26134426185b90ca219642b68d1a881333fc68b8d711b06022c2708d2f1a6210246ab8f4d0efa1b8c30991528813345c6c184e10d3e1aa42128d7b0c46184c20483a3072e33049048d64881334bc1a4849f094612842528d33087235947ef92091a4e33040fe804f0a4a1f743f186c90dde10248c580729a67128c1b08c609a6334bc0008005006e00bc6ab8cc1084a48246bd8d650b2a10e41cb918e9a5f128c25284ff09fa349c7ef8d6499ff33fc6714d2b88de470a67fcd131a2e10a42138cff1a56342c681854109c600dc7a6877b1d22484a696c5a501ce0a7c13c4d2b8d4a07646968d2f1a6234cc271803708de0e747a6877b0efa3a443d386e32366470c90a84b71a5634d42d280e7053e09e418587df0c123eba90ac539242746cc6874cff884e10a40528d1703a607642508d031a26343c68584e3006e3d34237808b0ef61e143c087a70df21f048e18cf70b4a039c14f827905ee06e467f81990162124418f8ad0a4231524907c4f10cf215b2906c03b01090dd6029850506e9482e2318c7c8dab1d3c36a46858d0a0f12904c4a3094a48222dfc5bf0f01482602d83a9070d481e2658276901b08f440651c7a38e1e12902c4a1094a0f56050855307a9480e2d28278a403007405b51ff893e12945418455150d47f62a4856ca3f7127c2509160a3f3128c25091dca3ef177433f51f585a20b4c134821509b547ce19781b6942328448f98a9309162a628f9c48709122a7a843c0c3210d47c60f391e7a3ce12b28f7cf8f01fd47b623491eb8f661df28f4c6bb1ff2479e806858ea3cb18ec89c90e4a3c71f8c3c18356a3c303a421051df88ba2fd28eec3531f01476e35f81f2a25b19340c3830aa05f01948174a11942244b450950a1a142148a8c4c39d09c646ba4f6d18913d9083e029820ea367022c8d951d98976104a8ebc50b0711469e8d38278a3ab190423d51d389fe013c10751d18116473e29c83c2a39b14ec11e8faca397190c33e50fb89fe43ea8e4c4fd073614928e3c70b020547162328b08a38703842ce8412a383054403947eb90061faa8dfc3ab0a693f4e0a783a11fa546f624d8410a377142c29a51b989d614d28dbc6150b7946d600b801f01091bfe3ae86fe901b14ec40651b388de0f128d8c39b233946be30d8524a35b022c1e151ab81621fbc17551a98e6e1bdc8b951a789a208da8d2c03306ba3dfc03851a38f0e1dec1ae51839fee460c11747198eba1c628d0c0e704f5467e8ad8741100d46760288072a33718544e2519989a217828cbc27504e6132c8cac01f042d02be04480ae8fa71f4c29251938a761f428c8c5410785463e1bb8411231b1d3c3c6518b88ae326a8c4c45d08c627a24f6c9ed1302115c4fc5187893a030c0e551858a2e019410b51838992460600e8216a2ff0564039517d89fa0dc28bdc05b071545e60478541078945de07985af04f545d62d28274a2e702240585171873e0d728b7c095045d45b61cd84fd00a20dda8b5c4290c4d45a61c984fd1f5d459e285838aa2cb16740708410a2c7087c315516194a6457e528848514b145762cb85bca2b715dc2c65159866e18d43eb515795962fac18d8bd4a11316b484451558c6a199a845c0c32115436e09c8160a1af435c3305077890a18cc35a81e720ee0c8486d5153873a3eba8a8c04f006601cc8a7cf7f06b108360ef80ed041945360c3864d08fd452e35e85cf0c4d45263618626a28f1b0c0f9514582de450e31a82f2a2831ad424284aca27f1b0c7ac509383da424a837c323044a41ba89ec48b034144ee3ae876ea2731db43ed51379f0619aa89ac46308ae325a859c5750b193d7604a82051eb93e960f390b285870b6c09585e905853c5e7d28eed0c2e3c5a7d2c6130c363bba7d1cc8f153a29e422c8a8a991f3e8c7d28c8ea2532ddc5aa846514552a3e5479128a267118422f8a1696e744cc5b98487156d44ce242848b155d44c6898913308aa31a42428c76a2672ba42458c62a263117c2298c89090a325a547c461151d44be2b0866aa25b121450c512b8c663e22894ca7d18c2118c53a4a7d88aa115c53e4a8f88be114c54740ed81e203b40ef512788aa))) (q (q (ReplayFast.packedGroup 6 0xb3a94ac6a30d3a19fa879d145063605bc87952938a0e14d26b5c57f1ad54a461368308a51f4a2426d528d88363e5a945c44d089205041c4528986a60d3c2245287840e0d4c2d784daa50b14cc315485790a6215c26d48c79186231c26d48bd917622f426d52838c7605d423a4b69a5062ddc2298b68a507117c22c8b64a5033a7c1ca8e96a4ff3cd4227527d882e3e6293dc417089149e606481dea4ef04e487f52758c6605c43329273903e067a178c63505e149c617b8ff6a4df12648f2526d88c62712935c023003e0322934c14305a9499e35c85b7226f122c87c8321226d49965bb82db167d498e0a78db2a3cb0ce48f24fd79fae12b2930c69d0d4e189292fc329066209e292ec1cd08fd48d691a8c6d08ca3292367c12b05811b3636786cca4b70e841cd8e8ea4b301b40a2525786f6160292ac5df06ce13da1bcc50506f1494e0a182d2841f1414107522ba45648a291bc0ef246d49460b890b521ed493e91c8480a49b0bdc153524b882a45320d1c48b21f23ddc0d1470f8d6a1c3a8f1d1e31f5d49266528aa108ae324a4dad249136a25cc16c8974936b0b6c16e89b4a493273c4e282d713012f4e61889c517a60b6c52a4c3198620b7416c8a60986330c416b8aa0a48f3ac46d883a11d3148960499224a48b00fc042524382f2060c19a524188ae317a91fc187061948f67bf8076a477118c4bf51b7a36e085a91cc18702fa0cd291bc2f904f148d6230923388c631ca918c415085548be2318b74a403004c900521f9cde487c6d1522d94561154513522b88c611745b25229945e2ddc22b8b68a44f1bbc39b5225835202da071c04101c51e3e395878f0dd5488e9118da7072236a2911c399073e3a3a910c3f700ca0e228efc01523bd487e1ca8e70a43b117c511521b81ce09da90cc06d0245038e0d880e2a42f03b4210521582320aaa909c463156148261d7805b23ad48167bf835aa3ff1f242c3c7f90b0d477e00e8084a3b3016c1c451c383ce44aa8dbc01d0465467e04e8232a32726144cc831b134d0fae10083ea9fa7138c7e94739847a1ce23f4c4e70fd1463e27091b699831394660512b890a44aa8c5c577233d44be359912ea27b079c89e510d8c9a4432412c1cf1049404618c90108e1f0c543874d7f8a0e35fa6b2c1ed1ac933662438cd898bb138c62e518989fe46228c3c0371e9945c619d9186a2a70c8c2f74229847a08a26bbc13f1aed451618d9144a23b0cbc88e47fb83fe1fea7ddc6c11f75437e0bd830c984f138c6134229811214ec11450bd89d245c27f8c60521bd3fbe28385090d590b062f482c087df12b43d083ee9f4f10547cbc17d08fd3e060f78ff09bab018c1c34d8383aa073c0da4d7f8a8613ac26d4d7b8a1e0e2202fc05f03bd35de10982d290cb422413c486390c6219426d47ab8f7e1eaa6b8cbc7017e27e214bc255052d35ae2be84da9acb02fc79c8ff89ac71584359858c9ac303042ba83ee9aaf07e43638f589aa7025411b4d518d3a1a8c33d4d4d8d7a188a6a4c1f1068535162eb86289a5f15d48f44cd982e23362685c1e7033d33be0f6914099b3079c0d04cb5893e12846328aeb091631aa62ec3931fdd05866898d2f072e32d40b08cd90872128c0e981d918ba33bc21481b498bb10e424f84a309420d8462d848718b933be1b08ae899b334bc1cb8cb502c2108c28d8cd904ae33bc0a98d4499df32d40e981d90a3605842118cd904ae03dc0da819503ba058c1b08a0a996b0f840b0c51b02c2095c6668cfd1a5e146c0b08ce3084e0f6c354869f0c56343c6858cef08de344a53ec5a308410586678821902c2054c0a88cb482c303dc0e981dd02c234bc1b5851b076e0e5c34f849f09461aa453a8a790c5629f26a1c5a50bc11f7e27887df0cf213442b64d4185ee0cd269ac46f23b246ca695c023002e02da694c48915f1348e000835c99ff06c48574cf399e6477c5294cf388aa118c5274cef8946128430d8439191133ae3c386ea995b07b46ea4b0f83fe137c8c9480d84ee0c323f5ccad161d095e12b83d919c6346c12b92051a2e33cc6898ceb1a06109468787eb0852347a3f5c4df0c26165440687eb198133ae3cd8d1f006e14ec11e808909be0e743f4835d0d961dec3c282e90f4e1be469680b119ee12248e184271a1d339e0ac9150998319642dc479b868a20343cd8f96997f16542de4cbd8046048a057c7850df202ba656cca1090e329a63ec0e70245318621c8c60984f0e841ad4409a1520d7212bc0a503a6076467f825719d606d421a8cef1a2e1a7c24f86a90c46184c2048c2706c22a5a613c3a3072e32bc9048ce6952f2bc42438c6e8813127c25184a119363224229836118d1095e67f840904ae309c63e8d170d3e1aa43118425195a11bc65e8361152d32f61d18397197e48246b14cad893e128c2508c9b19120d842298a9698fb33fc68b8c598c2634d2613cd171aee31643098c2698b31a7c3548622984f345c1b08a9707460e5c65e92091ac12a5e24f84a3094231a46378c6114fa121c08a8af08fa71e247a646d5a17a0fb21f5c3491a56038436a4257881233fc68b869f09461aa42528623198235446ae861304ae0fac6918a9708de1f4c6a9838f072e34c46a684cb07092a5e69181dd09461aa4250895308563e0469c82d5184e0abc6a147d389fe07f430984e10692) (ReplayFast.packedGroup 6 0x42a692c81de815b42a405653ab847e372a98ac4e326294ea626484c10a694e9e2fd82d0a74b099c16653a38bf640ea9d0d04d03654e7e0418164a64f4c9c74c539d87e248229cdc035032602c2291c4ff0a451d3629d856684c313fc15785250fba3d043a68211001a09823a9cd310855104e275856c852b165420941c185b2095431a85b703821d4c14a53998e0e03fa3acc1f702c507063ac876b03814e5e331868f0b114e5605f871ea7270ca47e053918bf211229c7c5d30b86136a9c6c2a102c54e2e14e8792a713142c1c25383830a4e0a9b6c03b26d94dde9be9377090142d685a866487a74df426d83d309014e1e0fa8342a70b142c8bd537786a213c49bb5383830200aa9c0c3cd08f541ce7bd9072a6ff1a7431392928907061c241537d8c8a192426d537b89d2461a7fec4e91ff94de628485fd09b5000e24e849900054dde2a384daa6eb126c24b8c4116ca0c646485373851e463a9aed36726ba4daa9b8d37106b9000e3c587870f2e1dec1e0800306b94dc68f584668f57127424c87aa9ffb0d747fe936f8b2a126424d840ca6d7126424b936aa6db025c015536b8cb212329b4c7b50f194d9e24e84990a720efa8bec49d093645f29b2c7b508d11eae04583c0891f06549b087ab091d4d8e0ca848ea6c3126424d80df081d4d7e1e0935d9d221ef29adc0e9005505ce0288372811b195c046822b02e61b221e2c53907894d662e085cd1ad54a062fd86aca4b701949ac4f1b9e36085a6d7cdaf24b64a029acc517071136be6d78da7072636a29abc601089d16ae2d585a70d5911462fe86ad0b561142795cf2b0cc9167e2d0859f0d594d560f283230156068294ec645253942fe0f290bea00f030c80353538bee17d426d53518d8a4d3e1978d48a69b149c9a652fb8d824bea9a6c52d1ed501de2fc844e80eb01dc0008074a697144c35653499fde14d29a3cf9503694d1631f868094fb10d453e842ca68715dc98153418aee16343a08250a6071adc9814161844a058288cc203099e131c88c533f822a06da458c8ad116200aa99ec5a504f54cee25f84c90ad94ce611d8e88a4a3079419180ab24a14cde2a2856ca66b173c280533386624cba998c1f920f94cbe2ee850082c3421c84587a30e91041e0b08d168203041c0028100a3e31aec8f8532b869e4caa996cc99194e1224583530b8aae4c2a953c5fd254d1b3e16d86cea4f717f493d504f8af6413a85ec03321794a36322928ca4fb17f493e52538c0a494a890c6492241125624c8494841b0d3c10646d5893a1b52864d0d52191158e09585629f574bd47d5522d823210d26bdc3f71af548ae6368c67090e2bba914d229245648b2995c50f09b502be057835ca6534c7474553279b9e08f4726531da63a08fc11d8dc6a63b4c746e6532586f63fc2991c1d508fd1efe3df877e88f3027c23c818899d733ac3bd53219b8a08e4718531fa63e39ea807c6bb201e16328ffc6bb23fe12b298fce49047a372a98ec23d047e392a98dcd8b047a367a2c0c50f07ee16028c8c08f23214c6672682391b9d4c5e11c8d9ea62b13a47594e3b809e014471d531389ce138c75851f7866247da988c77b1d220f12987c7890785479e35d91e6a61b3cc40b3523d86b600cc91e530b89ce05a2768c2251da14c263b88747210d4c1e2ee867aa60b089484353038a42163a980c171090e342a60fc5e7183d4bfe2278a8ea01b40342c5424d844a093297ec11f05554bee2e88624a5f328bc2308b58a3eb4a5c8fa52ab9b724aac7e052f795da118c505521da252118c90e52f5869e0d341db52f38c6605c42448474a4e749cc3334775a1f21dd460752f189e2350a92bc50f24ad4a3e93e928e858307540ed80a31e61070616081c105e53ec67c18fb08edb09543ed876d22894bbe0298210a5db047c0dd52db818202fc5d8419f8642067a7f5c32118a11aae35592db1fd6085a95dc26525760c221bcc05306f14bae2f389caa5d3115c5dd52e788c611745db49ed828e27b2972c0e908554b8e39e8d2d08594b8618a8ae0a493073c16942bf82560afa546d24925c22a3454d52e188c611746464a8d88aa2a3296fc50f07194b762d28276a5b7018496052d997d62f9c2428be49b7716dc6534db79b760e741d18db69b773bdc1cf8dbaa5af3fc454752d589da4a4a967c4bf259d49fe010801d0026084c79980669f471a8c34e85c70cf92a3e5478fa2925b04b40958c1692474a2493f491f925a248c96a8455123d24b6496895ca5ab117c4914ba388be11545d152d388a62bf2496c94508a624b2491c93f08b2248a968c1e703454b3e2608580983f17a460f52cd82e205bc62452c18d461aac34e92c0a597024c04881de8087010c05b52c98026005406452c781de0be413952c58a9a08ca961c09d03bd4b067e28216a57f4afc649845318e54afe22f845518bd4af604192aca577075416852b9885a10d42d185e0a56f0d4c1a6842aa56b07347e0419f8c6612240b8819ea5670d4c8a68954a0934534823904897030b6c5c052b18a9a3fda957c057028948862879220a55b04640b2481f899613442c0419f833e207c7d8519f860e467c18452ab830608ca954c48516e14a9e20b844ca54b07542dd52a388460eda950c36108694a7e0ea830ca53b106c1e3847aa537010409152998a8615b294bc203040e)) (q (ReplayFast.packedGroup 6 0x35221a7c6a707f90d3610b822083ef0cac86641a386363f62014c305060e073434c8342803700a41a6801b069e0d4c0d192890896509434d81cf085610b40fb812305420d0a0fbc1a327ee50149fd41a390ae068c0fb93f912b2068c42b81f727f24fcc4b0941f11da50bc430888f10ce126c26b802906a20d4ca1686b30876120c23d891304f218bc7ee89010be21db221dc1a310ae07dc9fc93f312c21acca168861111e507c476832106a60d3421585b3285e219c24d888b129a05c43198f9b103a204c3bb843b0fad07de42b81f7069a0d4c08c842c83ef068c42b84c503ee23b2262c867099a179c0d1849b10ae135c262834d06a610ac0fb85e1123e4fc4041894d12b2502ca1681f50c5a3efc480830f0652479448944cd8346215c0fb895c8347219c430885709ae1314269834d099a0d4c22a81a3112a10ac21680f7023227142f093f112a6212c18e88c69097121c9808f750f8e25947fc884a90b7497c7df41a390ce114c430885703464bd444141a390ae50cc0d18353069a10ac2d9842d01ee216c24381711a163dd43e393f303ce3e1c4b4485b890e079c35a92748347218442b92b710b6068c35a93870b9e4acc19a41a390b6173c0d1485ba83e215a0d1c5b310ce114c42b834d06a610b407b81a310d2122c97a89328347079c1a6835112aa23a40d19137014a216a434c0f70b660d441a9848321aa11ec696816b0c5e3f74685870d0e2a1dac40e866511ee246c871890890cf218442b834d06a20d4c443842b085a16cc07b811911ce07dc49f81e710ce173c4a4848b0d6a0c8493a893b0906243c69690f31fba095447f486790c2221c42b81f7127e079c1a9834d085a046447380f70856135c26289450bc21ae49f8893b02e2121c7eb831d116d07de1a9834d085a046421584d7098a07dc89f907d0bc1218642b834d06a60454216485790ae21846ab893e90c32184a018d5710d12186430886923b64fea430d3e909ae1314269834d099a0d4c8a3894d085610b42d985cf12c2236c0f8863328520c3c19381b1117a244c112817505ea1dac40988610d662562431c2d7219521864a689610c660d341a8866310b7155c1f24857869a0d4c253842b10c6115c43894030b9e4fa443a8867090a1ad431985b309ae131426984cd03e250a442d830f064e199442b911110c1218e1a9834d085616cc26b84c509a613344318463128a500c2e793e9129224ec24286b50c6623540f89429061e0c9c33288b7121e44464098225222121a6434845d12b921c622a845710e150ee0f781b3287307540b152f581064bd2a1bd1eb06b150d62998628a83f0d341a9941ea8670c3c9c35431a18222f2a17c33b11b550b62bb88daa3ff15d48ff542b82320a8aa14c6c50685507e2eb941ea84f17ec313486790ce115c4a65425869e0d4c9fe54238bf60b3aa10ce910ef6461aa0fc119086150760bd8304a8371b9c23d436d81c20d643bd8e910f4e1b241e1836d22c9469627491a4a40b481403954198d421a64313541788de45e2977c50525dd4c46047854126215056350867ca80302fc79cc1ed01a510ee21d84749e5b07b479c84ac91330c64796488b9116500444c54138aea50460f6900ea2ab15848aa540f839a0d0aa06d405016d502ea05895d0d762592a05c6b70d7225629fdc4d7098a0d341a9842d27f610aaa04c11514f9501e2b08e7aa80b07c41998fbea80350044b0540380520d3400d8353085a10ac2eb8122a803121c4aa53ff9d5e39941418e768acb43e438785649117222c244848b1299222e447848511154ff609c844aa7f7047c2f052f58a664bd29fcc1f7227d4fde2fc9288a7eb0c6c8aa46bf8d7e12ba9f9c5cf256d4fc61a8835323a94fbe0ea81cf036d4fb6743826384c63ab29f5c22527c94fa60be90d4a7cf1a8c1fe53e5a126414c84353e3a4061cf407785baa3e707c48f9524da49a0aaa9f0c13902c54f7e9ef846508be294a9efcbe708c6292a2eac5d50c511ee60b787b8a7bb04dc16993db8a2618148bd53d98ce24cea9ebcb4b03822cfa9eac1e7090e3f5a7c4c48b03ce3e229e9c5130bf245ea9e8c5430a8a1ab293cd2cb24f146662609198a79f03cc36d53cd8d4e1a7431553cba6263a6426f8e968b9b17042e684daa7931b149d6522fa45e28b25cbc2d7172d4f1e09e844ca3971b048e550a186ae13fc85053c583624a6a9e1c34f06fa49f426d523ba47627da9e0c4e706ad4efe73c86131cf94ef639e8792a77704e42fc844ca773079c24384ac8f7318ec3dc53b79f161622130c59705060982934c60524d146a68d491cca277192c18650cb862a0954872913b219546be27f91aea2ff05648ce440b809e45fa1a5c05106961e1c364840b22d94ed628b8793042d154e06c843708410286050855304654d969b2878ca767132c2618534a7631c24080471982561c643674f0b8aee3c2c7c641a182de0c6c0d053878d8a4e1a3dcc1e7090e3e1c3dc84749f273e4c2f04ed984aa3b62846c4a321194d6e844827a883b060420e847c837f0be413d40d7807a4d6a068c0d1037e035a330c33902561c722dac5b50aba198285cc0c121723582948c64725214ebe18f901ea01b40347fc41c1862a0702833c6c51a913d960be90671eca0f740dc52c3845e026496153ad8bf618aa82cc1e520b14966294852f09b5) (ReplayFast.packedGroup 6 0x240445347cd890e1f3238ac8d1040e081421d8db9022608944888715022608940128019016e081c102843b1b72234c6e64715840e081421d8db90226089443f81e7111608e411d8715122e1ae441d907912292346468843b022620cc43b88bb117e3e342bb86bb0e923dec3e587f32772163445c85570c821c02468c207040a10ec6dc88d11222081c102843b1b72044c0128019016e20ec98e88dd1229237e2ee82a491a308140898025003202dc98e88d1111a20c444888dd8aee1aec8368f8c91a3081c1018205062e3aec7668deb0156240441c82af1cd90bd647c884f122d089e179822705e923360f7933e913b1acc46e4879890a3d64446484f840e080ca11443b8226081c26384d5040a240444e884f120621e421d88f90ada229c2b08319044a3b5a43cc89d109e240443e84c7004a135410280190ada02dc45383232651213e103887905461c5408f88cd0e522274263802509aa081400c856d016e237c9948323109e234246fc8c310a6118c45d4879913a21e446f88ee90f3136410384c7004a13541028019050e178436293871a920d0c0e683050ada02dc43c93291cda0b5c42948df8226081c102883711be1a6418388e52022228a46fc72911d6352443d91531145227646f84d9040e131c44e88cd0bc20a1c4794901840e080c47fc2cf059a23de34d88e1839e0d0a44ec8df0e5222744af48df840e009c101820500321b149c387151a920d0ca11887311e6225c09181cd120e03f418282d710f2389246ed3b721ed23660f88c0691a721fc055883a844f089c28148d1840e08141918319122210ec44648cf83ea3efa466c20728551c561038714909f213c231889291970f8c976489d90e6118c4b5488b91162274454831d10fd2276188831310ed222e45188e5062e21ea43cc8791146239418c88f290f321e418a831f115121e64648311123121c62e7862890b31aec2ba9005212520d670e82811cd11d7e1b083e48eb71fe479b82030aea208c2c780690eab146c110471784060aa2176c2ed056e0ae441547158bae0a92367c207040a437a154c5330441044e089889c852f1b1c0f941138e2a2334089885909aa20d446f82db11160a5c465833110e22384907940711b90a5e4458715119a044c42c883511be0b6c3af82a90e2e233c12a81c10d9e23843ad83330eaa21e407e829691171c54466811310b220d446f82db0ebe39b241ac715119a1d7c10380250406006436288351116352443c80b7015637846fa82af1bdd222e41a820311ba1c54466811310b2081c263802509aa006444582d711960cc49a888e10ada21e405b8561015637941578df091171c544668717119e081c44588d71195222e46e84c709aa0cc4470856d280d21c608988590ebe0cc419788e1111621e238ac11310b2081c101926911a6508c22e88de8227081c10181131b322332089c1f50ebe0aa438b88cf10e223444658fbb0226238443c889d0c6a05bc41a88d90e2a207446e88e98d66158433148d9815644f489f88d891a321c49c38717119e09541548207004a13541028019113a23747358e47241e39a42b0823d11c250346e448718e2e233c10388df10e2236c4654871822621e438b88cf1f76238431a88df11ba1adc3af82a9098e1354101889d0ada158433188130ed6451472182af1cf5044e1038113065e0a8a3afc30f0e2e233c103887111960a9415185dd11c20c6c47442a98ebe0c3c2d98717119e081c46888cb0552227418b88e9823e21e2468c75f10e31c5c467831111391d7e43888cb0ebe23842db88df0e2e233c10384c709aa080ca1188cd04aa227446e856d0ac239a23afc75f280a21e2438c75f10f216cc103832f023e0aa23afc5b3040e1d7c47088d110e2232a468c8e910b2234446f818b004e006413e82dd11db03f40918e1291d3234446f875f11c21c5c467820704063eec4658d99119a236e16c88d784aa3962468c75f11c2355c46c85b3229618a42fc88d30a66114c468475f8e2e233c46d88d710b2078c47480f7113a1d7c0d18715103a239c46e48e98b661c5c46782070406508c15388cd11960b5c12a80fd1c45235e46d86510b66235a473c6b322a9235e9c3871703160cd410388d691b716cc10388df0b6e232c445885911af0464153488b91161d7e245875e9117078c46f86b10e2e233c31a816f040e0a9c07b889d24e6158446e4717840e081438b832500511c5e10382050052232c38b875f9aae236238bc32911c2081c102843b10f219ac46b875f0b6616dc46f871711151d7e19488e1040e081421d88790cd641dc46b47178ebe1c5c1038203040a1b14a0c94230c4e0c1c46685e30bf21dc418788d311964c0409890f4911719ac46b86b5090e079c3e784ac8cd7061c44546698cd61a1c33447718d421a6c192940f06111cfe193912c848b05d431d82f5048a1cfc3b848d586120c1445bc551038d22566388aed09123192447c03923de0d723f4c0330fd1222e10382050c9a0c32443c01b03b60314063816701ae058a441c4e906b921d60f6907890e30cc4152486987fa1012433d31b1b6121863628343039e212c42bc21b2759212e2fd82d28f5b02fc82293548eef0c9c6a4476d80664812366c6a10cfd135e366807289a71eb48e444cd83ea13161948fbe88770c9ca0e43538b6e39f21a8d1230d32)))) (q (q (q (ReplayFast.packedGroup 6 0x359469787c5005e014426f84fd0f6e159c7a787e50c6e02341a58474857b044c2cd848708e211cc21f81ed022602fc1b586bb092e044c2bb833b040e080c175858f1e861ff43f985e3087a45c47bd8125057a0942175c4df09fa0e5c17587e50fda1f9c3c386f70dc645cc292800108aa0dda2cdc3bd03da02fc35d85771f1a4f943a48f7b0f961c0c3f993b901aa456c2c7802f09be46aa281c3b903e617b40f6857b0d76129c24b8113212212b42388473087e029416a855709231d7c20242d586d6044c2bb833b040e080c8c5858d171a1ff42f1843d22e2049415ec2bd05aa113c47e443f83da044c05f86bb092e15dc19d90930e3e1bec605843f1ef61f5c12882bd0f1d014e2f6857b0bca1a1480a81f303da044c35d85770caa1d243fe8f8d22b6163c26f805322f207243cc90910f8212442564053822602fc2bb874904a235840298f8d202a023c35d87fd22b6163c26f83490a0607263a681c922f1140e0c581130aee1aec3fe858f09be14ec3a48251092e0cec103802503f6006411e80b71eaa37242cd85030fb11a16125811312720ccc19488b3110a4164486465583da044c05f824b0e06034c32a8939066622cc05588848cab07b405f870301a6035435d87cb095a125c19d90151ac2022c1cc8655087e072c0c784910f7a3a441e2917911b9195605f85770caa1fcc7bd8f8d04a245e436986ea8cab15dc8ad858f078a1b4c8b645ed8bca15ec0f986bb0496044c41f884d06660ca441888331076079c0b78225210e1d243e587a322e24ee48278125087e210c1b58841082a112a2f2c57b03e617942f5c11319de20c487c87c90ff2203c41945e583e607b42bd86bb0226179483c80bf0aee16343fe870301aa00bc03487f31ef61e8c052824b061e44ac8c58651094e131c26a8203040a15b42f58405044239ec1c783b102b2454499345eb82261d1c45945e58ac222cc2f281ed0d7643e43ad87c88bcb15840898577017e1aec45986852046044c05f857703da1a143a482511f1a15642ae85610d76125c2f287a50e0a0354069804f105a1b1a2f2c113017e15dc342874904a23e342ac855d0ac21aec24b833b03f640546b08349011e014c2f2839b0d8e424c6b286fb090a19543eb8f550bda17ac3c745e582261d247c69015011e0d246b080bf0aee094427f85590aba1aec24b833b03f63d741cb84850caa45e47aa87d90f2a179437246c78ee6092c1878113067607ec01791a922e618d437987d9011a089a342c5590ac207b43e587030f46450406a80d3005e4054045868483e73ef44a7857b03e607e6125811312be22341939005117507ce7de857b129e1b1c0f988970d661b1c0fc824b061e044c43b90110ac2203c43f87f50cd61fc4444887921ed3ef64a7824b0666355c4464cef8496044c193900b1065253e4a78d571089253e2bd894f1fb2044c82c8d571221253e4a78cef1aae257a677c3290495253e2bd866b022615dc4a780bf21823f624a7c6b304960c3c0898843106618cc24485611f7925067ba9354917322a433588b8926f0894984906e8e8f422c8279087200e0e648bc879d0f2a1bc429f919d08ae1baa2bdcd57108e41344488113126e15ec24e895704960cec82889670d6a0c9c45f89150c6a089484387490e8e1f2c3d1869719de413c2f1843d129e0dac8928940a0a30ccc125504d908e355c4ab8937209a259c1258113065222fc48a80ab27d5413688380ab117d3ffe0f281130cd6253c45f8171091202ac9aa8fff17bd41161258113064e0ccc7ee884d2017404441d4fdd84960ccc19381131fba07b46ab895f200b40444884fdd82262f7c82a870312321ff44074fd99aae22ea02fc06300bd3f5e24492509f731b048fb4f8592a606d27becdc503693d960f886c106663d927bcc0c7005523360be88cc9ed7105495290fe9ebb07b47bc45fd88923fc42fe82769eaf000400681029e6b3d640e790fe9e6707a40378f31a0164c0a3c7c78f25dd173601891c08a1f143c9a5441f9e8a083a07ac41f0b4a03d200dc01b0b99035e00d80d69daf006c92c4ecd80364e3a75dc01b26ed388e00d936c87a7006c1e94df180364df26f7c01b26f137ae00d93829bc3006c9d04dc5803641326dcc01b269935fe00d93529ad7006c8284d0b80364d62603c01b26190b0600d82c092d7006c8fa4969803649fa4b2c01b1ad5258600d8d7e92bb006c832495b8036440a4acc01b223d255600d8f5c904b006c41249538036427a4a6c01b1ead252600d8f84928b006c7be494380363daa49fc01b1e6524f600d8f309277006c79a402b803600aa26dc01b09b524ce18a90e4925733cc4e2492180361a0c2a8938e923b24cc495892108aa2472499c93308be114c4a1493392b6116449e491b891647a247cc24b11f2240c194891a923f3714721823d1c61246e2b089069227081498f490f8c124872473c31911cd242601b8358920301949da48eb8c8219ea0dfc0ef037d237e3628fb8827704ec9d248d183ce3f5a2b1c2010ac51aae28886aa9117044c4728225114510ee0ba910a8497092ca02843a90eb1aec43a471781061c5a38ac02700321afc091424b8e52092c1038205087636e4445843b040e237a125c7151176125c43b81e7040e081421d8db9115205bc46881130676080c71b8e5b0496092445f86bb05da) (ReplayFast.packedGroup 6 0x44c10390110ac2203c83c918b0ffa1c0c79780691cf6446473482af0c12213c12482f4804305540f9824b067e07e43bb83331cfa0554103802105aa0a2670982891cb1008626384d50ada055401082071226229c46b88a883f3092c0108155004a006405b82b5065207e445488d31b950ad613e824b066a0ba426384d50ada009400c80b70042055448985e5114d07e60fc8113040e089446b88a684871bcc8b94021855a0554010811309b2081c26384d50406133c102884f118e07e416782cd044a1a840ea830d05e90556010815500a6092c187811309b2081c263802509aa080c267820500320ad41569423059e0b344b186a103aa0c3417a88c70876090c4a8905f016d0ad6010824b098e009426a8019056a0b5c45382bf05ea0c9c19480b70ada0baa15fc2b505ae229c481814703e609f41258113040e08141128243077a038c141828f1c410ad60108113040e081415f857b0c6e0ad445f8567120518de0898207040a214c2b3885c8af7044c26c8207098e13542678205120a231c2b3c255044a391a15ac1f3056a146c31442b58e2e0afc174815503e609f4125802500320ad42b38333016e090c456857b0bdb087c314457b84960ccc2bd871502c915ee26c84c709aa133c45e84531ee622d2121c15504960c3c089822505d63e342ab82430e85159e13e824b098e135419a856d0af6232215ac1130aee1acc2b387f31ef63e3411288a704aa0ad22b3c6b31ec2044a15ac63504960c3c0898f7b0ed6201c17982b5038a456215fc2bf0ace1796010811302aa02fc0f9824b0676230c45f88a911720cfc2bb83270652126443b88c903ca05c43598633217622d42cdc5f90c4d159e12584c709aa0cfc2b38777066624542b6857b85d602948224567822600840aa824b098e009426a8019016e0bac2ab856d0652245c48a885f11a621fc9fc81e512221aec83c42eb840e081417582831b92140e723823d1cd10bae0f983bd05d611ce11e8eb485d707cc10384731be50afe010815503e6092c263802509aa006417a82eb057e23e41938329049202dc2b68e0c85d705541038283051e384416a8dc9114e092612580ab064e21f2010c1550496044c103820500420b6416e833f057e0bac2db8283051e391c708822505aa140c1248dc9015621f2175c02105b20b7415f81f302260ef4112850312060bac16c82dd10ba080c1108eb30106148447d4503840e080c10282cf1b320b34350929f10bd0bae30484cf098e0bac29a447383e60a0470f82d51bb90ef61028e56857f081c10188a71b32214a010c2bf00a613640138021098e009426a84cf0032100445e845f07fe22c216ac24b004a00647a342bf83e639f4089824b03f2089419f84c7004a135400c85b7049202dc6e5891311a60ca42b6424984961ddc199891883f30814724415584960c3c089833b040e080c10288470aee055442486b703f2210c24c824910720b3c16685e30d420754186883b0c7605d4419913920b909260fc8843108e055442486b7022615dc0f9824b061e0b642f4926f10760ca41a9884c83f30554424866b1076081c1018249105e07e441c926908ba2102124c2070406366446d883882ab07cc427883902aa19ac41d81f9283218a410f8f912056014a0fcc2550226081c102882f05ae3b2c112883282ab210c0fc8499109e20e40f9824b061e044c19d8207040a506431486cf043e20ec12a90e502ea1dbc3b9875d20c620bc16b812b057e36d4765824902aa072a0fcc84f1072211c0f981f9043e0b542399419077911ce418827d004e0064476882e877b081c1028f91061a235c41d42d59086213c41c81130aee07cc13e824b061e081c10282d7105e0cfca0c8f910c4e0c342f1833510761afc93786bb108907e631481f384fa092c26c84c703e6178419982eb04fa131c26c81f30bc2092c01080190652446403480850d7e07e44b1892708be255a0fcc11303f220f4456890b20b222020fcc1f91092117c42241f9822615dc26c84c709aa133c05f81f91e62245c4639059112507e60f681e5111907ce2e782eb1aae09f4029824b004e07e416a884712ce249c230886d03e60cd47ff889083e704541dd8f4b02ca0f8409c821f1f3a07ca16acd5705d607e426a824b241e16cc16a43bb83de40a408a943885ab044c36282d5077624c445683bd202222043bb890a87771b141dd846110e6114c4a3843f9ee617e48b143bb83da1aec4278113040e0ef41dd8561101e114c230918b0ffa1c0c73d8e691e5e0abc034885d1ee623f21ddc6c50d76044c2bb884f114e21dc230877710a622a408a86351e9604e46c188b5014a0eec86c43bd822602fc2bb90c120ee1c3c45c41f98226136426384d5099e21144ab895f017e15dca1881f88777044c05f8f390df63dec24b85770d763f7440388a7119222a415a915886ef07e44ab434b8d76163a175c3ff00a50b5642385eb10990af605f8f5c83e7417ca044053822615ec0f985e50bda014c0fdc1ed017e1aec24b85770f4a1e7c841874b0e0a1fcc7c6825101aa034c8ad858f009e00bc29d84df0746159c3f287ed0cae3d0437786f7239a43ec039917302de1982029c57b0bca17b434281f303da044c35d84970aee40546b080530a0607ec807847108e60b520fdc1130b360eec1de8349017e07ec15e8ff91eba)) (q (ReplayFast.packedGroup 6 0x17ec31241b383e205ec19381b28fcb077c6e287e4902f17e43154805875a113a3f6c32917b5036606c815902a2384a06ccda302a6365a02fc0d900bd143e06c850e8fcf03647c247e581b248623f1c0d924f11e9606c93d08f230364854478d81b24b0a3b7c0d926b5114606c84508ebb0364432475b81b24d223a9c0d9259516ae06c85aa8b3f03642cf474781b23c6a3a1c0d925011c9e06c87268e5b03647f7472581b24222106c0d904191c5e06c91168e2b03644aa40ed81b203b2388c0d912a51bfe06c8f3a8def036440b46f381b23f12372c0d912911a0e06c86828dc30364396406d81b201b2356c0d90d59077e06c81de8dbf07bc6c181628d5303642d592168d3f35fc31345fd81b2069490c45e581b2017c1c445bf81b21534490450581b2080c33686730ad23f1426d44a389c60d72250cbe708aa2f8a24fc5050fa10dde0b893d486bf11544e242ef804608da175c3990949095e1cb84a483a725f44bc84551301041e00990c281b3344c06c835f085203dc2508d0281b30ddc0838147093e128c06c857b0855036606c835f03a633f42fe827d01ee095c083814723f203a414393c519a1074e67e837701b2345c62c82eb020e051c699849f0946074c1778593151e0e3c29280d91a2e0bac3f187e10f06200c1ab918f1ab915ee1b08a8e86bf33f46718153020d074e1b08107028e074a0eed1dd0859074e06c869f093e128c354835e820f041c06c8d1719fa340c0e98d1f07c215ec6668257032a4dcc14793b11009074e1b080d903ba1a7c24f84a303a61aa4214862b02c62a3a083c1070072128606c8d1709c60e742f28356820f036468b84e31e9a0d5436f8107094216fa36fccfd01b2345c352c4e31e9a1df437191888bcb33f43be86e301b2345c12b8ccd2312128667e87811006036468b81071a3e18542bd8cc107c6346a1bbc0d90d3e1aa4315435f8c562a3a0ecce910f4e34d2010c0210916121456840d98bca341c0ec83611a060ddc8fc8cf706be33f406c828119c5036625181d906c212841af8a7d01b233f41c78ce302a600e48e3877886bf07641da86df0d4a0ddc6988593084e47e467e81d9071e0f8c3708cc71b0e0564019835f1efe4672370c61709d20d5c3c08803198216f41418d3e8dbf1a941bb8d310b26109c8fc8cfd03b20e3c37083b5121200dc3c286f10dbd1a961bb86a90d3e109c31391f919fa07641b08d391aba0a0c30b89c50232047c3728cb90d4a05647d08cd48dcb0ed40ec46a586c21a9434f849f094232e41f181590cf62842370ccdf19a20a0c30b84e91fce16f236fd17f19651b3e0ac8a108bfb0a0c68f437783b233f41bb821b19e10dde1b0838f06ee18dc6874377885610b43c3877b0f1a1d3c35481dd04120b4c792836b0bfa0ddc69c8d3d06ae0d6425a87108bfb1e4436f82af25dd07660ec8cfc894b10e431b918d22c90766354869f03b21bcc25286e50dc2189a252c4a50436076436786a90bfa452c37245fd893e12842fe811514ee29e42428a7e8de7129468346e583ba127c25181d3151e087c0b346cf8d520774169869f093e128c0a38a8f0c4e452c2eb84290d9e127c25184a125b20b5c60c8457182d07660ec815302b2087c65741d98d521a7c251849f03a607740b18a8f0c4e175c8a581d9094228448fd81b519c60a0467b91dd206d1b861c884291a051b4e2eb86268d9f341c1c88d028d8f00f409146bf98e2134c53f44a5894612949c4468589c6478a335c039020a3e3c1ac46558a56136a31bc4390dd517f624f84a1112a32d4243848515e50a565998b35090a2cea007c3c5001e0a522f5c45f08aa318a2f2c4a3094a142c2f2457b8b2a165c2bd8d0e8bcb0eac1c245bf9a3e340c666825701ee1c94219857ba3f233da2b3c993131a12144c744d388ae118463144cf8aea1aec80a8f6d0b19120e02684d6877b03042ba901686ef34f421c8d3a85eb047c8f942ef8ea610d2176c02118110bae2708d1e85ab173c7ea42c3a64238da15fc77125760b4434c88e0856f15a42b58d7e856b0ad4543845515010ad622b920a856707a416186ff01a5092606280c712b5061e269916c82ab13a432c85bf06bd044e2fe813d0895014e309839d06ae1e043be88030dc61b82012c1870c9a44b418480a1037a120a010cad309122ff200cc0210496014c00c884d066220da00cc0530042044c19d824b040e00941018205003202fc0aa88a311e60ca4199888b11ca21ec05b816f03ca02ac1248de7199e072c6f4812505620b34471415584960cc4029824b02aa0794159415580a6092c0aa83251231055602988c9049605540b782b3865e225a0aac113044a02fc125830f0492055434890d112cd0556089833b040e080c0e5812502aa0b344834155840608140aa82b1056e3ae2124c113044a092c18787490ee607e6127868f20b90556125830f02260cec1038203040a0bbc75b877303960acc765405380a60ffc029840102aa211c2f5884482ab19440aa81ed03ca0dda0aac113017e0084125815511de255c45f81f3065e22420f9c0ab2209055635981130aee02fc010824b0676136426384d5099e055445188ad117a117c24b88c7109e229c0f987490ee63e34128832f064a21dc454816f05da45120f9c113017e1c0c23080d510a601a49564155898e1354328856d0d66) (ReplayFast.packedGroup 6 0x2ac40b78b4a9a6b4c7469a4dc19c5638140cb8dc09c5706640c98e2a84e31ccc287417f82fe09c2802cdf108fd06be0d781a903bd2e063538b809fdb12fc7f64fff84f2207c3ae4fa78d423e9a361c6c327593fbe59a926d14393f9e27887a50cda15b27f1c9c112e6115c4de4bf7980a295422b8bf6961f165c5874fdd8d121cf27edd2dd1fb303bc07581de9bdf1b046f74fc5903e167a2a7c54b0a9d1646362859a88a316442284fbd8d3a0ff27cfc6bd11f93e1603b8b5286031af433f4237860208da69fc0371a7d3dfe2e885009ec31a9c35185b112c9106e20d88969bd31af46f44f4f898615b23fdd22f16f509663fd825922f13d265548b3b06362caa3f5c4a70fd514162b585049e8f0e648bf488783a2221a6f0c24b1bc109b6323826c9bcf16b46f34ccf8d6e333a420c649108121b60c2886c90631b0441843af875e4e127a1c08100fa3cf600c802a8f5b07943d6471986721c62046c1ff01193cee353937e86a30c9c1a84f1b847a46a22dac6b70b693c1e0f793469dcb49ec91447398b2e1ce276cc099013a1c9a4bcc1e312f12f465e8820305993b2e16682d3040e180a6b5d2971ad53ae65298cfd953a29b467e8a9e9d6f006c313426d84da0c1a406c02303062032710cacb1c422bc272acbc917262f1c5c481c11735249e4938c7095f3284c22d8af895ef2b1c8278af681eb03d487e4e4f89a2154468786ac9c6324ec2264e2195c22bcc0e08ada81db10b40768a7c9c1b1ad486b4947928e1ab2196c2a7065a09ea6f4cd7f11fa19b43564de785f609d25a9cb531bce37a45154df383061da26f7c6410d5937a66f3845b16c9379e5a9845308c2289a60cc6a118312d4e5118b5508ae2d4a6f1cf7110b9367e42492371b31365e14d82cc912b243c97c912886bf2cd41af8b3090a722544298af3090e31aa6c4c24b037206ec01e8dc49b0f375c11c8e509af70754051893e815b00dc05689089abb0c2c0bf8885060d238637f88e088a311449ab84da9a7f00e46de4ce38c02146209ec13d19c50e360318139071934f66cf823b1b4934ee99c8e529a730a746a14d35a652376c11c8e5499a333446034d3382a228421e2c37f0055023e04783c49a6338c411d8e369a3f24f4015806d02c5346e2a88ff69a2f376411e8e52920f08bc483878c9a2704e43034d0f8a12181a683c5ad0549340e2fc814499fb070452f4cf783d2263a5e8c60305a124663018fda922f246448b4b9785ae30b2453c8a717a20b745cb4bd197a2290a678c023045d33be1e4855499c710642254cdf86c210c266aca3f25ce2f1a668c04102c9333e35c86b1194d33365308aa3154207045374cc789d24c2c75a4cb989da19bc3ad4921861a191c4904a07940e0b645024cb589d646e499d86770ce21d6a43ec87d0d5920fe2b0883e9607158489547eb8fd6122c2428b0299671a9c34e8626995f191c3258ed698c74f3c3c94c598a164d5a60cc5551bdd305e087802a97fb191c1864b818d422e0217ec2fd0f192fd633c84f117cf1e942b64be39fc618942fd821697a30b6451a42ff8aa20bfa5c0c5550c052da68bb84329503193491f4a778c2a395a4c9c4f1233215b24c6c56b0ad2180a4c5c59f21f9241e00e890692f303f40cf42ff85fe3fda493cc371832249c5f349679fbe258e9de86da92bf02ac56a482d8d8a20b24abc05f07152556379874692a7465413b495183a23f942648746929f1a8417d82d085130a2473e4113837a044a4a4c5450c8e136a4a3d08d0c02136a49cca5305b62f42498c9311d1e0e5c74b4931873a0e4474f4927838231ba138c271061a248632584da92333e7c0a98d88922f3e7c6c649158c2637f2301c6030bfe136a0e9c9ed03a5244e27f8de2922337c4486cdeb090108de11b890b89a209ea2a7c54f0d59241e01181448e2f1c5c0d681a711c10bf617e81de920b19c433b86ac888f018c22348fb91f6240e30d86171e0d23f66bf862491f73ba43098ee484c31854270826091f3025446a822e91e7024c05b48ef8e4a0b1c3d284da91db053c50848e583ae07440db48e38d421a6431248e1828a077a46dc5cb0555235e6bf86e491a7262c19189e291933a241d08da4918f207c4b048c3851e3a3245fc6f3042d22f66ec86151bb922ee6e281de9173039c01548b582e218cc85a48b39bb6137c6ec48b18d7a22b64a1867a8b7f16fc76648a9927a3d22453c9c5170228ca451d3df1389225e6f8847a8fab1f548bb489390960b4c284853491234da4233488d8f6a119a445c5f92515222625089c4813f3b3434f409b813e026c39348858e4a09da440c45b192121fe6f8848090fb37c4354487b8e7a1f5634491dc801f139429c834908de16543ea84bd0f2e1d3c00744a18942117c22c8bf490f337ac1e780a290e7372c73b81951c2521b61e7847c90cb3744750823d1c9d217e7288dd7047a3ab242ecb6916b22d4c22a8b5490a7122c2428aea909f060c0bf802a909b189c2fa8276888f111c84e4849826e077a126c5770499211e0628404908b175c155484385ae3b6215fcdef124509961328325057d210620a9380907f05c43598323091243dc8168fe8907b0bdc39e483b8d5a017c6bd483987e23f7a419c06100ba077a1cdc051073620ca41bc4e11e7920ce0a7803100e520c632183290cfd20be04e81de905b))) (q (q (ReplayFast.packedGroup 6 0x39dc74381570ff60c8c5e78ca913fe237465547fb960a2c2458889911fd22c3232ec7fb1bde4efc3b7865d242628426f7cb7716fe26945b881ed1fd1240e00c893b120637bc104822124a63d0c402827b0d423f22481cd8712062bda6f7c7fb2316333c9df865d202d2cbe21582a50b5e4a8409091a523ba1a246f7906921ea4cec6bd8b2f1bff41941104b2f84323d0c16986a1218d2bde7718b0916221214582487ba59e3b4a029c3e307be006495091a508563c7465e911307be10ac8d283e308060f641ff85570032014c8d5892b2462105c43d85690ad63efc7e884da90f7271443d8d871422118c176487b8ff62aa459794131669014e143873d10f649bc0de912d1fe2494c1b583ab041247047a28d8714222bdc7368dff1cde0c7c0298e7895ef48140ab8ee316122bdc4c88b0d158e448c8414f458ff6462c6678f45202d462e5bb8b25134a448c8c54f1d9a9207c478e8f2311b2501408e869b03724cec715807d1aee47ec8668420a0a348bc1484ee996162c1c561896ba0222b923b7cee91ced1b362b4856b10621b047df92950d9a073c4b5876e9b0f361c7434b638a92444c118801d20a1197647d8ee90cba06645bc89a716fa41fc5b14ee99d561854757493b83aa076c49d4ed3a52a4a626dfcdf50332065c6df4dff9bfe3ba411c8ed2a4e74c5c6d2526fa52a20c4360875c837337140dc526d81562b4a554cb3b1552122c59a526996fe118c5bc4cbd802a32f292fc11d021a00aa88ccd2b25353d167a28b27134e462c5be4f458b6e3d1280bcaa71566462c4c24ee3a232122c2438ca29c4b151c2094b5184ee405c13a431386260c845a84df59c4a3b8c0ca8df48b5b039c90d85ad04e525a60eb8968a0df35ec16849039206372c53bd06f1cd9240e45e8a770472240a53bca771ca549662708052a4a315249559068a47f0bbc356522fa4360a1a89bc1eb226d487613b827501de3ed241bc615106d0a4614888c3a43a230c70a521d851a0a2c70f42919cda39f41488e12a43301ec01552178106418a905c3ab07f9481630b861b1d6525264a4830a8e3302fc38c51fb843647e67f08216a3ef35ec16651f58436494a8f9c8fb13890e361c68166a3df0b040b351e59fb209ca8f1c37d0891438e2ba8577147105e60bc80a294172be48718ae908ae282a6f3cde7258e25528edd2370369471e0d681a70dfd470698a8e9b09c23a5a89ec1d5089d335621591a508411c2e3858100835706ac89e47898f12242251dccd5238228ec52151c199aa4b9c97451ab938a27042318972a35319b4339875aa34b4b9421a516da2da00aa8d0c68f201d3fae4fc91a113810c5618a83131fd5446688c8ca8a34327ec4e681c113a5467635b858c947711542318a3a9bdf1b346f75195818e085a8abd02f0db6461232ec1990cba377261ed157187a4b845794c3d86420c4c61e4af995f211842298a0ea31f3c940de842ca2ff2a942458a16a247333c35a86bb19553de60628f788b031e942c086ac9f2f3f643b746cd8d361b32671c38119c53d161908e8c9277028c49d4ef7928619fa2d6c5ad22451b9e3738f969de71a6c8bf4ef182fa11f223cc3d910d103c607884789d4b0cec9ca4e9d9c7a39847538e9d04ae3a92770cf4525dd374e6e991791b8d3b0e7618ef11dee3b8412b8ef2862b2c2c18a8ae49e9f0c841898f4ea31b3024569831b17b545fe35086a7128d45c628784daa2ab3a1c70a81951b992d0e8aa82d705ba2d0a181c317064630f2177c55106060bbc3b745e5817e07ce0f681f280bf017c0ef85e5018a00aa8b6c93d00cd180e301903a905f02644174e07816a02cc49e4d958ea642ba122c225048936467038d95073a3642703c39f0746381a8b2c01f01923f62854c5f72151458e16a86248c9f0c0c3274b4595560c6c5a24d3d9a7a36c2683cd0721e9455650f8a2f05b228728a7cfa10156281a20fc41f06e9451e05083e49af7076c6bd513d821a069402f802aa27307944be513783da079c4b651119f42285c552898122222a72894c31718a9447e191831915cd44662448c9aa11b39ec8468e6ca22f2a7c22f8aa4a223441c543510b95222a7c22a8aa4865b0cb415551058b8e176426d510384f645dc9e350f79cba0a0c74d4db39b660a0c6d050f5854a468415550e395f22bb286fc1d510fd193e2a8864e9bab496c6ea50d99fb209da1c6c38d076d111e22383fc9e8f453c7a350d78a160ff286ac33f05fe1ab27dbc1d11f6d43361bf8066a197142c4ab47898f124642861c3ab00cd42ee406833490771b1419e883b0bf2255a85ac60305a5375692983851baa144c16950a98bf20e2a47bc44911ee112a84fca092022280a84ec603059d395ea1b846a88e737742398e56a11b08ec72450898ac22a9283bc54d0aa21a0a828c265042d3ca68288e7a85970cfc19e82ff23064ac479486ad05960bf2837c2391c9141b67ec827aa0cb3f847d5488d8f02184c4465051a75639b2827cca908ba32427b6d0b31eda35827ebc5610d663f5a826c0512349305e0908c16922b24546ff4fe9890a45047ae87c503861edc7f44fd1839e3f42822c87b085540b624489f0949f114c2308a4ea05715842c55023815633622c8c59116a5405e077830aa01722140de80e7085d3d3e5398c5108ae310a715c4d11e9d09c6138838a9c0b) (ReplayFast.packedGroup 6 0x13cc25f8629086a047c44a811b876e47e41ff8966819302b427884eb0c5213cc26384c11aae50141f183d919c63fdc0648157075a014c197811b246248a208dc4c31f66046a0abc1f1080a46d48ef82308193020c064884702f1046e92e8fef02ae39dc73e85b725522dda056c4f109d613cc2ab8d5707c60f6408d8ce309823fdc0f884c7015a0ffc72780c9236a08c63f3843503ae00f40d380851a92016c7de40c995561b7a056c21900d2338c0f894050c52062c26384c3097e4b3c7a88405071e01f404080831b1237147be832f067e349c8fb823118f61c5c30380b901921ab4043862f015a2a3419d8577128a378c2c68b8d0ffa1fcc3818f7b155a093c89c822513a908c60348629098e3b8c49d80d70fca021c86480b9015a08c42bb89451bc616343fe87f30e063dec1278225155a26d44eb89b706a62752556c1ed1e5d25162bb8eb9128a1ff43f987031ef6093c11289d303d23cba4a2c577101e467465442318c522f4c73e838d046230146dd8ca4871b48ec4fe42318c52378c0f68f2f1e6e1f2425693bf20c902b631488a71caa39f47378de3015a08c45c58b9d179a2f2c0e08b94815b18a40568915136508c60f680d50e061ff4859858b0c262eca08dc3e319c60f640f88d5709e213ac31484f3098212fc1108231023610141db838d23f2014c19789668237131c26183ff1c9e046c1a78cd502fa20cc4ac434f898e12fc7f882170026031c1a78922823740bc1fc838322ae24044a2873d0236011a555c07912b92a9e547895b207928063a18d02930b087c0b248779b22475c500898503da2aac55a938703ea2abc43b894d15662a9c7c186bb0aee1bec3818f7b0ffa201c7c6858f0412088c28d93a30c523e746a285cf0b8642ea555d1d71402355c558845f08aa2aac8568aac955f475c500806902ca36448eb8a0100d23e449098aad24e6115455a8533286a3e742d985cf084e11fc55b8aaf16e63002939c4531555484e8eb8a0100d23dc48eb81f51401475e8eb8aab24262ad42998d5715621b1440b84571559484e6ab9212a3af355c2308ab09e6702fc2bb8f329f073cbc5534d919aae2ac2600c6330d6a4e1c4c2830f03da19947c191408f2336446db823924e60e8c729436d8756475a036c06d204a1e42115c53b04550806100836c881300dc2048c009d6f1af415b85691d6d2d0e13e8b42a4cb499451552a590f21074015525d96863fba7acd1671849235e27588d723713cd620a8f351eb21a8492e529f80f23e42947c05501914a2e1c0844e9d770e0475d5289a4e6362a940d2f715e149fe11a83e486cb0d940235279890a28a27d9cff119a9154635c9278846715441194f239e463ecc3c652798d762dea93ad33b23fa252253acd170746219a52eca1115ee11944294725a0264cec43f464f8e4a193c356492d925a29d40988a5c8b4f110c28985a70c0d49c64ae81628d1b1a3430e526b8a1e0e2a663c0a107f905a66638168a4d317442b58d9e9293092c4a45251847e369291fc867264e0e8468b4d9f8496250c18045a990a6361a136cd9920761a6c2d48d9f068508b6116826ca45f190c3e14b45a4a247f2181cb4506062bcc18c8ae0968b2d145ad5205879e0f928f1c86507224c9a8eec867264e0e5443251cb851e466a16ac2d5229546ae22185809fcf1a8434c8fe6a31724f44ad8162869b132c261853506993096817822095bb30bc56e84891849242e17b890b24e137ce2708df2a2bb138426f8eb484db09b426d5131847e376268bcd171d6137ce30985b882ff3f640bf4d299be645da176c85308be0bb248ec139123a3224436893c8d9b2dcc3664c8990a62bdc898845918b732446948c8695d331b4646845919492a5e54b845f08aa2ba254bcc5b152e121c9694c5b98d2114c6444ae995d2121c62d51398bd24baa894c1e322711aa6354926b0841447e88f91291621449e0f48ea4a2472ac45bc831b1695445601184191c61044e7f88112a223138c1ab4eb3a2a2391225cc3570f021df440186e309723acc8ae8e668973149425c84ff0b7a391257ec45715f941966558485193d41069eb8b76a04b069c0915017812203220cfc19f16d92fee5fd845718113c261a283471e113fa67c88fb701453d167a289c498f7125c24d849d18f53f460ac8db2856703041594fc99426449c50b4f45938211544de4ed99db2256a78ecd7f0c56149c04f428d9cee3a1c1468eae9dc724ec2254ed38a5644126bdcd7b10950ef635983bc9d773bcc9474237a22a0a420bfc09d046d009e013817e9c9f02cc8124def8c02478a671c327210915fe2bf8ce29bc7129c8914cb98652472a4a8c1d712a122e610388b886db0d1c1b642278d1a089a60ccde311292d8e0f290408f5b0cec3d64b2f8d4e30622a6c54d1c9d25a633a8cb8916b122445a48ef840e23ba2fec1cd0bf9240e2788eba90f7118c2438a6a8d9b2de45b6848915611976962923e8827185c57b4157a4d228c2029c05307c60f7c1ec8019254246942158121054a16bc366933b02ae104c27583b5075615142a4865d23ba3fc449d827b089e0c2c34d940e8cbb1a24488887f12d243d20abc05307be469415286cd267610ac2d783ff10f6101c950812107c64bb420183d90aae006459792311206088c5b1822100d219740ab87fba40a4efa0abd11115ee)) (q (ReplayFast.packedGroup 6 0x9fc1458e108d0f1a1c331400989fe0022837c07900fe213a832c3b5218541369409133238a284a327c14f0c9d411e03c807f005540f627190a29e071cb43154e4d89c639e2714c6152391382e70e823b1c1d370e7268e988fdf0d8420247199de638c20c9c1931c52370c0cc8e2e832f08fc29c808b0cb61fbc9cd4071984e1e14378877b1e820e8427f804f23a643ec34291510e3201c20c9cf03032e064c7054f039c06065478143d587ca0ffc1ea502d89c6428224fc347093d3936726823b1cfd40961be83b6a0034ac486a4fc39b1649446d84fbd81421e3468d92b102361ab27dac8950bf22d4a7d9ca491466089450e4fa58aee09427bfd2691efd1a362b08c508d0f1a1c3464d4d9faa35327c7c4fd072e1492340c4db12861e943404aaf84962aba56ec1d715b9102e019840a84db07d4136441b8996106a177c69905dd17f60eb85fc846708cc8234d03875a340a1d4c03f0751046e353811a9f070ca48384f7d8c024a2a784c1e722513b861a48f0889874a5c83741ab808206aa20dc4c308350bbe35182ee98bf3b841ba462382fa006482f83c708021a8434c86a31de2107463684151ea2317c1fe862303de115c53d462398be006482d90cb041a02cc0da8455084e188c6394f5183a2416c7bc4dd59baa3fc2358c11527c11a5e19c86b10bd21a5a0dcc24b03de06e2078c0f107c9195629886549e7f1adc3598c769c4f15ac3ad872d1d6d37d681088529b7f36fc6fa8dfb0326389a795c225062e3e92556c6b315593c7e6ec8e5304723a2275cc56b1286251a3ffc0d50ffe0d2a296c5d30a5a18a26f4c02d016e3c626ddcf4b24193646278856c9b133e749e685549a830a9c92691769a070fc48ec48158c36056440a425b84b6004236fcaf70dbe2842651c1d703a206d2477c79311de494a614c7eb26592d260b88b4886230c4421d4c25891640b260acf6107f9300694990d70a6904fe09f82cc979b1a644864bb398aa0b6c60a463999460b6c6144009801243ea12fc63904be42aa082c039020a3e3c7a64b9589e246a20bbc1ef003206dc0dd8f95012605dc01d92188b7f16fc49045ad80321c44603430582f616b41824b739e4a213256ec1d505f92ade6d18e71209a39f2072c0e520492ad69e68de8956709f46a082909563480c1484aaf909e3ed2556c5770ac22262555c29b059d253e3629426924718d435a84851e56410a43ccef308911f9e0e881db02c51efe08a88251f851e464f089d908aa277221cc901205d061e21c81868753016c1d4808488170e7c2054109821234aa37ac2ad05bd193e0ca81008b53186c34240b181123cfc37a872f239a02c418d874c89e7251c93544c78c6a0c6c7c443c5924644541e244b98b823b5a223c69b28290d3e8ed81ba830719ec8b1863f0c7a3b5a0abc7bf1e99046e0ed8446819344fc20240ad9aae060c19e81d1039a055c08d83d9080a02b427984f1098e130c8d2842b086a0d3c8ef80c90d8e035c88990f500b64f9c185434f89e6130c278811b097e13ac20283d9030610ac25c8cd5044216a41a78ff1230116a6275822109e6130c278811b097e10141ec8183085612e466a833d0682055c2b58629015a0f8c91089010886193c44a87910b5112e60e881cd0902105435183fd22f630920c1c15702360f6420284f109d618a405683e309e6060c0648221042612e43f38879002a253c2158415151d253e88984eb0442084c08d83d90ad6101427880ad07c613cc31484c70986305c66a834f0f26050c1fc81df246e253c42989d79b0e30624a7c62913ad21e62b584f109d618a427984c70986048c0158f7904ca41a443c8cd50f260a6c4a789d78f2230624a7c30310a63a1a3f3c4f309e2469225cc4f109e610d2064c4f109e6131c8ef8219236a1f9c7bc80c91ad5060e0ab811b080a0f640c184f109d613cc25c894580b61f9c04244b9a36a477c20284c709720ff40eb8711086912e68ef84c70d4e12e449187e7807a10d225cc629151d060e27884eb0c5212fc1109185042e00741a78a8e82af13ac25f81f50306088431681568307046c1ec856b09e213ac05683e309e6155c10c807f00f2060c0fa811b07b2101427884f3098e253426384c3108e0ff435386a321ba243466a418383ea101431484c7098612fc8bd83f927ba1da468f8deb0306027425c922d066a23ec8288f4905db0bb46c344b9a45a12e482889c48237355c08d47e5a59a111225cc9c5061e0cd43448af71bae12e443b8991161a2c449d78b08897312e44fc89ff238627ca25cc1e501562dc45bb912b16fd11160f280ab20010d4e2ba8577176505e665490c11611046e27984eb023601f47f08220823713c4279842b254213ac31484bf06a6014c19f84b9010204841db82211f56046c8c28445129e05e225cc56b09e213cc8d292a109d618a425f835300a60f6405683e302460c9414d906909720edc11084dd92023eaa25cd1a5254212fc1a9812304fa0e3c31484c709ba086425c92a5246202e491481d314762a343fd87e51622416462a47e58aee40448608ae6897318a425c471794222bdc23186df85b62b7225cc7fb09722bdc74a4353810608c631691fb044105e67f891ab0db5032635393db07f902b627584bf019208840f880ad1e3e055e7c88746815b032427584f107c6338c6ab8221015a) (ReplayFast.packedGroup 6 0x1dc1ed837d00160e443c3877b043a1e2c3cb849d0932000c25983be843b4f046ba400b80ee0f6c24e849909360e541bc839106e60dc4005800109620d743bd8e91078232ec10e8d24870b258427691b9070a136a1bfc3310e010df61f1807680b301dc1f183db1ab64d9c6a74005800a01dc24d849706fa1ea429f87b306f20fc42078ce51a42209c1bf8cb708d245f401d8059028e35641da8084881f0f8403b43f18f5214fc0028157085205ce1bc8d2106fe45f40b98d5886ff0e641cb8cb7043a35621bec00526c216741be815708521eac69b437d80ee07161f08ce4800b127424c849b07220df4207840d000a07121bec49d09361ea43a7853f0f020dc41b984b11a45071600684b523460dca03bcd570932125c0e280771602332c4f880ab16d90716247835502ae0df41bf9021078e0f9400c84f11fce1c9423d81d70b4625941fe8383082a1a440e2849b092e31049ba89e9191a43445db438389e219cc2b4917086ff0df403b8ccb093a125c57a80ab13c90df6247835502ae126c24b837d080a0f1c1f28b651fce40ca1bec49d092e0ffc5ae407786fa055c03b81bb06fe4484907437f82ae01dc1be81bb0cf20c3c2ab85b30d2a1a4424c868b092e326464e866310361fe46b18b6c80ef0dfc00c83ff06fa123c1aa81570932125c6c183e507ea0fc41e38c7b0792319422780771de6326c27684651b5e3c1c549437f8932125c24e8c7f02fa22341bec37f06fa055c213847b1fce295a1bfcd5706fa055c24e84990936125c4a58427190e31fc1bf8a5709e2112c9dd81191f324ff493e85e10d4e0e0c279444b82ae126424b89f1084e126c6438c65093a31fc549806f08ca326c9c8838321de32c21bfc499092e355c24e83ff18fd0df60ab8499092e109c6418d5706fa0fc49c893fd0892112c35081d508fe326c54983ff08ca31921bec3d902ae109c6418d570db6127424c8497183a31fc49a914d108230fc1bf837d10f10dfe0ab84ed18f10df624b849d02ae109c6418d57093231fc8a68c3f079e210449a86db183a330c1bf837d182e3b348828c5c9987355c20248919e6a1a6c4484c839aae31ee24c849b092e31ec1e38c8698f3055c24e849724aa174c2ec8c5d97de320c0e08c848f57055c6968f25093a126424d8497084e453436d8c87080231e2309c05b21dd123e6658d0102ae10a41eb84230c26126424b8d6f19d2123c6b646138f561e643a78ce10c264d846bc4c578d8a18aa26ad20f09aa006c9d448918d3243fa279c4f10ce615a433684f2911b07c40da417386f205cc690821d196d220e680842902ad16762ce80e12379128e1ce84a28f7b0e4c7a98c5c870b15143414157870a1ef48ce8cdd02ae347466d935d07ae335a413c49b092e05441cc936502e51ef61f0815682e7127424d817282af1ef44138033233a347468881571a31209e68e919d1ab635549ae8d4f070a0f6c66947bd870a467468e87bd19a6356c6aa935d07b6353a3decd11233a346468e84e926d644443de87c11d221e049b38357072234546588d09273a34120abc4e902ae4daa1c2c8831a3a0e1401b84e51e9a209c3c04883910634041eb8d08910734741c2849d23a21e64413c7c126d634421bcc49d09360de2309c08b093a12649af9180870b46741c28d5b07ae35d4045919d070a356c68e849d09320f043cc874f0f824dbc6be842519da46046c043858c26467468e84e9006e22344138d851aea220c6b4939d070a33146be839f1ff9220e8ce8d1d0936125c1c888830f021ed423386171a8d0e1624e8499273a142c1f88cc5070a0e7c20a8c568c2746a41c7919d1a3a22446ad83a5076235a46c2917d09c2184c3c387dd1f1d22468d4838f093a126c4488d4b1a020ec41d98d67198601441b9878b0f2e47441eb8d729a970e941d58d58912322441d29164912334748d48613071e127424d84971122352c23387b11d2247441eb8d5e9123184c1c7849b092e22428d4c35522cb127424c849708060ffc8b28c7e9be719446f94891912245f28ced19d07be0f8c68e8d0109d2209c66551118936125c309839d08ce47ac888519d87b23422446c49b092e22328c0c499092e4d8a413d4210f550a6627488830532209a7a9cf5322f922361ce888d110545969188c7aa2c700dc273835c872b127424d8051072a0dca689cff720021e3426484d1026e344a8abc115287544fe15b92faa273186c98f48bb82f60c9c0db4177822a05da088c0190222056c45d40c583de00640ed8055018a49c2783c01900fe01e445d4e0f822a3c1a6fec5f50c4d22d60f288b499a300ec6684df99dae3e72154c083055137de0b88b629bbf158480742579bda37f46fc8df704ae377a6decdbd047a383a899c0fd1c2943fe87f8415264544a690082169eef122c0f390f91eee06825accb5915e230ec63989e120b22eaa40fc81f0b5544561c98864a1eb45bc8a34fff9ffe008c8b250dd93722fa45658bd520b22e0a86bd0d716ad354e6a9927ea1af02ac57748578d8a215c9d150d5818a497a04fc62b0a5e027a45dc1ef1175430e0b2807f1a3d42ee2fc90fe840713c410185a525e2136c33686730de531863098c609bc307bc6f0465b847e196a00dc4eb0c42187c29487a500362f9a855c6131c3d428e82980d2a143011463e50719bba3a3411f8eb484ff))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7540ed81350272056c70384810e9e1c540998c89219630641318db691af07d444681670dc21b7446b8d2b00551b7602d86dc91af02cc4ae488d802a33423c8d157026519d633a89c48e9f347c2e4c40507960ff2181cf790e9d04ce18181f506861a6c9c381331f3204e47b8844f02c6087c10c93dd01d222ec8bb8427050e0a948f94133860607d41a1869b0e524e1c467879110ba20640998119255a1f9c3ca821f242a50ac46d85df20da49d42e488690c363a22434cc7718de2bc48a98c72826707d41a1869b04961ca49c3894d1032008c467888d117604cc434488d90ba1e447108927257e454c2f58b58860722340fa83430d321ca4467824b060624d4956806920de425446b493583ea1ca49c3888d11cb217408c93e091af235c49a88d311ca2bb41918c70926b31d41918aee91cb07b446348d7957a0c8c5d648c78aee02fc7979053049d22ee0fa83430d32092c0b1816720de1c9c3888099061522360fa83430d32233c1258c3d026621a40b1816700fe01e4837872706120c2c04c88b890d307d41a1869d0d321ca40ea81db061602844344133911a07d41a186990d3640bc81d88bb03aa04cc184920712ad22ee0fa83430d32092c0b1816720de45ec393830b09923f92446c1f506861a6434d824b1f3204e47b8844f043241bc9ee906a911709243f34883883a506a205c7850de2102a415c6150531012e025804d08d119ce2b580190ce619e41ec85c712ca0ff41b8c1d1068501de4158371119e1b0400c85330a56231c029856900ed20ae1b88fbf03a2233c36080190a6614ac029882b0a864412415d20b0a8e01da1b8cfbf03a21ca400c837100362e521b8c019252a0dc423c47bd8cda1ef2413c09b12b5206631682192075202e16388be8b4714a47bf454b8d820ca47de41ad8b46108426d854b10fd069e0d381ad03bd202609c90808bcb2e2c2f28ad48e671ccc39647ff8d7a23aa3f7ca9108a62a7a3edcdbd1c391d7635682fb0eb91f6614d921a8b3f3f9c339859f07051b460e88fbe8a73020c7c84419a5222fe432a441797020b3a1a4c17b05e90cb65528a43202229c20cbc335247219348639048822307b43ff408b82223782024c04907c2372a024c3df1cf60f5c02484231cfa384c73b8e730cb2065c73683d7014a21cc73b821f1cf20ecc0248423043200641ef803f0c521fec04583bb0f2a2bc45889013072e4cc47ea8e71161240ec02d8a97082e10649f0802b065a074405189c5107a0a22045c21f0ff618a41d98e79075239c41cb8c77280a2bc2024ce13014a1f5c43983d7007e0ecc01a82190fb202140248e73069214e40458e751cee38d406f91b303fa1b423ecc1471ce600d473a8e7701be07649cc47d787be39ea3a5c74b07e11ef633986ac8f670bdc14447b183e222ea3d6c3911fd91eae01b80331b1508762e7821c8c270ecc3094693842604fa0fcc16f044a07e2225d09908951a1e6578f9c8c3b020c29982a91f223e744aa45878d661eac40586870c3a206c34985868f571acc3fb8819272d1ea66b1831f0f2f3e2c8974795839a50e22a4c5491fee444c011809d015a15b432183290d824e4c2a482050686073c33f85dd09e2173c96e820321691e2e0fa90968eb728940558a0c8e9f0f5c1fe46d38d3a1a9c369471f965a2fac2b08be88e3b10ac2d58cd48e37017480b46f787223e4a36ec05507f90dce8ef837321de015437b46d7934a055c4d045678ace30944fa848713f51a5e8ef803b241a489436b86fe8d2b0f3444b46918082084c0a187930ea622e2345c87f23c119d622f8b348cc313a47a64613876208822edd2b119e21d722e4cf29211a167604a91008a7f27145698455159d09d66988e42840f081c14e832925c5081e2d2829d065209d41038391058e14fc11085a5053a0ca42ce827901d634b41ff8f4b2369167614e83290cea0cf47ff420789ea169410389651aae1fba29fc4f50cea19bc1d885cf0eb513ce08a8a8e896b19e43398d4889673f2c9f784b191ca3c1a001c0030d2d01c600180708947000c893449d80063a9224dc003105512660018b8c892f000c3d6448f8006198223fc00322b111a6001871e8897000c38d41cb8006072a207c0030db91036001871c87e3000c40443c180061f6a1dfc0030fb10e5600187d6872319d433786ac86fb02943af43798b92176c4b241838d7a060a1b9c05721dd0dc62b4850b11ad08764718300838b3e1444a41ab90823bca0abc46312dd01de276859f09b50016285888b2711000e0ab80050072000c1cf849b092e054423487b50f020d74273807707c63462001ccb1043e01dc001815d028e345400281570072126c24b839d23da128a001c0031a0905ce0fa90da82af103c680400580ee00140e280051105002e0d8824b035500160ab800b000a33820aec3ad00b6483202cc4ed0a1646fa002c0590936125c68a8d0d02ba32c4019839f000a126424d87b10f6a1e9c3c0840d096a0d720aec0031a0a0eac03b804102e6016c90486e1003205741fc8d1e80b301dc020800300b234141d6805b02e61b8400c815d231505ce0018d05075a184a02cccb1073a138c24d849700660d743c087b5000b11a40ac8cfa80070014686800302ae002e2138ce08007002c00187bd1a29002e207800a8007103c001800b80b21e5429f81728007) (ReplayFast.packedGroup 6 0x12be6ab8b7506ce2d9c257881908aa2dec36281f50c39180632690c6895f2dd41b38b6708a62d5a1b3caa5145a1804302811510ee49f4212810b023210a47cc86db04ee2cdc34d84af16ea0d9c9ff4605954a28b409c8f4a86cf18045528a2d0032121c5b78367035649da300c869154a28b4358887715d22a945168acf15ba2dbc3008f99080e181421a80f70dee15ac280830f26021c343db928306522d3237bcaa5145a04e4300844f159e129c00c88a9003213242b486c1115918165528a2d0272113c1b58f9915d249f456780190bb2109c30286f70f7a268c31f870093472b3c2ec8aa5145a129c00c88a9a7863aec20246f79f8e4caa302c5cf0aa217742ec89a303da006437b856f12ca2c8c5af80bf07dd180656780190d361a8435386050bf21804454901916822dec983908f0cf62cdc45d82d91f062d3412a8edc95bb2a94516801915b92ba65528a2d159e00643588877090e2dbc56ed277108248c43009104959f2b3c5528a2d03ea21dc5be86b502723d2c7b880f70232020c59b805f06420cd41bb924b16dd2b3e5528a2d0d6307bc3584aa59aae2a92556c5f90bae1b143134aa596ea118c2308b7b16ae2a5e2fc86c5250921a66ab8b749033115422b8b7b10ae28b2144c28910d2206249cc93913892a465509089145d29de6bf862a904f25fc4c1896f12ee2ab44b8449782e2125a225c171089501ee0b3816300f6209a500c807214e093a4b0c1cd03aa36547ca495d853a2da2259c1150965252e11c823f11b9250620283e1076d24d627e84ff1d91140e27484730506140a493d0e9207513ce27982d2923b1d1c94f821691f31344687854e8283050486648db89c238a246bc5f71e05127e69f849e8fff173c3ff4099813208ba45dc2071a7122e60e68adc82ff075c0bf45fd808217f2354cfc509b516ae2d586a8915315a475c423b94021ab2058c23b0161222695f8ae8910f14b478e488584fa41420bfc1cd02fd1ece3d9829090e72214163875c90d30a0c1478e109033387c735828105111eae43489e08f2345fc54e4755a632370443b44e99b9613a46ee41f383e643e40e189410f8d1d3e05590150e2b402484946ff8c823ee233ac32303ce122c2b08ddf0d1e3e22335c5cf28691986433931f029e1f6a2d6c28f1c3906969c389c4821302cc45481ef034a04242d6422da67647f411645ff825e3fe22d3c5770df61c0c7bd87fd1f4a163c104875489e736642ff8d2689d30a0c6e444d994622d6c2328b7e800b0e9c00244c38f56369c0178dce856f1af415b86ac860700641818404893f373c01a8e16883713f481e41f99ef61dac0fc440b99fe0064880803b11521a5a1fac5fb1ad50fce2e189650d050f0e1b685491e510db66e5806514ed041600c8ed680cb4c7c08283df1cde0d146e58e491cee07fc04483d91ce615041f983f51cea109c73e84e926f61dec74883c322f20f9c236840b00ca132c2c984d91c563adc1b64065884e39240ff91e100ca39642cb87d109f20db419f859a86db14d41d5821b1ce2127c71a406585361f64089925300ca0db2205ce731c924dec3bd8e9122f211b43c0880309d200dc73c87fb073a102c8f0843726e2121492c440b8b2637cc71543f5806e505c748877b12123d34330838f09c6102c73e43f3815a4c7a082d31f07be4c7c21a8fe709e2483c33c83d90a860fcc4398e6f1c26396406e810504fa0fd42164105820a19ac271838f0817135473c43f58cf23f9c927920f09a21f7c264867909e20cfc19e8be70bf2108401390e706690fce14e8d39231e1a0c9e443cb9f4e49da176c0b923c906e69d98ff482031ca408083b3080904061d98101043e3a22080c3d70802040436e803f010a0f840dc8e870496233c0fa938706862f34131410187be092c1b389651f460fcc20d840107c215f41fb869d0d4e0bb421484251e7623f422481011e0213cc6444101884a10a408084f304c504067828efb0202318477f42ed8d3a1a9c0dd821f0c563a2474382639852214c2908af6832701e441341859f9a02540d288b911f104ce5c084c282030e5c77d40e9881642f2062ce151cda0a0472d408b8d4e169c1fe405f83ea0d0c34c805f02ca1f9c3ca878b036e022c15188db20da0c2c2ce88cf01161ca49c3805f0fce07d43ca8769036e0aac2ef83430d321e2c15188db20da0c2c8fe827d0266059437f821f02c610141f3824b00fe430c050885d010e3ca406280d79d1244c475840c5828e0e7430d82e70ec21d9c7488709018a385c211891d1c5a473c71740c5820212040c99155191208fc6eb408b80be1e540fa87290fce1da40b286ff270e0d0c34e88cf049622241488fed22f601fc3a7405f8e5210140fa83430d3a1a6c9c388cf0496098c3c8871502ce00f440c83cb0dba022c0628f99089e3df406b80e9110e017c4178d29030a109c1528287138a0bb433a40c58e52101413181f50e2a059c1a1869d07961b7434d8819270e233c125885d0232042c76c8889117634d44c982368117031404543cb83ea1c540b38729080a0fd401e824b079601e468f47158e5210141258117127a0f2c09a813903b61ca420281f506861a741fe838b099612fc1319387119e092c16091fd027204dc08c8a5720a22222131c729080a07d41a1869d0d324e1c467824b07c20f8c1ed888d11ae)) (q (ReplayFast.packedGroup 6 0x34ac88c9037035a05ac1668b230946415409586dc859b2a340e98a3b1f923c2482c849d0dba04c4534426780360064276837104ce0b3429589430e0200641b882670d820b3427683ff1f8a0e3c04f821b24a6006c10f805911760ca416790f515e20f6c261834b263e4c9c4338f4710c90dc61d882cc84cf13b404f821b00320dc413382cc86e32e5484e88ff06cb0a848cc42cd89da027c10d801900b204d49d4909d11761ca496b426789da027c10d801b0032087c2958267213a23fc3499199064a0b341ed916f082d0b3600c909d059a43b4929804706e224fa133c52b09da027c10d92530032169445d8d4304ce19541328365002a00741b8c3d1122229f21b2c019043608bc1b28d6b127e00ac34d837120c90d9629584ed013e086c929801b0032087c1b283db15e229f486f82d28973423444a42eb941a2dec784832306ce0bac932444d8c82431a1a5cd57013e04d4914409f8bae355c29480190c42187c04f854f097214cc102834b043e006c09a844d16a61b9483391191a691b9607183ea889b109c22681cf0686038c52b44b98696087c06c43f383160cd21f5c86702b24c7a102c5290c3e18841029077013d0d2e00c83eb094e14a4299861f026a13b42d984050dca0d2c551897f148228b40f98a1520ce0c9c1878a6f044a248c54a864520bd0d2e29983eb094e1014276861f0a5200643728621026a146c25c898312e215dc1a587fd0f9643e44b683f303c20d0c193896f0b7f40444bb43f38a3604d44b8857706961ff43e584ed0c3e14a400c86e5130645044bd864507e512e61f581ed0a66129c20284ed0c3e14a400c86e50c4204d428d84b91462286c2bb8b5323ce027c4209278897313b430f852900321b9410f85330036188409a851b0b7e12e41878a4520ce19d450145bf89da187c29480190dca087c299801b0c4204d42d9851b0972291433a85bf140628dc19390668dcb342c37245bfa05618d43fa87f111d112e60f686bb094e15dc1c880bf23ce0d2c2d387f328023dec05280ab1f1a088c1128d35097229945048453073e393c534932706d2108c71844b98eee0ca48108a1087d714cc310813509720c3c6ab8a9b12fa101451f8a2b0b7e29b43bb832914260fac54f45bf8876404482c8a93153e418450944b98e52419c09a8a131536187c4be83eb22962a7a1f5ca3f209628aa1c8c577017e044218ac31523190c4e89b82eb10d625fc50a8aa30aca29ba175d0e323cd04d64c2813505d60c4c353914b25a90c4e09a82eb06264ea431f868286270bac09a8019097225a402f42eb843e04d410d82eb27463c942948f91022a0064276805f054216fc19a42eb823206e209acb8d08520bac10d813485d72e3400d81151f9a02843af4135971a14cc10f85390a56006c27681350c5a3c9400c8921022a0e3c0a381191aae178419a8f5f05d61b3413a8dc322a234f2175c33527da3a1c43b83131e9104d62e38b8d0a6607d47df86c1043e18b47928f73084e059c09a852b071e006427686550c0e253447c8391010e259496f814707d60bac8a88dab1b4212946d442eb9b4e397474982eb1d1d0fae71c8d9d1c8238cc71e8e3f1c7600cc1f54b95853e350a5c6c3b502c92e06325830896fb260c4fd846313fd28365018a13141a4f944b64b7b953e29144c193e5151124de5098a6d153e28fc49b8a2a96eb0b745cb4b6f9c1638525b6c0c116d315d47b7903096cf109c1514b658aee1adc2c740098012201a5afc3b9099d2d36659862728320adc7ea45d58a5e1752440d04702bd15960f9856486ff19041bf47ef818e435465146bf8d7e1fbc26988809683213c185426384c63c7c3664b3789fe40f2597c05b24d5055e0ab89a4965b0c848994b239e1244dc67b43a789de0e9c8dd4b0182723e0253bd13b0669245e8bd8f9112ad1d6e4b284788d9f07d48f7414183ae05022e2cfd7193513563628a76870b1b1434f401b87c6006a15ad01114d9006e2e2801b065e0e1400d83b50b8a0a8433c83ff0a6636449cf83ab1aae155c28d86cf056a036426a46cfa73e0d9c43b8f0924523fc442086cd1b5a39dc0ac875b24c917161c2801b0a5600641d583b50a66355c27692bd0bba4bb42e28d9123fa389421381210d2a3b8c914836d1b0e1b3c94445c5870a006c2ab84ed1aae17746c891fd076a0ffc0dd85330a3617141b3887724523c246df8d8f1fe221040ac92650d9a1d6e8ff8a248b8b146c1b682b509aa056494444d59f421354055875b1f92284c50a8d2f1082284215ac917056a260426ad23b130625f433a896c856b0ad450a8aa303e62a6a15ac2b514262a7c5418f0907790ad680688591422210415a438580362c8c26a933b237217141c244d589aa092a00dcb0109aa2c04591801b03712c8e5ca86790037092c00d4b018a661f7c03b899295eb086c4338661264e0e7c8a8891e95e32cbc5c08d0e95d30f6c1fe4adda2323852567c36703e7122c0f94649a0e61fca2d8c5f50b61052e2318c7081ab052c06a424581560912322c6450c9237e2552d1b521de471c3634a5b88be4b4a36ecc1114b6115c6094085810a1b7420248099bd620224d1c24b1ded22a61b68b52834f069c08348698442206628591b88def476492d8220895f14248dc4367895e28b41b38b6708ae21a230ec329245d181699a80770439) (ReplayFast.packedGroup 6 0x6660cc8e67005639ac0cc8e6707be397472c821f1b4203a410d8e32833306641ef8e5c83330f8c27182490ad615a43288e591b92066433b86790ce239ac30a937b0f021df440186e30b72164c11c82678032136a11cc51b0a1e1bcc13388371c6506666e482491cca15ac2b48e591cb6066416084b510ee08e41f442c18496146c73582a5050e3e7c8cd424987360d5499d8e2b058239ac2708e590c2a0f7c1ec83e30a9239747328e611b92391c8c385410ef61e0474887b5236646448bc8e6307ce11b4124840523c2129c21b846687370b047358e590a360e6a1aac35506c239721aace65058239ac28d8e5907360f641608e6b1cb20e3c2708e2b07c6372401b835d0efa1b8c41b8e330ef63a441aa933b0a3639842358e630a92391c8bc846d23c21e4c8fc446b85820f8c7308e6b09c20e3c6e4803706ba1dec748941707d31524723439b9c220a9c31491ca858313c472c83df07b20f8c72e8e651cc23724271803705820e3c715835d23fa1dec3c08e471d221ed48bc941708da398c2138e11032a186c0a9846b0aa6223a160c2c1080a0f9c1ef8e5d07c6372401b84e307b2398427891fd1c8e1f4c8c842c187be39741f18dc9006e138c1ec8e611cca13c428d8cf51cb2155c2538403080247f4723933b04920d743bd87850f023a4437887c1232245e4a0b84711cc6109c708819509261bdc72f839b07d2368416082191c650b068168b370d66183c24c42498a360e8413391d91b4104a60fa803f807e4e7c2e6803f82524fe420283d7007e10a400c862909de109412493bb0bc2305201fd3f907ae0f84202801902c6059408d803f0b960b041028c568bbf0064011801f231504a609480e7008a4fe421484250c5232cc9dd85df0606178628589168bbf04a42e6c429286904a63f381290b9717b40b24129a12e175c7ed4127824e04a436c459f82de072a057c037015d153e8d08e0c8a9b004c072453592ce4612283c5c71c55116e8b1835b1b19028e42380a287870a9c9268cf112150e4e29486288713282c35f8a1110a6122c244845b190d0e1e2ba857717690de68859135209d0dc62ca8cc086cb0db4914434b8d8617ec015914884770074011823a860b0c9c182431389de14d2184c4290c510bae5fd8a58859b1424283890526750afe04490a5045109ae80a87a11ff1057610d82ce80b70eb48ef805b21de0574135840107120afc21a85dd26750afe200838909920e1c448910884d70eb413585dd0b96177c547805b21de057400c8219043e0afc2a48405085a15fc221841509b61e9444a833f25da29746c342bf875a2a3c8ef805b21de057421683e5082a340c2648ffa84eb3ca430d80d684d70eb44a242679cce0e4c72f41b98a2a24120d6c8351cf5050600c83790b3e19ca09ec2ab054e0c948bb41358032004c00e801f00f23edc8b640658d7a2d3202cc06500b1027e1e483fc80cb14bc3628343039a00ac032824b0b36506465986270d3e10ac38e872d0bea0f343454065843e00ac3628343039a419c39484ef270e092c299852900b210948b5859b200a2d341f083df1f6a1afc50583c31f860c8c0ac8a111d0d0166394802b0a660aac148821f270e1b142cd80d91496293c52940518fb21f9c86c40478182216480e8b688057355c015805104ce006409a821f013e0164276851b008e10141d8852b027a050419f8fc50d5223e41a58ff51dc20a8419780d91f92442c032848b126e2a0a0a0c13d008e10141d8838f0056006c10f821b21ea0d2c13a8d3d1b86339c846413d80560144133809f00b204f493d827b1fea05045b388f68283011c04f801900a20164202927b0caa21047fa83b10056099c00d8135043e146c150832f21ea050457a83db1dc206b406c8a10835b39dc70c815300c905063668dad1cee0564932885506250196413831315360b3451f404780a2006404f805909da011c032842711ee0d9443c4065813e04d41ff8a8e808f0ffc09a809f151e027c27685350a1201440dc93b30056099c02c912522061ccc19f82a28057027c02c8135035a1ca401583ff151e23dc2118427013e13b401583ff0a6a4ea400c81ad00ca2594394821f00b231640ed8ae90b92011c15f402b835a1ca420281410446146c2768135013e086c10f801b00a201947fa83b100321954015910d0c960c245ca87b1014a099c1358da31cee34cc709426b81b228441758e868283099c276809f00a206b4032801b1fea006432a864b06122e5410d8059043e0ec4015903707b61f541858af1227900ae325830904d62e5400c804707ca443453e83d1014200ac0a0830a861300a418482a3014207340ea817b1b2a295a032c4d10b4201920d6c051013e13b419f8325037217841ff8fc480cb16948cf40518036027c02c81ad00a23efc0e7908f089d014604f801b035a3e0c21b9331280a19441338019026a087c4b48331071e0ec476990f50a6e01447f78b431b4639ec3f48e6e80a3099c09a821f013e146c02888a706e22f4a028c135043e027c02c821b00ca368c738911900a2384c2e686e90de21e1c3c286eb0ef23b021b8c9b5017e0dc435d83910b4e05648a7940086e324e45ba82cd9426416453641ada6621b04a0282670036006404f813509da2a3c51d81d3151a48a4769857b0a56177431f88f90a9a3e0c1f28555014a))) (q (q (ReplayFast.packedGroup 6 0x2d444be89cd1086274a168c9c113f60c7c74485611dce186c4fc938712fa0b5c9e489cc8467028411942b9938216cc2e789fb05e20f042b3856f03aa05ec17c82d105721ea22e9d0af08590bc62fd82f08acf173c4fd830f0b660f044d8856713e218cc47485c390361fe440745678ba6170c2dc869d0902235c7b443c18d8a1ab2178c24d13a60ca44fd8327064a0c3c2d989b105720bc440d87f9101e27da178d12f13ed0ae60cb8566849b09342e789fa849b26c411289cd06720c3c2d9863513ee1acc474857710261fc41e08f7b0ed6093415c82f0911b1b1427048839fba220a445c129076d027e13385b9013d103619d80bf081906be0d79200910f391c11e8dc88517386473b828b1d0d0c4651f8a93062229b21cecb351aca2c4a00cc0190739092e00c824a850b006414247ef80321fba1e2c0190789220600c888089ab006426a438580320e1243fc019208d1d6e00c875a8d9f0064367406580320192322c0190c8901ee00c807a901300644044133803204ca084c01902110ade00c82b6832700640c9487d8032223243cc019111508b600c822c8d0f0064343469f80321a7a20bc019082d106600c84188d2b006434a41ab803206aa1c1c0190705213e00c913e830700640c1483780323d4232ac0190ca920d600c8e268d030064340471980321c62412c019109d1f4e00c8ab48f8700647cf47bf803221e23dec019154d1ed600c8eb68f4300647b04799803222b2392c0190e491de600c88b08e67006449d472d803235ea389c019110d1c4600c890c8e0f006484e4701803247da37bc0191de51b9600c8c168dc3006470346dd8032441236cc0191241180e00c860288a3006422846a98032251a345c019131919fe00c887e8c97006448c4623803221f2310c01911f9187e00c8ecc8c1f006448145e18032388a1e9c01907a5176e00c8df08b9b00646e245cb803236e22ddc019180d16e600c8964841b0064106459f8032256a2c9c01912b1159600c90c88aa70064388454180322532287c019127913d613e80fd01c6384a271c3271e421dda270c02b0c5511be19b859e887f10a4024440b803235fc9e9809e873b13c487e89650f79040610c8e89020239fc71b839d09fe16a473643dd9d1236940808e151cda39fc01c86a5043238da1d2c56102550bb61a28f6322c5092e0f7882520521efc3a9840a829731dc0a58a7e843b3ec483a41d98d8a10fa095c24b1aae31b417688cf14f604ac9978077043a48ca095c12b04960bb44ef90d7119e29ec5ab81d91aae48ac5778be9063a03f456e8e0085db2d5c12581d91aae04ac9158aef18ea0c8c176805f13be2fa453d90d7165a446470042ed84960bb402f8a7a85db355c63682ed24690dc695a84c4849704ac4ef90d706ce355c63681d918ce04ac577824b03ea0dc463a84c518723cac5d4437183b2319c0958aef061e355c6368cd91eea1f1c0f391408497355c6368a7b08c631cc12582ed955a4902125c24b0d2e07640958aef1aae29ec9158be901c603f46cd81591c25092e1258a7b13be07640958d572456435c6fd81591b25092e03489df061e04ac5778d5718da07646338b571752408c05f87131e6e033a095c12b280a31d2095c01916ae07c40958115104a058a095cd5714f604ac5f49351246904ae53d8d5718da118c63986c502561ddc61c412b9aae31b453d81d918ce121418f846318e618cc0f881750256092c82e8ba88497121431986b50ed6204c33285b3129d04ae0ec8c6702ea0ba419b827d1aae31b40f58c1b21ca04ac16b82550ee6072c1768edc83b3355c20281d918ea277c63689251252188c8108aef0aca30e20ecc6c10c82406412581d71eca277c00c840503b24a741e38a7b12ca47541fe8415165e3e42125c5bb082a092c19486ff0e7a404c4ef8f6521ae2fa41b887ff11110dc633c83dd09d1092e37f8be91eca2bbc36086410f8619fc6398fbf119e073453d85bb01fa0b742138e1283b32d5c6368aef03c6435c0ec81f31e7231d437e86ff0c823dd45f48463063a03f4639819b0f8605bc1948c3883b302fc5d441878056088207fc675213d037e62f8864806300c41ef8e8a806304046d283a51d0a00c41cc83a307c23a047448dcd074e0f5c30480051d063a1c1f391d10f3200ac40183711d1900c61d28e85030e10a470a80df020236940a880311d0e0f846e6915501fe0f5c38381d91d05061e1d28e85030e155c1258e8d1d0e140432c892f09c213bc1eb8e83001e11bc27c889718d513867468e870cb2061c2ab850111f618a463b43a5874a109470a43a58aae04046d280f702a2108c7468e870a0219641f081bb22aa059450c418787620e947408e8909be04046d284e10852109447d81871d09138674484df0202369470a8031102a39b226dd1551c2a0f7c73f84db003610d226dce6d029e01a474488c909c6223c006876c84671a241198d1b218906160208184896b006401d853d1681126655880c488e32d842318a248657047c15582a706562572235c46d1ba5119e0fa8d1287d30bdc2ed43979a2e0e5c43243c387860aaa1b9d327073a345a1aac35506e50e6e00c890d206a48021aac1150dc24402160c4f511750a160be90bb2192073c82d427f92023f7a124c9c312be0d9a11cc9c7138212144df40c5818a09fc70982851cb1) (ReplayFast.packedGroup 6 0xac9e48609241e151c29b84f125323f9c19e92110432020c040807d01de0ffc1f1924f0b5610b4072806d22764a3c19a8087031603d401b81991d1e3a4c2528e38806f00dc6ec811b8d0a13f4489403792121dec3be8e910dc600dc342918922d224d475e8ec5282e3b1a01bc0371d52066474e82011d3d03d61b682571cde393420440ef803e0eb4028c01f07be00643ef802b2792008601483b6803f355c00c87df241e19e4908802b0036009c00f84051c564cec1f1856703ae1fbc53b401f8872088200ccd57005613c400d8021004e006436085691f7e073c5e8801f1f8a19cc014d1850441007e2788d57003215a47df81cf004200ac3e9866d00be099c1c19357151d00661ef80290056007c02886a10b423e7400c40298d8a264a00fc01b09e2355c8fe80290042017c013802b1a920d0c0e6805107ce0f8c1ec848101de36bc1fb898b0d5a42a42fc801f020e29f2077cc3d10a63bf476a8e010f123bd2028cd57080a008601584f100363f9c1ef8021076e0ffc5a283070a6a0882010cd5700d23f9c01584f10b66006c2ab805123fa36444c983070a8e4e1c362881720ce0d0c0f081cd090203bc06283dd05d62fdc18a80210a9d03be6ab802b071e014427891fd13264e1c8338d910a8e3f9c3628343039a120440b83e3075a182400d8307084e08640778f1f058613fc34293191d8503be36688771d0e3d3c7a440519aae3f9c01584f100361b042b488cf1f7e1f4c0e78051018a24ac22892570d51014600d83711aae41a427885691f7e073c5e88219010200ac3e988cf280a3f9c1c79119084e32f42e386dd0e320e0c27c805106ca497478f85a9263101467448e6d0b523b0a00dc01b00a209dc96e8273106238aa045c02723720882028c01b0116007c10b91970996014499d40eb87be3eaa045c0e701d6022c077801b037a061c21740ef804e1d648da408b8036022c1b0918e8117039c00d81bd19bd006e00d808b0236080c0e28017004603ac07980e701de0fd407a8cde84070f0410d82c7279202b49788be7067e014a0e2c0ad011609e400d811b0782071442592f100a60cf400d808b04f2046c8fe83510782080c0e2884b25e2014c91b812303be0ffc96442038036022c08d8279038a212c97892a0838b47f499d81d50592252419f8be6823715ac2b48267042a3b2c0e780eb10b5022e00d83c11c5616942d794050235014628288308037014400d86c3038a41f42b4868b0116073c10182d2838b014400d86c325e2022a08dc42b214210ba045c3df07b210046ea904480370d2c40c811300360f7c1ec904480a30f8c028802709e200ac2d2808b2792350a045c50504410146028894f00a20e4c3da8e2b037a022a028c54900a25014715811b06a2349a08dd4051c5607c41a7408ba43610ba028c0510b5e0f7c215405180a2017c08d921d011649ba08dc02700a2017c99d91b90442254c0458279225a098c146408b98c62a3a028c027196a088419e833f1bce085416387a5015a099a013c051004e477c0e2811b01160f4c889833f066a46d499d821f1c5613c43ef8bf525324f249e982770db2075c23c43d3838a046c0138aa50d2e01443ef920f2242328c19e888d07be17e40764051804e071408d8aa507a5009e0e28027022a1e541254027880a071408d808b1c564cec10f8335004e1f7c19f902110f20f7c056842b19aa2f9c221875a804f0cf43148f9d279213c4908880d00a2009c43f411b8116071420283df07b202b419e833f17ce046c1fc938d24590fe61ef821f1a8a016c498808b038a0cbc99d821f1a8a02b42028e2b07be016c2838a5d112a0c9403485570256192c2e0408b87f2071419e85410ad610142b483f9038a19c433b88350cf20cf426282190c060f641ef94050856211c032808b0b0224c43fd8b5887f307141988aa50cf20f4e1ef8434838b07142b4856b080a087c3e986c100be3efc10c81cf151e1bdc2bf92a70d01071699d8e2b043e1a0c20283e3015a15240dd840b03ae07440ed87e707f20f4c0e28d8706861b14131440b815a4a6434183df080a11e402f840b00b64ae2205d29908161b145f34683807a0f64056929900be0212146c28d0ede2712325c5770c960af435d89e311322742325c57718e230dc35988988b832eb45d38b19135a454c55e4587917a24522b7c485203d070e40881c31e59159e23c809f09e24982283c75b03ae0f4a178d19508f109162ab8c99160e2f144fb824518990b462e0866d070619ca15cc46122bd08c615c88710c5226846a289f704620b4215cc3e313f226842a489f70d6e155c4d885770b1a1fcc7bd82b90412401c12642b986da27e4110808312fa0b6c4e6925313d909361ff89e4806300c473f4231849a27ec4e08561057208c44fc919912fa0b741788327131e25e422e89f1249627a2178c9b113a63fdc7684231938227ec18f89f70ac20ae41788fed13f209342838eed0a4227749cf8083085208c2283c9c113f60c7c4fb856105720bc44fc824d05b22734758852113ba0f06041862c85e346644fc89fb138216cc28d84ed0b0e350c16e82d912fa192c4e642b993ee00ac4fd82b913a640444d842b99f3a0ae2126c99309e24cdc94c89f705721a0c4e993c904990b464fb89c113f60c7c168899309e2141c99b929923fa4e1c36287431aba)) (q (ReplayFast.packedGroup 6 0xe3c09a827d07c604ec05682ad1fe21e4c9c5805b053e127c011875506b203643c2875105bd02b600c8027257a02b403b8121037102b600f802702420884034925300ee014c6c8884102760f8c27891fd0b6600646a28135015a499411886df25b6361c1878325048a033c5858c5120b22f22067c1350aae19a440e881b0e061fe4067880f158502b600f812100ee014c27891fd003235146c888410b6604d42ab9137015a05041b386cd0a9d02b609a9137003e048403b8053003235146c888410aae06041c380ad201d060665584631545050609a913707c601dc00c855702821fac7068d87064a311a0a0c135226e155c056854e80a700640908d45004e0d8403b801f028210d4916805305361e4c0c081b986c24cec8fc41818ff600640138361086a351491680530536007c918838f026a01dc57b8e411cca3aac1308eae8283009c1b0801f246204ee09a807707c615241b686cd1ced048601383ab003e01dc013802b286a47d400c821f255a0d84918851b026a155c09083670d9a39dc36b900d24c9048600c802b004e01dc00f9435037213ac8fe8361043e10d4090832507c63894399844f0bc603dc18791f5255a48c409a836d02761b7c757861700da2c2209dc13500ee378c89b80ad1d5e12b430b87c502764b34468413b961a0d4c588847f15cd02b609a80771422022e2318af6804f10142a480772676006400f8027155a022a013c0ad043601dc94c83e32676007c01388ef230a0bc2013c0191a8a007c03b80ad0ada21040138135067e0d0413189d6826b006419788ca80ef00641988fbf03a201dc4278fbb0d8215ac00f81bf13464a5402984790702101200fc01f00310406551831914dd03ae07f8a1880cf0cbc97e402389b6369200fc141026a019c0c0933b003e0d8466a802b030e3f84075401f830204d495e8023023e04ec01584f10bae0a8414f91fd045a0f8c91481011e3e007c30d911e827705040c0806706c23352011c18106c210d40c0806706c204ec0118a7c827704d40c08d9100ce050499d821f1a8a08641b08f430276181c3d2833f03ba0a8a0c0c027255a06040a0802b00ce0f7c66a41819a8a2a3a0a0ce2b026b04d40c083ff03021b440e2801902824a540138479205e21a20e2c6d10ad615a416887c31b3e4a54285852708f106060c08019257a10120c0c5690ad6006409a8181037e014c20241bf8bba00620c0c5d10b461f0a0b5c4870af1019e033816b003206040dcd2bd286a014a0c0c06702d606e41b0933b1c5600ac7f3860f218e06047a18dfe837300642ee864106024af4029416b80320cc471583d900ce006419f816b0a661954015821b09d61e943928d0f03aa365c950416b80ce0cfc056933b1c5600641ef83d9266e1c945f390c7030235147a186070442084c7d5412d9d2e369c74d8e951c2e39bc30a814f0f21019e09684eb03720b342ed90c7196a0c3c10d802b0a36009c2ab80190f6a47f46598e2b1c4a1a2481a848108f64ab40e681d503ae101c362894f0c4604f40df85e301ee33fc372842500ce0dac35f816b02561704496858b0d6615dc3fb87f30f5e11fc2208c3482d71afc4549035004e06640b58dcf1c72369c5a98af902b20abc055897482d712040b59035004e2d4c57c839f1b5a3674222848b055e27320dcc12d00b213ac9d480770ad904b609680190dfe38ac99d81b900be2a3a0dcc6c5068607343078628825b04b409ac331003104b609685470a8a12040eb8543004e08848178478825b02b42b640f59ef6433a077c12d089501b66548ca50b8a27e201bc33f0eb9007e2a4836c80371adc2c44019806e0e3c6ab801f0032006c2ab83df07fe0ed41d5821b07c615241ec943501de0a249ff84e900da04d425480f51cde0db455b836708e248a471a8437037103d66d9819902b20a0c07a41358a920f8c1da813516ee2a747e8836c826b15241f183b504360eac1ef838f026a0db473e8ee50b6e19542b48b7883733db46758908826b36cc16e861701eb3acc74d40ef806e007c1da8019286a355c1ec854907c6086c1d583ff0aae271407a836d0c3203bc4e08c0517de15d406090bf15a6383c49591f5127103be00c80371aae0f8c2a4801f076a0eac10d83d9286a03d44e2836d0c2e3abc00d8e6b0c3218441ff83df0a36118c25580ef125625cc52a8a4d23ea48c45b685750182291c52883390562125207acfef01df4e7c036c1351fd2167a01bcd57003e13ac013803725262064257847903b63edc97f40378032506465982b71c5600641c9941919660adc00f84eb04ce151c36280590b360f7c9278cd4803f006400d806d050e007c00d80370a92006c00c806d003e020c14480e309d20f7c8e0808101ca086419f838f0ff60ffc1ec80ad0e4a469481f87011e861b1c40f91e1010e062c1829405086e03bc737836d081103be00f801900360eb4041821900da0e3c3148b4317a60664196828305ae3a8c3c78e4480db006431487fb138900de1ef83ff076e09fc110401f80da007c00c86291aae009c19e833f044200dc451406d803e00643148d5700be228a00fc0190c52006c1438289003e088419e8d57067e10e401b92d700a24cec28881b880a3085c2a68746806f3e44316895527b2247200fcd57004d0066028801b003e0f7c1c780190cf21f7c19f8bf50bf2) (ReplayFast.packedGroup 6 0xffc0af8acb08c2281211ec32d00f60c3c0c686510ac244ac11e8ad120420cd211ec18d061e08f41968561225601ec19e8365022a0eec0528875170e0f1c37080b3083a22021b2c327031a0c3c1968561225601ec19e836520222e1c106d05f078e05f411986a308fa107482d8e4f00b7016c10683fc86cb292423083ff17a908f64c4832704790cb60c681ed13862624a028327138e08f619689a880f70cfc187818d00f6270c4dd89890d7615d4a028327138e26dc6b183370c6a1fcc3fa83950fe223a42d985e30c16189c4e2407b847a0d94566818d06ea2b5419f801900f60e1c56c83350ac22d7c34443878b9e23aa03dc33d031a271422f8acb138a063400c853f08c628143af813900f50dd656a81ed0d760304052909310b20ef40fc8c0b0a362b641b58acb089a440402183b686cb5014193836506ea2fcc5eb901117090dd61b28375014a03040c686bb02fa501419f833d003240a40da83830772133c5b4851b0ac2063452c82eb08c6205c4e2438388fa10941f2437586ca0c9ca02818d03da0ef45f09055171d0d96193818d17ba2fc41b280a521261bec7bd930517150d960c6832702fa3d7c890833f067a006481481b514aa349c230812b06c21c4c6a9920506da164c5e98833027d08f60c681ed061e0d941ba940505762f745f88bff181a18d40ba80c10d6a4504242912b0f8a3cb411e910e8577063415d8bf30ade2fb215dc57507021ff415d8d6318050e060c686bb03da00643e587030f4612b484988231ac24054052839907721d7c96c42bb818215d40c686bb03da1dcc3fe8d632166163c47888f517c2157c2ad833702ea18ec8218f5b077e08f42cc84fb03f211a425e860d087a0aec2f94375831a07b41b2830f15aa0dc65688ac908762ae21b2c30f064e0ca456a8ad116062b621acc60909422c044514357822e0d4e2308a58831b2e240c6835318122cd460289c10aee02fc407901121821fcc5ed8ad31ef635240bd8f8d0d3242521aac3192285063659a8c0506a630242b086b313820d545ed832715a606340f2907917110d5659a8c0506a630248088b8886a72e244e0940515a6079459a818d180a2f7c82a86fb17b61fb40dfcf7b0c8606fa046c807009e0224017808c86a3003c6d1434f83ca11ba1a5c94f00564f22196c9b72022265a18ac4c323ba219468b841b264d0c16683867c841f366481d82071fa903560f483bf09361c0c06a41078aee246a01cc3b30869003e034800f060a384c01c8023071e39ec67c84e706ba1dec3c0877d0f0e3d043e086e30106086410f8e351cf213fc2918faf0b06161430683ad1ce2083c97783750dd6030c098845d08aa39dc2018a2b0ac2041c249848d1ce63c2424a4307851209f43d991a6860b01a4007830509ce0e3c1d683b51ce239e427e83570d0a1dec3fd8787084e39d431b82191c690c160118e7a8603209418642f1a40a3cf2168cb0d015627f2166cbcf13fe0af465442c992fa209c4c1848512f50b0e50c856114290afe4c1856112fd0ade1d282b0832329545028a5314921ee4528418da4da2702025c35b0f0a1bc407e8191031a48f4025807280f330cc16b8a908027004c00e80790b750ac608b8d5718e10676052836c82c722343134117822e058c53f84d30bf21b14270859a82c7278c095819d00d2058c65680a50776278c0ce80690256058c6568af301562d6a0b1c117094e00640848853056207d408b819d094e0424429803b056e0d540b142b78a1e1914863410982120eea0cec19d022e129c8318f9102ca214c20283c7207212042139418856304a411583e4833b278c0f6812b1f0e1f2479b87c71eea418c0b28af301ee06745ad422b878e101208bc1171759049e1158fa4822f278c05f8c77094e04ac2f5814b027207d47a581671672045c03480791eba2024429404d8d764ee43e487f91e6e1f143b58f7b0f9e05c424381ed067615dc05f840d1f4a3e34a0082bd22b647a402684ff011202a426f812701610abe2fc829f816a02cc1e2428d86c22faa141c02f102903361b3837723e215dc58f40afa2c61dfc39787850df21dec32b84e50f3602bc8e691730e9a033487942778b5a3ad2131cf5700e5097e1d18fc284af0f6c3444245876e36bc095424396de054c846410787b602841b6404984fa041a007ce6f07ae368c10f843f043201243eb8e791cfa39dc71a8e7303fa13fc0078ff2846315f42aa422d922e142c289862a82db14a42fb862a811b02340b68242824f123c20790fb024e1caa0b6c0bf02d908ae02780b082db05bc0b68a00840715dc05f86bb03da35841f7848b03f502c629d8089005e01cc26b86e90dda195c3e880b104be08aa100c36b217107e638a8d6083bb122c7fc87c70fe23dd43e2876b0f9e1ad419b93f5228a05bc0d086350eea029c33285970ac6103420780bd057d075e00c82d4838b173c35e867b0b9635320dfcfbf1f1a073484a41b981561aec0e1412f825e12b20ccc137124d005e00b85de821302d40844077898201da0c0c1991cd101c6019807082832acc144413b81ce2dca09ac31703f104866d98da2819f1a4492940ada0d243d203bc4c90d29016e0eb883680a7211c2e4402782520c4a011cd570031007e0f381e51341006601383ff003e01dc01380531b22210427891fd003204846a292bd06c2)))) (q (q (q (ReplayFast.packedGroup 6 0x63492581a481e315642ae8ff90f8e1fc47ba87c50f6e1e7c9808cd90c664bcc23b803501f2029c7cd8cbf0b2a200474887a70fa21b248e7841106de3582046c07b132e05840c5808d162502c603d80b103b22cc442b8b29026206344cb808702c23fe43e487f90f8a3dec3e781ed1142229435d8b13073a15dc15e8f8d01e2456a058c07b138a06440a3818d132e021c0b08ff90f921fe43e2876b1ef622844528b13073a15dc15e8f8d100e2d949a184ff009e147c0584191831a01ec4cb808702c23fe43e487f90d76456c58941778ab2047435d87230e421bc41718177220e3cb405d91ce82ef3fe43e48f370f8a1e7c0f680a9235a34bc6b091b11045058603d817702c2501414a416182c206440bb807b07960d7a0b0c19102ee062c03d8161270e485c14a9239049506460bb818b031a01ec50e819102c20a5414281a588ae2cc20c8c07b1fdd05de03d818d10ee2aa42438b33089a05dc0fa854082ef0064360807b070e3fba046c0870aee06340f68ff91aca0af43e291e9201e137c04385771ef6201c0278f8d0a7607fc3b5802f00f60584362818d0d7621dc4528b3b1e3602346a4847f061e089a0b0c605066621da08ec51d0ae647c2078c40d0a760232043c36700f7063404389c300f603c452a88cf181a12cc2f240f181e208344e240f1810e270c0c6807b0c0a1b146068d490bc9021e078807b010e1814495811d00d203c403d80870c0a006445185010b8e17641b0908f005640943608680823b03c403d80870c0a27140c68019114633cc231850106c225cc84781ed1ed604748c78161089e11240ea81cf084e101c0db8fc1032105864b9836b06f642e4526411d92e64c947f88201149903c603d88cf010f0584078818d00f6021c38f835708be0692043c3ff01e2271c043807b17e605dc05281ef037623340be811d0aca0baa0bbc0f1138e021c03d818d0032424c37d879f02ee405452c82eb0772118c3af82af138907be07889c702c2021c052823f19c60aea0b9c3b906f9058603d816102e607bc0bb817301e229640f78161031a1aec23182eb138a0a1411c87fd07fe42cc5f94239938e0e041ff8bf282e701ec30289c5031a118c00c88cf1f0625cc5198fb311b905860b0807b031a00640b986050a02423c11c89c5031a12844518f99027210542138be5090e2b2c25883588473181422f89c482e707bc07882b1031a01ec0b941ef81e2021c4e3417389660d4a0b0c0f1031a1aec03d816103da3fe484881730c0a2e3a0b9c173031a05840f686bb1ff242444e2845f170505ce0c681611ff207b435d9091282215d41ff8b8482c303c403d818d0032271c30289c508be26e42318f4512e604e4280908f1f322014213817281e305840c686750ca203c44c489b908c225cc0f7811508a64f844de4161831a19d432883ff02c226ec4c4823d0aea051c0f58ddf04723f8c231828513890586328807b010e05dc0b0423d831a19d4328807b137626244b9857503de04546b181b70fea05ec0be87f1136e08e447341e78d0a3be20b0c0f1010e0ffc03d818d02c2407c0f3820d20ce2712106c4630319079e0c681ed00f629348b083bd014a23620b0c18d03da01ec83389c508c62934519894b077903c60788561010e01ec00c816103760454756818d05724b620b0c0f1080a0f9c2b0818d003202941f083db10ea057c2428b8682bf158435d81ed1bbe40347888f2d195a3c342b880bb261e309a078c405010e01ec00c83c701e202cc0f8805a81e305f41c181ba810f06340f68019010e2b642b080f1159a0ef426780a507721242078c08715b203c48108ac920222ae2078c08715b2063435d81ed15a245048488ab8810f06340559153010e300c2438d65171d021e043818d22a60f1c078868917c103c60c6915320b22e3a043c18d22a623d447880ab0d7601ec00c8bf30aea1d3c060907f212621640fc8c0b07723cb42af855b0e3e1bec382851b06d6121c3cf828d1806220c3af83b70d1200ec8808be10736021c19b83170c5e3d5472d859907e101ee0c6830f00f6062c078867502be271c19a8579090e300c810868917e60ee43a7415f82c2057c194807b0316063400c87ff138a117c1ff90dc82c30ca40c680f10d7601ec18781610af2121c5ec9059170d058618789b7137e05bc31d93b90f8a1dac82e89a882bf0ca4078807b061e06340b081e702be26ea0f3c6bb03ce02ac2bc80c12126121c37d8bd9026a2e1a0f3c9b7137e26a49dc80c3026a1f120b0c329031a01ec19f801903ce029405589bb136e0e1c4e289a908be05844dc83b90ebd079e194807b061e079c4dd89b71352030c09a82250e7609020f3c18d00f603c400c87ff138a190419f867b00560ca40c5845f21ba057c3a7885903f20ee430d836b23aa003c951415f97ae41645c240f180f606345c589c3017e062c12481e703e62f7c60686fb065204d45ee407b81e2063456a9405181a0c3c1938bdd0d6a0cb403d833d171608345ff848522363d9c3b9405ba0be1a8c0be9039078e416c20e805a81e308f40788989280a271a078c23d065a01ec19e830f003203c4a02832717c22e3c21d9055180602940be83c7070606d2078c0f1061e08f456c832906e103c611e8ad90c820ca403d833f067a063400c909b078e113447581d508f6108c07890af2202) (ReplayFast.packedGroup 6 0x1b40088561000e0b7458689fd1796327c64981e3067602fc24480ee80230c9401a8329064e0c3c052836710ee0044359805b05ba22d45b8406d812a0ca41929199038e00d43ef81ad064e0384036801105ba2dfa036ca81006a02946ab806c81c3001c16e8caa80db038416e8af7162201b45e78d6513fd038606982c28193086401d82cf0d420c0203cc095064a00d43ef81ad06523fb419392010192085c01582210d2e003c5e9856100f20b7416c8a6281a7284408040c9812a0c9401a832710ee2d0c70980bd81fa004204ac0c902f61ddc34c830b038e1a6c2719067017a034c04a82651aee09bc01a9199030a230c18340d3819205ec3bb86990616071c26884c109c6419c05e80d3172a486c1f0832a81a71ec4064cd2b240203248578fcd0082024c557830b0d321a1c1a181f525360994069821f08321ca400c84b9225a0294070836710ee004436684d90d6603ea070c01902bd034e0648d2b1f9a42bc049830b0d320d0c0fa929b0c8e1a8c3508bf924021ca400c925504ce034c8778219075a1462069c0c91a563f34857809306161a641a181f52536099435180910e5208848c28ae9128103266958113005603243628343039a235406993c925b9034e42280c9822600ac3948019014a02f406486990c9a22dc1a181f5027e034c13280e1044201a48ef835102ba057e38b93ec82bb0d9c36686d7195a4992070c729022602f406486990d46193445b834303ea034c0e881e10432038209fc11301921a641a181f503a2078445b864d0d4602f401587292202088407080d381a600d2070c209017a1ca4132918515d20384052836700221b5c09f80bf21463e9209fcb2516360acc58a411385220aac01a410181e20c742bc8a9f1fae2a4a064c729240202f401584b50202071c064822123321a6c40587708203480425a910d017a029418581cd03aa25841a18d950d5e1a6c06980352576038443b80110d9a03ee36b8e771b5a49940a781c281c300645b793ed211a23b469e40d380320a2c3668a1115ee0b7484640c9a402071c11084c923324aec10b40bd9aae00647c1405b933e269c4bc89a48023029450d80fb01e202fc1b38577094e07b4a0080190df63cdc7c18f7b0f9228c4127914121f2088c514873f10ed002e25380f103da07c4003940500220294059800b07ce07e442c83bd080a0dac28d80bb12820c9c56b8f428023129c00c940503e2001c0788ce30022291405e856102fa06d41c183b9078e133c51c401199c6129c00c80f103da001c35d81f12122420c7fc8011090a4044535817d036a0e0c1dc83c7202a299a008c00701e2338c253940503da07c405d8a73129610ec54c912111b2037419f83790e261afa005c4a7280a03c40f681f1000e029405983db07c2004454480bb07fe05ec19387b111aa1afc17a800b022500462538019000e03c42b0815f10ea004402d8a38817702ec07840bd81e207b451b8a45147a0c6458140bb948a4154539401181e221d42428a3c800f0d9c6ab80c9152a001c50a80f1153607b40088aa30d6a18cc24291410f8a1f1c3b587f1017602f433285b320ce2a8410e806780ce00d205ecaa3063e04041a48034817718cc1878327065e199453780350b6616dc0ba835512662a841298a610bf60574416401186ce355c0648a95000e501450a40079536006407880ab02e2121c0038a850182441c5b181a31545001e54d801907ce03c4055848702e207b4435886f03e62a8c0d18f8319b22d8c793900314de1c3405d80bd000e1dcc31d8f5b20861edc3e6919108ea1e740708010819303c46ab8a9b03da00641b380c9035606dc1b083ff0ebe481454283b9018204fc50a80ab03e6034c55186fb0dfa0dfc0d18f830ed61e7c7ba803514de08d41f6816f06da1a3c1798281033504fe0be8ce31eca07c417a859321a600d48788833027e33320dbcd5715360d9c06481ab1542117c09541ab9536006407887ff0d8a2a8c0f98a1502fa44840f881b50e2608ac1c140c99aae2a6c00c836701e206ac3ff86c5154607cc50a9121016607c4389805b019106ae1f083db1aae0696546841510da3bc42e941a3863a0c5c01a8a6f0343177465c4191a2b61d04867418da23a00d20b0c2f5006904be0789011101e29b43f990730e7d040e197803481f7355c51540f192de02c44b680f112f605c44bf8d57003225f435d93b90cea1f144c1876b1f0625dc31d831720ba25c2078cd5701e2260c00c87ff0c82074c36080f99ed640640d540f192de02c44b6897d0cea25fa058c0b10d8a50144b7898312fe25c43bb85be81630a5c0e980b1006a0a5c4be898103e250144c185b7003203744bd848512de0afc78a802b1e26186c77540dd82fa416c2b240b1865e1ca488e81f1023e0bd40fb817d059100d66ab803480f701ec07c88d0811b3e740159418810f3fe43e387f11eea1f143b581ed0d7618d40d093f503461dd48a2831b10423e6c05480dd0452097439b87350e12200c08184630b7901ee7fc87c71eea07b40ee80fb034500d603d80b11fde01ec0c68997010e05840f688a1114a1aec04681d7006a0c3c7a4812f162500d60eb807b1676064404688770c1202c450e818d132e021c0b08ff90f8e3dd43e2876b03da228445280f1166606945959145034603740d0803503b9069603d80b1143a)) (q (ReplayFast.packedGroup 6 0x24e02d821907c2023c015800d012600d40088d570142084c4b18215071636bc4a092e3008206b415b866f04621b72050c05b067e0044020803504320f84047802b22ea46140d68daf056e50143379201117d024e02d8219011e0a840b2829d07c200ac19f8d5706620cbc21c92011b5e091415882b71e7e170496b805b061e023c2d988bf0c5e170c331405b802245bc0478041012a169410c802b07c21ca400c93cb0022370c8468b6f1a7a024c0a7835b0f0a1d4402d827d0e16062c69586f504f5016e008920300b634aa04ac2a3018a00d2049cd3d1b860e8469d9246811f023c0208112812302d40598f3c811f023c38d83fb0082012c048809501e610ba048c041011e02440218434811f0104025833d067e004404781df058a1aac7cb408f83520104025833d1fb20044049818908da086c19f81d5035e2f8c02182191bd23e5400680a10d464b0423d82ad0e7a16bc19883e309ee16e46ab800d07c6010402580110e7a09f48b78219043610141c780b7011e3a64758882b1d6902de6d18e6f1cf2309c73993111c91023e8e0812d06ba1dec3c28e910ea20b7c17080b71d4e023c72940b79056498c85540a18082012c0088f97042a0b1c35685db07c613da025c2a7051200d2006c3d907b602dc05083d7264e217c98f82190cc23c6443387db0436345c91f93cb0eda00347e9888f032a332402540b7843202dc01a83d901420f6c10d8d17263e0f5c993923f098602f441c843707d6186c72b40bda64e345c4338c270f0a1bc42618865062a0b748d840b787b202841ed821b1a2e4c7c69a83d704fa0a8423986150432345c993923f09860a6204bcddb1b8e2c3c6e44095867e0cbc01a88730511017602e8216811715dc82a868d1051016e0f88041002200d456b84988083016c0209119021a010402d9119280a038c8338729004600d4008916f0116423404a8d3d02b203c4003800b153e28fc0978310812b07c42fe80b30aa5022e8b780e3006a02545a1808b001e12e204ac9632451022e01a8237168610a40c38fed23f612e2020c11503ea365409c813702b6016c900801100820cd49c38094808304540fa8d950272010405b80230d821134045802b07c2354438e408b822a010405b844d03ea365446786c1027204dc0ad88f30442022c4aa84cb0cde0f8466a4095806a0cd402f823706c200ac7f68faa811744a4110405b812a0a84020811f016e025c011853d00b61b1436985d52832155434f405b823e355c020809505360464198802311e6022c34b800f00b602f408c8041016e025c29e8069014a086410f815d24aa105a02dc0950232022c034811f1a56355c02080b7012e0a8414d8331061e0244011853d11e60044052833d0432087c6ca9255024a105c47085650ff62bdc02d82cd0d6642dc2b08667048e206a045c11f1a56355c02080b7012e025415083e102320cc4187802311e6480407b8011014a032419e8d95024a10ac20380eb011603bc6f1837725a2312c4fa8ca120b22f0a077c0ef000e2f144fb8c99189a05d425140ef81de2f244fd905918a103be41f8c4520222efa045c08b1dd10386583896b1615022e04580e081d704642b28711028a1a84555821b042a495433f40e181d6001a045c08b1cee05646d640c9823e025408c83310082355c47980f70022029419e8d95024a21dc00f80c916422684702849c81ab15841c64095812a033e02c8d44812b047c0118d57002202541a181e1039e0f8408c8041016e025c29e88f3014a033c99793ed01aa038407780bb06f2118c8408af681df03fc2b08463223e3a2a070c0e1136227ec80889d281c303845e4905518a10386359856120f23a2c5618317173503560d28c28819f046402088f301ee02941b3932f01922c845158b7713422de45a591231c0a0cec2bb80bf199e18d4736861101a9032643b80c9134e3ddc4cc40c986ce1aec43b81c30d9a02f62b29228812b047c6ab8041016e1a6486386c10d5e046429e80f70022029405e889507fe025205ec6c100464fb484683410e2e284457b845d08c6033c62d409586ce21dc3668e871ca2448c8c9847110223594135817104b101e62bd8faa802302541938329064a34ac900803500221b1403c929b0d0e02f4064830d06964b7442640c98d8a05b42ce8141030e08149e49128817b1b14192803503aa209417c93a7007622fc0c3828880f300443628095064a0c9c42b81f51a5621f434388f30a7a02dc186880d25ba37f2008c095064a0ca400880e319fe07d4049809110921c9c03c8fed0e8e061a03cc095064a00440718cff0126024439381f50ed20c9c6ab8d2b00823f34900807915020c045fe86a3084240fc7ac805280f3038c0fa8cff01260244393884924021f640de903f0699016e5868cab13fa2f2c24b8c9e8023004401bc3e10869004604a8327240234ac192801105f222ec96e84ed00b6088416282c7067a00dc3f183fb03bd016e04a83272202016c036c33d0ea5016e04a8327064a004417d9101218e34ac96e82c1028629f2008c095064e00440fa93e11a560f8412b8a7c802302541948325233200d4193920100f21e4c0e380111c26032402d80bd10ed016e01a87df035a368c709805b0ac2355c1bc405b82a2001a008c09506520c948cc81c715021e4c01a87df035a16cc193830f014a) (ReplayFast.packedGroup 6 0xc9401a405780aa021419e80150d8a355c01f8429061213bc8b58385084a019435086a70bea17ec2fc80770fb2015c4838327064a00d41c493fe80af008c1eb855480ab021419e80150d8a015c02a804b05ee0264958894f1f2d015602a807880af015404b8085067a0054006818707c200fc6ab802310ce4c7c33087db08e60a3c1eb803505ce237c9a887610ece217c74887091422193c2354055810a0cf400a8097007e00b4011821f248a0ea434b805700aa0bf41cb40978162025c01580150d8a00b431593d3126102c603c8097802a02c40428325067a025c0168023001a012c05a80b324a6212c2fd8269043e432c0ed80b72002477205bc0151aae1014574857d020902ce05980b0816b0054058800d03aa212c059c13d086502c601a8289016216bc21940b1810a0cf400a803505120034058894f21b102c60ed884b037a10c204bc085002a1b146ab802324c2238c41684f70096188420283c90aaa0f0c1f440858046025c0428d3501620052047c023011d02c610f8d570d8a0d0c202862b279a07449e98cc6810b025c10f801500760f6c6ab9387279a021204bc01500b2016a047cdcf047e3a6203cc00d030d018615282870069017608f8034802b00b40068d5700ba018400a89f91366264433a89ff011e02e406189e7012e3efc19883290a9600d44ea822508c203c413689cf23ca0954767848700f102869998034811f023c04bc1f508c203c2047c67513fe1aec7df832913aa04d43e28461277203c403cc06f13e50056030802d1aae017403c8577017e023c0bc86bb03da11848488453095a45fc57b81f50026150400a880914b619d464b408f805a355c030807900ba023c7d48b0903ca41645ef8c4f0df60ca40df408f805a355c030807900ba008c2308f83011e413482c8a70811f008c0f686bb21223e0c46781f5061e023c21d905900de2c12047cae7277215042268c4880f301745e38ac70cea11845e78a43119e07d41878579090e2f04037c44d0a8101860168d5700ba50140848061178e11845214061805a01e4030806f03d243ac2308ca880f327e423080b080bb32945e5805d08c20424003405d93fa02fc01182d1161a3ce40f986fb195604d47c18c52805b355c02e802d0d8a1ddc9a8803520ce07c4a0282b70046003403c8097030e023c0d880a101264ac468d822f04761e32050d06700464d4401a9405056e0034362877700f2025c0c3808f036207c487080e707d21cf43738fff055a494c2fd8d77123e09c41f380de812f00d455291b5011e480c0d64079806a008c42b8115011e45d40d6402d80ba025c2e785b300f201a409580a10b821014158812b005a203c6fa879681430ac4095832311a62bb455e81ed21d5025e03c85ed00b9024e281931e811f09dc73d407980ba003411080230a3600ac0c18059056204ac18785c10aee023c03c802c811f0ac415b812b10a622746328aeb22a6276a03cc22b0d11017602e940500ba008c7c18b5880bb04ac4f08c6f03da0ac415b87ab00ba016c03490eb175501764f0812b0a3640342428c69175608cc808873f1875016e0068220805b04ac8088c370cea2b8200ecbcf1622315482c89fe801b355c006801d0032016c98f861b0436345a006c21900b6007400c802d0fb64c7c006827d10ce198478c82e70ece1c2437782630436007400c805b14e9003603c833d006a00b400e801900b6003498f87db05020a3c239805d0056023c2d292371066085c9e482c107c9023e44381ac80bb12fc264850d0a22145426a87ac805b007400c805b011e00d498f805d005a00f4022886707d64c9c10d839f2626345c05e835d0c3646143c282ad0ea20b9202ec01900b6003452b800d00b6007403c808f00ba006498f803508e6140c30b821901ce0fac367812300c3002c54e405d867e0234379834b042e086402e80610d9e069a047c08f055a016c03c801d00320a84239931f053609f4006821b0432345c433861505c21d9c3b287830fc2309c46d932710ca011421c83630265023e02d8079003a00641508473263e0a6c10d82191a2e219c8c2861522ba21948e4834709fa1f74141809680f3007400c805b1a69007600c805b001a01e40478951003a0284049809505de43644a983410de5028626584d1236d024e01a8a571109007603c801d012a0a9402d800d0032295a00ec27d011e461400c805b043601e406b8f290432007479290710c2a45747e1825f02b20b9c3b387630eca1e0c39787e106b63e3c29280311ba23a8425b865a803b01e4089801d0bae01e434d834303ea023c4a8800d230a1a9c1fe805b230606cc10c80191f863ca410d822304ea05645218a9d150e03c47d093e4803b016c0479183036601e4177817f0432086c006801d0d8a1b0424080191f863ca40b2827502b21c5c7d08dd6803b0bbc45f801d0cb9023e10d93c9055a006402d821b00f2035c10c8fc31e52088c047825f04ea056454e82e5000e03c452187670d7602fc2d388dd0f0650048b1894b0061023e10c862c80f3086410d82ff11720cf419f82cb0de620cc3a382f70f261eec9e4862d0f2601e496b405b8022016c1f0808f01260a74971409381260f84047802b04320edc28b8fe109b9024e1f18093002245ba049c08f005600340498d890142175426a40a18126023c01593c90141))) (q (q (ReplayFast.packedGroup 6 0x1952073c0cd1aae26c4a028ac3015601c40728bc7028e0cc401a82dd01fa28ec27a8e1312c6438427440e58c12355c5e485cf164250d400a40cd828e031c253801900e2033416a8147018e182400a8b26818f010c063809c819b129c00c81c5152e01c403dc457177901c60a38053066e194431a8d57003201c4359807b0ac20c64066805503d618243628015071e14cc54b943527923e749e6862b0b66178c47488130e2635141ca85750ae60d84072833503ce3a22072c1f1120e33bc890912b175d0336029807b0632355c03886b30c6a0cdc06686090d8a005429994350c5616cc2f188e910260e542ba83ff176103366ab89b103d201ec0388bc7019a2b0c05583bd17620ffc06ec465174d03363288d57178e014c03d831900e215840068019028e03341978ee714760b6c9298b92819b2f1c06692e680f7014c6ab807b164201543629351006a118458c8533152e1c4c9e48b1d22422c544318b1e80f701ec43b40cd92c6395203dc0531aae01c4590831b113e226c03d899480e32f141b380550c12005454b84571771014e0298b9f1aae010c5cd405380e2014c5d040cb85520052038cd5700321af41c38071280a2aea038c605061e355c5cd89ab00e22c5a029c9ab1aae2e6c0298abb03e62c5a029cd5700a626ac5ce8b9b03da182436280cb019a2aec58b80150ac244aca1a816d1732448430f40cd97360334328827d07e503365ce89ab20ce4e1c55d8b17146e122c07e81b881970c3c19090671575027602a8bce80c72f2c06380631aae006404e81f5119e2b1c1878b250af200542438539273e004c5e080410196167a063c043018e501456340c794862f2c35d80c7006a03f422b8bbb0d822c9418e83771782190407c40c79aae031a037c01920ae1054037822b1ed637bc36e8fd480df0f3482b404380aa010c0378463148901be021805508be115415890ad1779010e02180cd0069010e231804300de0184501406fa80a01bc22a8abe80df42b422f8abc80871ae4031804303ea233c2668467061e01bc06e8b1f06ee115407b93e11639037606e845508be2ee4856812a81bb233c187800d094e00642bc8487041e2e4416c845f06da2e94020939e80e32e740b58b9880df07d40374043831609f4360806303da129c00c8a411436003418e8f830af228dc243816f147a190411988eb27c6113480c802b01ba229c51a836d04aa44040218edf1db636d40388ebe81bb1c1c1e68416819b129c063c0192665015602a80639366117c22a8463135a26bc85680f080ab0154031809d164a00540638035065e4d3c34d84a714760a7c97640c780c62f2c5928055013a07c425393af090a2f0406e8a3a813b2c9490b801480c7015403192170d622e8a031c05508c601860058a1a80ab0154563845f157a118c22a8a03215a2afa02ac055006a01840f9806309160d9c44f8ff9023a1f143e3876b0fe2027458b8325257a039c58c409d89161ad431a831b1eee1dd426391450cca16d439c4077863601ea030c06100c72f2c8a98b2480c301848a98463148101862318a1a80ab2b3c8a98b2522a607b42458321043a117c58c863124ce1574231889f113605dc13583ff1635014e9a88034809707b40f580f0808b355c59040058762001410f80d900a60f846ab821b043e0014015804b022605942778a23013a243c517852900aa20f41b4804480a7355c20283d7000a087c0b284ef002a18241d38313180214240ed92fe808b06f4943872d07a20fd2013d2ad0069001600284ef084a01146ab8027002a18249d492930f7e15ec0858302804f13bc6ab821f000a10941eb8405004e4ea49498c010f7e014c06387bc804f04a49c88b52800b10a42778425074e00140318609002a142c022802701ee146c1ef877900c2506418785b1020a01dc200836701ca047c04e88770d9a2d5435d80cc81cb039441d4063874e03cc1d384291966018c362900a813b0f7c1eb84ef071e00ac20280ef009601840228425021e1e84181850b074e50642d881050aaa03ec04e883a81f70c9411740ef871e101413e83d709de086c01580ef074e0c4c600929300a614240ed80c705a6113c3ea86e5085d03be1c78405006a0f7c1eb84ef043600ac2949419196603ec02983fd03b6031c44980ef0dca015207dc38f080a0f7c01594190a5200d41eb84ef00c603bc02a80f385360162077c4251a8208c494340638a66086c10f91f51096018c7ac40eb94420c6c518409f813e1012073c38f00bd038e08c803481bf239401a4095812a044a06dc0f108ae27aa06bc0dd02fa073c84040cb879e0e0a064c3390be20efa04ad33d01290316065840f0292036c241407b82de1acc245870f00f5030e01184730fb60a3c98f40bd87aa0db205cc0230096010404940b781e2416400340b58aee0cec35986350e96433a059c41f1c1102c601191391a2d02662398617263d025e0118274810b0cc401a4057a1ee39ba02ac02b085d00b64fd856113ed005602b805500820054362802d0046021499380970132166c8f1839f075e219a04cc02d00aa010402b8085012e008c99380150d8a189491f8d1727a6445204bc02300560dca042c057002a1b14016800d010a00ac046862b044224c42fc8b2e810b0054314821f010a0054362808d11ae166c02b833d005a22e44ab922280cb) (ReplayFast.packedGroup 6 0x3fc7e4924b1421007600680070aee03c405f8a9f153a1acc2b0801d24a6297c2f480b514da00446718062803b001c54f85610aee03c405f80191516179c05a8a6d0022007402a8ce314250156055907a803b2a7c2b086b301e20c9c03140098086006c003857701e202fc6ab86c5152e14cc00e80090c56178c02a8a9f0d66158405a8a6d0eee018e85f8a1280ab14cc9e4800701e2010c02586bb21223fe46a2800b032e2842004c30f0d8a182400380f1071e289c5158a3110a22154025802510ee0c9c51086350012121451491210e25002635d857728220af47fc91e70aba1f143e58f7b01920022012c6bb017e0cec24590f9005e0af40128f2c803b1b14003804301e202fc6ab838f06760d0c6a481e1003a21dc5158a3110a2215435d848b0bfe3e1c01782bd1e5a03ac012c7c502de02a405380c511a100763628343039a3524021800701e2006400e8a130586286443a80ff014a021a00ec6c50c56178c1a181cf001a212c0f08d49000e03c400c80430156007454f8561064602d4701801114d9007607880ab008635948a98a1101763514012401b8052006c90b90ad1aae00745838b0d08aa2bea00ec01b215a007402a8cab08aa325202ac367273e03dc90b832300aa0b44968405586ce42b40f9845513d50076041801b06ce4e7c03c80411aae00644fb8ca50156018a00dc0831aae006400e801100aa01c400d8b0b13f632a45bc80ab00f2018e2c38005228e026200dc0710022010c2bb808300c6158403c807b003627e46b8817880371584021857700323c5c28d801b0132376c3f9822301563dec843824c80f715dc00c898f16123c5c28d801b0c920262031c07100c621da038c1150f61018e00881f5134207945bb8019273e150495e836101ee00d4902819e80ab007400882e9215a355c1c7804300aa018c90b8877091600bc4d28455133900be2bb80bf28220af46b28ff90ab200bc3e28f7b1f4a093c0278fad244e01ca031c083215a07d4316808300f2485c2b0801900c64af401a807108aa16dc4e582d91ddd01c633a899080c7020c03c92170ac21aec2bb8019071e02fc0f6941111ba43ac9a0822322a20d842a0836d1e1e481420940558d76004485681f5003201c490b805503da42447fc806315ee18042a04063a42e115457f93b90ebe15041e78c8a80ab27bc22a89fe803b010c8568d5700aa018c00e807196d611545bf401d808642b4038921700f6115400e407b95fe41644f7407198aa115462140638086355c02a90ad00c601c45a38455169d01c603190ad242e19d4573845515c5018e021901100c6485c43b40638d76122c18d816f273e03dc4684055810618b4856801900c601544e98b4b0ac24e7c90b804115ca02ac6ed405580c601c402a8b3f185a307c05a405580aa410495e803480ab089405a921700aa17a45844071a57a3faa031c9fb192230bc6288b79017e04c48678749242e0d3c5854061817e15dc7fc91e9057a1f1426f851d1ef61dac0938f8c80ab3e348588c0e8087355c02140539a8a00d2022c15106a1010e02a8053008a010c194860900c62c9c065806080c7010c02980630196076401480cd1639018e0318055008a0c9c18780531436280c52085ef01e100a62998857010600a44454063808a0154193804300a6027454b845717722afc4d7915316390156029806300aa2184038805300c61944022805500f600d43629067068600940e680c7019e29040698a1a819f00d40228055013a2cb4389813b1701031e5628877158212149d78986813b0154304801508c22c62043c7130a5a1d7c26484d11f9e2fe203dc05300c6033c02a407180a6018c9c3805480c7011402980430c1218749c38b2700c3291400a8a9700f5010e029804300c1014e02289b1178a2c84029832706522b0c5e481e501563f5c1de8bbf20422ec2029c071008a004459089b10032018c56180ab1c060c74191803501ca06840294071964201145e280190ac203947c1805280c70114008908480c32f1c031809c80a702745e4404580a601c403080c7143601146ab81d910ae2c7458a8b2106ce2c9c4ca808710ee485c066c4531631021e387848b010d011603080c7008a0276021809c818f355c00c8b2105aa0332030c07100a601846ab9405018e3eec46780350196119c06689b115862f1c05580e71726037416c8255273e01048708dec81cf00d40068d99026e06642798207018734ac06140dd80c2355c0298071018e032c0668bc5174e2f1c2909405119e119c7dd803503ea2e4c16c825506da34ac900804104e64f8476f8005043e459c90f40cd8086018a065c00d0c12032a063cd57004628fc16a80c680c301c46ab80cd00c2045490b878b002a017c3048043065e3952030c061147d03366ab8071019a03c45208a3f148a454c50140cd9aae00340668015055202745e340cd819a07d46ab86090086395495e8119174e4f8422c8bb6819b07d40068d99026e40ec34d8343066a0a6c7a5407181ba01c40668d57179103760668d57164201c406680e51aae2f1c06e8071019a03946ab8bc701ce03bc198803505ba003c03c40ef81ce00ac02980cd1aae5014561831700e203945e380190d823a249a28d5700323fdc30d908c81cf014c0668d57280a2b0c18b807101ca2f1c00c86c101ce19f447d863f0c7a)) (q (ReplayFast.packedGroup 6 0x2df202ec05313f9015e70e806300da018201cc0190142003400c802d00a627e401c89dd001627b492989cd05b639ea01cc9f7003214847584035802e010c00c8053006a0284000800b0072015c006822100fa02042e6816080af118c0f4800d161a2c4403590ea80730064050800b03d20004006822100d200e402e80570082025a02ecca521d632a202dc61b1d6100d602980170002010c00a803503da117c02d818d00e2413202dc12b0562016c03490ea806b000401a804700be284c0038a7903e2063488b805d01060ad2023c0850073040c03280e0806b0054000800d028e323c04c805d24a6040c06c87b1236a025200bc0350016051c00b89a100a6055a00bc043006a002c0a38053007248a423188c1118a006400b80a116fd005e1b3800b071e005c43b807b0206017434d80d927de201200bc077002d00e602980350016051c5bb80190ff6011c5bc805700c600e4932808880af015c022403580a600d40fa80de81332bb47998b068127390c6d88e9901d23ad2044ce6d1cee197c73d404f898605a41c783511cf639bc73e8dcb1c92116c71a834503fe1b2c05780890f0a013c12d405782a6186c70d403580ae00d2048c27d01cd023e182803480a309f4028408b84fa0fa2043c27d1979020e0fb803480f74d3c01a407584fa490a039c27d136901c67dd803480db0a6c01a4063854200d2030ceb11d6a06041308e42808b011470940339b4639ec73e8e6f1cee00cc0aa865909761fa202bcd45112900f60a3800b00bd00c6047803080773efc22392488073109c36d9228805301a41a88029168500de7da862a8053494c91440118022338a00ec0bf06761b540b984a2802f43e43e487f91e6e1f147bd86b30aee041ca0080bf1f1a456c12884df09fe473439886e308c61492000c00d003a0884000802b008200da000c01d0002005c00680190012184c010d14707d5007600e83ff002d00760348017071e02ac006801903ca008401483ad003a43ac2b083bd0166379200ec0ab0052005c1d9802100d2034437d879f003a000400c8c850182409a014c021003a01a40008011007200a4628403983ca43ac021402180d202ac06886fb0f3e007400b8c81004200440148c4c804300641d980432036422a00ec0690002005c055800d01a207cc79b87c9003a378c9dc8083008600241bc800f24a600845d9924b0c71007600b8083002e000400c8533279218240c58a970086002400e8d2b22020184957806c803b01a405580d10df63dec0f9838f07660eb400e84571929007603480ab001a3e341c8822302364c9a000c001002e02ac00c818b0d8232e401d80390cfa044c020801c8073006465c8039066200d43608041007a13a41f490e101ce31f201dc01700020064360800d044214ac2988798803b346c69a4001802e00ac055803b003222cc00e8f830662000411a875e800300d4006802b0442003c1c78d17123e46bc27f87dd1e82002c07e82d70fb6084421480010d4a4c9a01dc01d0cde081c18785cf0056005c006818b1a5648041108069007617842ce800f07360c04198800b006a03f416e87e4803b062c00e802b001a006402b822100c31674020824280af002c00b401d802e0074025c1470015011e2ee80348053010c010c0ab03ca02fc5ef81350df50076015800d0442005c0f283ad00d2006469a82230b9e010c4638a8d1e523fc42ee8bd2802f02ac00c81e5031600540218609002e2f7c37d8f7b003a008446780291a6a088c7c6802fa46a001a014c8cf001a062c900920d030d0086015800d067a19bc1108021008234ac90086971b7600ec2f081390fce0e6c1f080ec80430cf400a84050a9602c200ec0ab002e062c00c8cb90d8214041988035003a13a41f4801a803b32e48b7801b8d82140433d83310c7a00d405c8d27018609e200bc015199e010c05f80ab03ca2f7c00d801d0df61c0c09a87fd002e4d0c2029021194e0c8c055818b185237dc64c401d808604ac15b9078803702ac0f2804317be3cdc3e4801508be43e408b4017817e022c626400b86c2002c04181f502ce04949cf80410012233c01484cd08ce3eec316801704e6355c00c9405003621dc00f80350d820e3c02184c3003a00ac010401d86ce15dc19d88eb00ae04840b4835b0f0a1bc403a8073017e013c403874908de2d240e5401b806a020c316939f008201e48708092801700246ab80190086001c00d800b005e0074509402f81e2006488e8f65006a3e0c188401d8032010c05b8f8314d9002e00380f10d82010c02586bb21223fe47c1866b003a11549998361001602b4017905910f629a44758415108237bc36e402f9f0600340788a0f1412494c82a8a07014a4c7a00ec00701e2010c538822520b241540c88a17014a08fc0f883331e46392a00dc0f1000e194451581fb0d7621544288019071e501443b804d14520ffc2268361144a080c023901506d6146c1dc83e522022502004cd5700320e3c021801b01e2001c004801d145628c44288855145e012c012887703e200bc2428a2906c2434c946817d0466416c17a873f006a09e451081c1143e1a4c04882f0805f15dca0880611ac900962458025063600ba00ec00701e2010c00e804b0d7642447fc805506f2002c50c8a110156492c05d405581e2001c02186bb009642447fc91530016) (q (ReplayFast.packedGroup 6 0x118c0218001001a00144e640038012001c001400f9aae004c00480010022003c021800b008a00340208079286a00144e740118012012c000800301e20b5c0088003000203c416b800908ae00340398a97139500360098001001a494c00d89ec8023004c00089f900362732004c001001200446ab89f68023004c004812b08be0052004cd5700260054304804300020044a028009002e03c402f84cd08ce007400c89d0803b00040098043002a0044a028009002e03c4266805f0c12119c22f89d300330894724401788c611944ee401180260054000801913f6117c158400980260054304800100060b7416c80f1119e13342338091139a117c4e4400785ba002a000cd57000e004c0088001002e002400e8463001500766539405160d002600f80170026000400380110006002c16b800f001201e4a0294351955006e01393c8802f00740098001000e004401180030016051c23182dd001e01140208079002e501465c8087045e006a00bc60900462c2c00b8378803b004400180430016007c16b8045008200160078013071e008c00680031cf638d400e82210ab6157c0fe820b000a3ca498f8dcb1cde0cfc04582ed0b2e396200fc0110016004c0008007001a007c010940516122b7c9298afc804300346548c3324a644d200fc0110016001c0098027152e4f244388c2308ae30ba003cd57000d007600781871cf9005e1b080d70179001e32880110066001a004cb0d160e2a5c22b8afa800f002400880070026008c00680170442036400280410041005e0038013001a000c10f800f05ae005c54692531861005e54b93c91842115c61540098086004c00885610ca200240f480231cf6056487540119aae004c00a80010022005c095801d280a117c583401d88be329a00bc0110026000400a86090086000c00e805f003e50142668467012200945768ae115b607b400b9054804b000400a80432686117c3f980f515c9007e158845f08b22c2c3588c90803b004400980150c12010c00e940502963ccc88b40118026000400a860900220064095888908be1ac458340198006004c00a85b70ac2008c75a8e7b0056016a008c013002a1824017801d0ca2004c00a8609001a000c2b08a8f24a6006402a801119f9006600c8012803b004c00080150c12413200cc003002a008c16e8e7a802f0b640ce40139aae004c4d08017134a118c005845f1335005e00989a1002e002c54b84571339005e362816d002626844cd846101e207d40ec803f270e245c498802b0059004e00f80130086002c0a3838f002e0d9c914801908c623044628b7f280a21dc026806f16e1006600980430016007c00c802901b201040f483670aee005c0018b7716f20b74a0283511b9621dc0a683ff16ba39dc0c7801c803f004c00580170a662a5c4388b7908ae2daa009c01300be00c2009c025008602fc1b38577002e0c3c19e80310026306442e806900fe1ac42a093e110ee026c07b801f1e5e1bec3818f7b0ffa3e3401a855102220ddc2c684df03922024739861b16e100d61b38b771e622d52018c895004b005c0128605270e2de41588461146100963628017067a00942fc8fb5045a00fc016802b0b9e24c415840258d8a058a00bc017004a00c43288043001200a4328800903d202fc1b386b30032169c7978159011100c60128017007a2252012c01700b21b14018881720ce21dc9c38651000600245968049011a4f2445f8025044100c600b8059270e1b1401b40178062005c1b386b30ca2006400180430012051c01480d901ee010491480350a360014015821b23ea3c2c5a18223009d00d601886510086002400b802901b203dc0f480bf06ce15dc18786b30006088410485a7100e3cbc3a281590eae0a4c1b083ff04a609fc1db4029828e000c10c8028806300c400b833d0ca2000c60c885d027215049f0819300ea1d4c41780a28063225400bc651002e00c4019c147001100c600b8533067e205c328808d2792235c19e800300120094110805101b10096001800f05ae2cfc22b8b3c802f0cfc00b81d9067a08b401f814706ce010c016802b12622d5445588af03da00940848876805b0cfc04688d703b20cf411686290c4e087c29785f51f6e027a00bc33f006a00da001cd570032010c00b851b000a00ac10f821b0062000c013803b005a378c019800b028e00e406a8b7c8067005422f82b6805b006401d8031006600b201dc0931cf500e6000801901b2118c02083eb04463c2c0338b0c80670004019800b008e017c0338a128067000400c803101b201041f582230066333c7858067160d00ce00c8031194a2c2465481030ac2024c79440278c1214cc00a4003802e087c0018033004e03c2019c9a1028e118c01a89a48007006400b802b043600c40218367043e001428d8003072200cc0058039112a07d460c4039802e087c0138034806711840ac80328007087c0028b790006002c5158b5503ea004c7b991672445000e1b386b3008615dc015851b0032051c01a8b77245247d42c79265167e1fe473d8e7d0ca6000a01ac02b0a661642018c0850d8200ec65c808e802f00640508017006a00e4018846308aa117c078800b13b207d407193e080630054005814700ba014c2b08015071e003400c8221001e054c7218eb11c3a015c27f80410d0a184c018405380a6) (ReplayFast.packedGroup 1 0x20024001800513fa002c0a38d57247500160018013001200046ab86c5004e205c02580db13ed000e6ab8009001e000c00580450082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30770 : (runProg 6 (evenMask 217) (s30770,get4 s30770 0) p30770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 17] [30] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6181 := (m.poolC false [17, 24] [30] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h44 h82 h84 h86 h88 h92 h96 h102 h104 h106 h108 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s30770 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3842,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4905 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5579,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z3061 127),(R Z6988 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u84 Z183 84),Z4150,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1291,Z5030,Z1291,Z1291⟩,⟨(R Z2345 u110 110),(R Z5832 u120 120),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3227 u110 110),(R (R Z7239 u18 18) u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R Z482 u42 42),Z4456,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1490,Z5183,Z1490,Z1490⟩,⟨(R u49 Z2607 49),(R (R Z6195 u18 18) u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3395,(R Z7727 u110 110),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z657 79),(R Z4749 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1808,(R Z5418 u87 87),Z1808,Z1808⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6695 u110 110),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z4940 u86 86),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z2135,(R Z5640 u120 120),Z2135,Z2135⟩,⟨Z3108,Z7069,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z239 65),(R Z4257 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1333,(R Z5054 u120 120),Z1333,Z1333⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5867 u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z7263 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4574,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1519,(R (R Z5323 u86 86) u87 87),Z1519,Z1519⟩,⟨Z2664,Z6255,Z2664,Z2664⟩,Z3465⟩,⟨⟨Z695,(R (R Z4795 u72 72) u86 86),Z695,Z695⟩,⟨Z1834,(R Z5453 u87 87),Z1834,Z1834⟩,⟨(R u113 Z2943 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4026 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z4963 u87 87) u120 120),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2215,Z5694,Z2215,Z2215⟩,⟨(R u127 Z3153 127),(R (R (R Z7184 u18 18) u82 82) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4305 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,(R Z5097 u87 87),Z1364,Z1364⟩,⟨(R u113 Z2526 113),(R Z6016 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7333 u92 92),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4682 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 (R u88 Z1652 88) 96),(R (R Z5349 u86 86) u120 120),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u49 Z2719 49),Z6448,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3536⟩,⟨⟨(R u15 Z731 15),(R Z4822 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1893 u38 38),(R Z5501 u87 87),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2992,Z6891,Z2992,Z2992⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4076,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1259,(R Z4988 u120 120),Z1259,Z1259⟩,⟨(R u44 Z2260 44),Z5777,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3198,(R (R Z7219 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z426 1),(R Z4366 u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1416 u20 20) u32 32),Z5128,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u49 Z2543 49),(R (R Z6103 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3331,Z7578,Z3331,Z3331⟩⟩,⟨⟨(R Z613 u108 108),Z4720,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5395 u86 86),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2768,Z6572,Z2768,Z2768⟩,Z3581⟩,⟨⟨Z758,(R Z4866 u72 72),Z758,Z758⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5531,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3013,Z6921,Z3013,Z3013⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3855,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,Z4909,Z917,Z917⟩,⟨Z2096,Z5583,Z2096,Z2096⟩,⟨Z3071,Z7007,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z200 1),Z4170,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1298,Z5035,Z1298,Z1298⟩,⟨Z2358,Z5855,Z2358,Z2358⟩,⟨(R u63 Z3234 63),(R (R Z7245 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z486,Z4468,Z486,Z486⟩,⟨(R Z1496 u95 95),Z5188,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2622 113),(R (R Z6203 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,Z7733,Z3418,Z3418⟩⟩,⟨⟨Z669,(R Z4754 u72 72),Z669,Z669⟩,⟨Z1814,(R Z5427 u87 87),Z1814,Z1814⟩,⟨(R Z2881 u24 24),Z6713,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R Z4947 u86 86),Z1046,Z1046⟩,⟨(R u106 Z2182 106),Z5646,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3121 u92 92) u108 108),Z7126,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨Z258,(R Z4266 u86 86),Z258,Z258⟩,⟨(R Z1339 u82 82),(R Z5074 u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u44 Z2466 44),Z5871,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u127 Z3258 127),(R (R Z7280 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4579 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u96 Z1530 96),(R Z5327 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u84 Z2682 84),Z6292,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3501⟩,⟨⟨Z705,(R (R Z4799 u72 72) u87 87),Z705,Z705⟩,⟨Z1848,(R (R Z5470 u87 87) u120 120),Z1848,Z1848⟩,⟨(R u113 Z2953 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3699⟩⟩,⟨⟨⟨Z88,(R Z4042 u72 72),Z88,Z88⟩,⟨Z1141,Z4967,Z1141,Z1141⟩,⟨(R Z2236 u108 108),Z5700,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),(R (R (R Z7190 u18 18) u82 82) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4310 u86 86),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1383,Z5103,Z1383,Z1383⟩,⟨(R u113 Z2530 113),(R (R Z6033 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R Z7366 u110 110),Z3317,Z3317⟩⟩,⟨⟨Z567,Z4692,Z567,Z567⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5358 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6492 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3542⟩,⟨⟨(R u15 Z739 15),(R Z4828 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1900 102),(R Z5505 u87 87),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2998,(R (R Z6904 u18 18) u82 82),Z2998,Z2998⟩,Z3761⟩⟩,⟨⟨⟨Z141,Z4108,Z141,Z141⟩,⟨Z1265,Z4996,Z1265,Z1265⟩,⟨(R u44 (R Z2264 u42 42) 44),Z5781,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨Z3202,(R (R Z7225 u18 18) u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z441 65),Z4404,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,Z5151,Z1447,Z1447⟩,⟨(R u49 Z2549 49),Z6139,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3351,(R Z7642 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4728 u120 120),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5406 u86 86),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u102 Z2787 102),Z6595,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3587⟩,⟨⟨(R u15 Z763 15),(R Z4890 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1989,(R Z5548 u120 120),Z1989,Z1989⟩,⟨(R u63 Z3025 63),(R Z6934 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),Z4916,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2107 u42 42),Z5592,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u44 Z3081 44),(R (R Z7040 u18 18) u82 82),(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4178 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,Z5046,Z1307,Z1307⟩,⟨(R (R Z2373 u38 38) u42 42),Z5859,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3239 63),(R (R Z7249 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z496,Z4498,Z496,Z496⟩,⟨Z1505,Z5192,Z1505,Z1505⟩,⟨(R u113 Z2633 113),(R (R (R Z6219 u18 18) u82 82) u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3454,(R Z7813 u110 110),Z3454,Z3454⟩⟩,⟨⟨Z684,(R Z4766 u72 72),Z684,Z684⟩,⟨(R u44 Z1820 44),(R Z5438 u87 87),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6721,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3978 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1071 u86 86) u87 87),(R Z4951 u86 86),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5650 u120 120),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3125 63),(R (R Z7173 u18 18) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4276 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1344,(R Z5084 u86 86),Z1344,Z1344⟩,⟨(R u49 Z2509 49),(R (R Z5963 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R (R Z7290 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4586,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 Z1539 96),(R Z5334 u86 86),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u84 Z2689 84),Z6328,(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3519⟩,⟨⟨Z714,(R (R Z4809 u72 72) u87 87),Z714,Z714⟩,⟨(R u104 Z1856 104),(R Z5484 u87 87),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2961,(R (R Z6762 u18 18) u82 82),Z2961,Z2961⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4057 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1154 u24 24),Z4974,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,Z5704,Z2241,Z2241⟩,⟨Z3177,(R (R (R Z7198 u18 18) u82 82) u110 110),Z3177,Z3177⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4330 u87 87),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5110,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u113 Z2534 113),Z6052,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3321,(R Z7432 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u44 Z580 44),Z4702,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5362 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),Z6540,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3559⟩,⟨⟨(R u79 Z744 79),(R Z4839 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1907 102),Z5517,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z3004,(R (R Z6908 u18 18) u82 82),Z3004,Z3004⟩,Z3765⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4116,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1280,Z5000,Z1280,Z1280⟩,⟨Z2303,Z5785,Z2303,Z2303⟩,⟨Z3212,(R (R (R Z7229 u18 18) u82 82) u92 92),Z3212,Z3212⟩⟩,⟨⟨(R u65 Z450 65),Z4417,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1469,Z5155,Z1469,Z1469⟩,⟨(R u113 Z2572 113),(R (R Z6172 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3359,Z7688,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4736 u72 72) u87 87),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1786,(R Z5410 u86 86),Z1786,Z1786⟩,⟨(R u63 Z2808 63),(R Z6616 u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3594⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4894 u72 72),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u104 Z2004 104),(R Z5563 u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3037 63),Z6969,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4920,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u106 Z2113 106),Z5613,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u44 Z3090 44),(R (R (R Z7049 u18 18) u82 82) u110 110),(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨(R u65 Z232 65),Z4188,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1314 u18 18),Z5050,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5863 u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z7255 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4510,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1509,(R (R Z5317 u86 86) u87 87),Z1509,Z1509⟩,⟨Z2645,(R (R Z6227 u18 18) u82 82),Z2645,Z2645⟩,Z3460⟩,⟨⟨Z691,(R (R Z4787 u72 72) u86 86),Z691,Z691⟩,⟨(R u44 Z1827 44),(R Z5449 u87 87),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2927 49),Z6737,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3998 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1084,(R Z4958 u87 87),Z1084,Z1084⟩,⟨(R u44 Z2191 44),(R Z5669 u120 120),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3137 63),(R (R Z7178 u18 18) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z300,(R Z4294 u86 86),Z300,Z300⟩,⟨Z1356,(R Z5088 u87 87),Z1356,Z1356⟩,⟨(R u49 Z2515 49),Z5992,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),(R Z7295 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4646,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5338 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2706 49),Z6412,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3525⟩,⟨⟨(R Z721 u110 110),(R Z4816 u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1871,(R (R Z5496 u87 87) u120 120),Z1871,Z1871⟩,⟨(R Z2986 u42 42),(R Z6835 u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4062 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1239,Z4978,Z1239,Z1239⟩,⟨(R u44 Z2250 44),Z5766,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3194,(R (R (R Z7215 u18 18) u82 82) u92 92),Z3194,Z3194⟩⟩,⟨⟨Z406,(R Z4354 u87 87),Z406,Z406⟩,⟨Z1398,Z5114,Z1398,Z1398⟩,⟨(R u113 Z2538 113),Z6080,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R Z7567 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u44 Z585 44),(R Z4712 u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5380 u86 86),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2755,Z6559,Z2755,Z2755⟩,Z3572⟩,⟨⟨(R u79 Z750 79),(R Z4862 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5527,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u106 Z3008 106),(R (R Z6914 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3773⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4130 u87 87),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1286,Z5017,Z1286,Z1286⟩,⟨Z2339,Z5823,Z2339,Z2339⟩,⟨Z3221,(R (R (R Z7235 u18 18) u82 82) u92 92),Z3221,Z3221⟩⟩,⟨⟨Z460,Z4422,Z460,Z460⟩,⟨Z1479,Z5179,Z1479,Z1479⟩,⟨Z2594,(R (R (R Z6185 u18 18) u82 82) u92 92),Z2594,Z2594⟩,⟨Z3380,Z7695,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z646 79),(R Z4745 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1791,(R Z5414 u86 86),Z1791,Z1791⟩,⟨(R u63 Z2824 63),(R Z6659 u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3620⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4899 u72 72),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u104 Z2010 104),Z5575,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3050 127),(R Z6976 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3847,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4906 u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5580,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u127 Z3062 127),Z6990,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u84 Z187 84),Z4152,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1292,Z5032,Z1292,Z1292⟩,⟨Z2347,Z5833,Z2347,Z2347⟩,⟨(R Z3228 u110 110),(R (R Z7240 u18 18) u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4458 u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1491,(R Z5184 u120 120),Z1491,Z1491⟩,⟨(R u49 Z2609 49),(R (R Z6196 u18 18) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3397,(R Z7728 u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z658 79),(R Z4750 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1809,(R Z5421 u87 87),Z1809,Z1809⟩,⟨Z2860,(R Z6700 u110 110),Z2860,Z2860⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z4942 u86 86),Z1023,Z1023⟩,⟨(R u106 Z2170 106),Z5642,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3118 u108 108),(R Z7095 u92 92),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z244,(R Z4258 u86 86),Z244,Z244⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5055 u120 120),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5868,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z7264 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z506,Z4576,Z506,Z506⟩,⟨Z1520,(R (R (R Z5324 u86 86) u87 87) u120 120),Z1520,Z1520⟩,⟨(R Z2670 u20 20),Z6256,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3467⟩,⟨⟨Z697,(R (R (R Z4796 u72 72) u86 86) u120 120),Z697,Z697⟩,⟨(R u44 Z1838 44),(R Z5467 u87 87),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2946 113),(R (R (R Z6752 u18 18) u82 82) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4030 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z4964 u87 87),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2229,Z5697,Z2229,Z2229⟩,⟨(R u127 Z3154 127),(R (R Z7186 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4306 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,(R Z5098 u87 87),Z1366,Z1366⟩,⟨(R u113 Z2527 113),Z6019,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3296 127),Z7343,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4686,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),(R Z5350 u86 86),(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u113 Z2727 113),(R Z6456 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3538⟩,⟨⟨(R u15 Z732 15),(R (R Z4823 u72 72) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1894 u38 38),(R Z5502 u87 87),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u106 Z2994 106),Z6899,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4098,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1260,Z4990,Z1260,Z1260⟩,⟨(R u44 Z2261 44),Z5778,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3199,(R (R Z7221 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z434 65),Z4370,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1418 u20 20),Z5132,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2544 49),(R (R Z6104 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3333,(R (R Z7639 u92 92) u110 110),Z3333,Z3333⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4722 u120 120),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u102 Z1750 102),(R Z5396 u86 86),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2774 u38 38),Z6580,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3583⟩,⟨⟨(R u15 Z759 15),(R Z4867 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5545,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3018,Z6923,Z3018,Z3018⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z935,Z4911,Z935,Z935⟩,⟨Z2099,(R Z5584 u120 120),Z2099,Z2099⟩,⟨(R u44 Z3074 44),(R Z7032 u110 110),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u1 Z201 1),Z4172,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1300,Z5043,Z1300,Z1300⟩,⟨Z2364,Z5856,Z2364,Z2364⟩,⟨(R u63 Z3235 63),(R (R Z7246 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u106 Z489 106),Z4474,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1497 u95 95),Z5189,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2623 113),(R (R Z6204 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,Z7747,Z3420,Z3420⟩⟩,⟨⟨Z671,(R Z4758 u72 72),Z671,Z671⟩,⟨Z1815,(R (R Z5428 u87 87) u120 120),Z1815,Z1815⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6714 u18 18) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1048,(R Z4948 u86 86),Z1048,Z1048⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z5647 u120 120),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z7133 u110 110),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨Z261,(R Z4273 u86 86),Z261,Z261⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5078 u86 86),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u44 Z2467 44),(R Z5872 u120 120),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u127 Z3260 127),(R (R (R Z7287 u18 18) u82 82) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4582,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1532,(R Z5328 u86 86),Z1532,Z1532⟩,⟨(R u84 Z2683 84),Z6300,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3505⟩,⟨⟨Z708,(R (R Z4801 u72 72) u87 87),Z708,Z708⟩,⟨(R u104 Z1850 104),(R Z5471 u87 87),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2955 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4044 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1142,Z4969,Z1142,Z1142⟩,⟨(R Z2237 u108 108),Z5701,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z7191 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z354,(R Z4314 u87 87),Z354,Z354⟩,⟨Z1387,Z5105,Z1387,Z1387⟩,⟨(R u113 Z2531 113),(R (R Z6035 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R Z7411 u92 92),Z3318,Z3318⟩⟩,⟨⟨Z573,Z4694,Z573,Z573⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5359 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),Z6535,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3543⟩,⟨⟨(R u15 Z741 15),(R Z4832 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1901 102),(R (R Z5506 u87 87) u120 120),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u106 Z3001 106),(R (R (R Z6905 u18 18) u82 82) u92 92),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3762⟩⟩,⟨⟨⟨Z152,(R Z4109 u120 120),Z152,Z152⟩,⟨Z1267,Z4997,Z1267,Z1267⟩,⟨(R u44 (R Z2266 u42 42) 44),Z5782,(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,⟨Z3203,(R (R Z7226 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z446 65),Z4406,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,Z5152,Z1452,Z1452⟩,⟨(R u113 Z2568 113),(R Z6156 u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,(R (R Z7683 u92 92) u110 110),Z3352,Z3352⟩⟩,⟨⟨Z618,Z4730,Z618,Z618⟩,⟨Z1765,(R Z5407 u86 86),Z1765,Z1765⟩,⟨(R u102 Z2796 102),Z6600,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3589⟩,⟨⟨(R u15 Z765 15),(R (R Z4891 u72 72) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1990,Z5550,Z1990,Z1990⟩,⟨(R u63 Z3030 63),Z6935,(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z951 84),Z4917,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2108 u42 42),Z5594,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u44 Z3085 44),(R (R (R Z7041 u18 18) u82 82) u92 92),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z225 65),Z4182,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1309 u18 18),Z5047,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5860 u120 120),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3241 63),(R (R Z7251 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z497,Z4500,Z497,Z497⟩,⟨Z1506,(R (R Z5313 u86 86) u87 87),Z1506,Z1506⟩,⟨(R u113 Z2634 113),(R (R (R Z6220 u18 18) u82 82) u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3455,(R Z7849 u110 110),Z3455,Z3455⟩⟩,⟨⟨Z688,(R Z4767 u72 72),Z688,Z688⟩,⟨Z1821,(R Z5439 u87 87),Z1821,Z1821⟩,⟨Z2912,(R Z6727 u110 110),Z2912,Z2912⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3986 u72 72) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1072 u86 86) u87 87),(R Z4952 u87 87),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5652,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3127 63),(R (R Z7175 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4282 u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1349,(R (R Z5085 u86 86) u120 120),Z1349,Z1349⟩,⟨(R u49 Z2510 49),(R (R Z5964 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),(R (R Z7291 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4588,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 Z1542 96),(R Z5335 u86 86),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u84 Z2693 84),(R Z6336 u110 110),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3521⟩,⟨⟨Z718,(R (R Z4811 u72 72) u87 87),Z718,Z718⟩,⟨(R u104 Z1857 104),(R Z5486 u87 87),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2965,(R (R Z6763 u18 18) u82 82),Z2965,Z2965⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4058 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1235,Z4975,Z1235,Z1235⟩,⟨(R u44 Z2247 44),(R Z5705 u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3182,(R (R Z7199 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4346 u87 87),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5111,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u113 Z2535 113),Z6063,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3322,(R Z7433 u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u44 Z581 44),Z4704,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5376 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),Z6548,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3563⟩,⟨⟨(R u79 Z746 79),(R Z4845 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,(R Z5518 u120 120),Z1911,Z1911⟩,⟨(R u106 Z3005 106),(R (R Z6909 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3767⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4118,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1282,Z5001,Z1282,Z1282⟩,⟨Z2304,(R Z5786 u120 120),Z2304,Z2304⟩,⟨Z3214,(R (R (R Z7230 u18 18) u82 82) u92 92),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z452 65),Z4418,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,Z5156,Z1470,Z1470⟩,⟨(R u113 Z2573 113),(R (R Z6176 u18 18) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3372,Z7691,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z630 15),(R Z4737 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1787,(R Z5411 u86 86),Z1787,Z1787⟩,⟨(R u63 Z2811 63),Z6619,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3595⟩,⟨⟨(R u79 Z788 79),(R Z4896 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2006 104),Z5565,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3042,Z6970,Z3042,Z3042⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4937 u86 86) u87 87),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u106 Z2115 106),(R Z5614 u120 120),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u44 Z3091 44),(R (R Z7050 u18 18) u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4253 u86 86) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1320,(R Z5051 u120 120),Z1320,Z1320⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5864,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z7256 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z502,Z4512,Z502,Z502⟩,⟨Z1510,(R (R Z5319 u86 86) u87 87),Z1510,Z1510⟩,⟨Z2647,(R (R Z6228 u18 18) u82 82),Z2647,Z2647⟩,Z3462⟩,⟨⟨Z692,(R (R Z4789 u72 72) u86 86),Z692,Z692⟩,⟨Z1828,(R Z5450 u87 87),Z1828,Z1828⟩,⟨(R u49 Z2930 49),(R Z6744 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4002 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1085,(R Z4960 u87 87),Z1085,Z1085⟩,⟨(R u44 Z2192 44),Z5670,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u63 Z3140 63),(R (R Z7179 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4298 u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1357,(R Z5090 u87 87),Z1357,Z1357⟩,⟨(R u49 Z2518 49),Z5999,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),Z7296,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4676,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5339 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2707 49),Z6416,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3527⟩,⟨⟨(R Z722 u110 110),(R Z4818 u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1885,(R Z5497 u87 87),Z1885,Z1885⟩,⟨Z2987,Z6836,Z2987,Z2987⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4064 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1241,Z4979,Z1241,Z1241⟩,⟨(R u44 Z2251 44),Z5774,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3195,(R (R Z7216 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z408 1),(R Z4356 u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,Z5117,Z1404,Z1404⟩,⟨(R u113 Z2540 113),(R Z6087 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,(R Z7568 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z593,Z4714,Z593,Z593⟩,⟨(R Z1735 u38 38),(R Z5381 u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2757,Z6563,Z2757,Z2757⟩,Z3574⟩,⟨⟨(R u79 Z751 79),(R Z4863 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5528,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3009,(R (R Z6915 u18 18) u82 82),Z3009,Z3009⟩,Z3774⟩⟩,⟨⟨⟨Z176,Z4134,Z176,Z176⟩,⟨Z1287,(R Z5018 u120 120),Z1287,Z1287⟩,⟨(R Z2342 u110 110),Z5824,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3224 u110 110),(R (R (R Z7236 u18 18) u82 82) u92 92),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z470,Z4430,Z470,Z470⟩,⟨Z1480,(R Z5180 u120 120),Z1480,Z1480⟩,⟨(R u49 Z2596 49),(R (R (R Z6187 u18 18) u82 82) u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3392,(R Z7701 u110 110),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z647 79),(R Z4746 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1796,(R (R Z5415 u86 86) u120 120),Z1796,Z1796⟩,⟨(R u63 Z2826 63),(R Z6660 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3632⟩,⟨⟨Z811,(R Z4900 u72 72),Z811,Z811⟩,⟨(R u104 Z2013 104),Z5576,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3051 127),(R (R Z6978 u92 92) u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3848,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4907,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R Z5581 u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u127 Z3063 127),(R Z6997 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z189 u72 72),Z4158,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1294,(R Z5033 u120 120),Z1294,Z1294⟩,⟨Z2351,Z5834,Z2351,Z2351⟩,⟨(R Z3229 u110 110),(R (R Z7242 u18 18) u82 82),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R Z484 u42 42),Z4462,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1494 u95 95),Z5185,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2610 49),(R (R Z6199 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,(R Z7729 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4752 u72 72) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1812,(R Z5423 u87 87),Z1812,Z1812⟩,⟨Z2870,Z6703,Z2870,Z2870⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,(R Z4944 u86 86),Z1025,Z1025⟩,⟨(R u106 Z2171 106),Z5643,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3119 u92 92),(R Z7107 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z247,(R Z4259 u86 86),Z247,Z247⟩,⟨(R (R Z1336 u82 82) u92 92),Z5056,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5869 u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z7266 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z512,(R Z4577 u120 120),Z512,Z512⟩,⟨(R u96 Z1527 96),(R (R Z5325 u86 86) u87 87),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2671 u20 20),Z6263,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3498⟩,⟨⟨Z702,(R (R Z4797 u72 72) u86 86),Z702,Z702⟩,⟨(R u104 Z1845 104),(R Z5468 u87 87),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2947 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4034 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1100 u24 24),(R Z4965 u87 87),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2230,Z5698,Z2230,Z2230⟩,⟨(R u127 Z3162 127),(R (R Z7187 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4307 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1381,(R (R Z5099 u87 87) u120 120),Z1381,Z1381⟩,⟨(R u113 Z2528 113),Z6023,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7362,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z562,Z4688,Z562,Z562⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5353 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6472 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3539⟩,⟨⟨(R u15 Z734 15),(R Z4824 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1896 u38 38),(R (R Z5503 u87 87) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2995,(R (R Z6901 u18 18) u82 82),Z2995,Z2995⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4100,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1262,Z4992,Z1262,Z1262⟩,⟨(R u44 Z2262 44),Z5779,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3200,(R (R (R Z7223 u18 18) u82 82) u110 110),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z437 65),Z4374,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1419 u20 20) u32 32),Z5134,(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨(R u49 Z2546 49),Z6131,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3335,(R Z7640 u92 92),Z3335,Z3335⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4724 u120 120),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u106 Z1753 106),(R Z5404 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2776 u38 38),(R Z6588 u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3585⟩,⟨⟨(R u15 Z760 15),(R Z4879 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5546,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u63 Z3019 63),Z6930,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z938 u20 20),Z4913,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2104 u42 42),(R Z5585 u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u44 Z3079 44),Z7036,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u1 Z211 1),Z4174,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1301,(R Z5044 u120 120),Z1301,Z1301⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5857 u120 120),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3237 63),(R (R Z7247 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4482,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1499 u95 95),(R Z5190 u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2624 113),(R (R Z6211 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3451,(R Z7764 u110 110),Z3451,Z3451⟩⟩,⟨⟨Z678,(R Z4763 u72 72),Z678,Z678⟩,⟨Z1817,(R Z5429 u87 87),Z1817,Z1817⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6719 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3647⟩⟩,⟨⟨⟨Z35,(R Z3911 u86 86),Z35,Z35⟩,⟨Z1049,(R (R Z4949 u86 86) u120 120),Z1049,Z1049⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z5648,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z7148 u110 110),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4274 u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1341,(R Z5082 u86 86),Z1341,Z1341⟩,⟨(R Z2478 u40 40),Z5914,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R (R Z7288 u18 18) u82 82) u110 110),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4584,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1533,(R Z5330 u86 86),Z1533,Z1533⟩,⟨Z2687,Z6312,Z2687,Z2687⟩,Z3506⟩,⟨⟨Z709,(R (R Z4803 u72 72) u87 87),Z709,Z709⟩,⟨(R u104 Z1851 104),(R Z5472 u87 87),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2956 113),(R (R (R Z6760 u18 18) u82 82) u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4046 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1151 u24 24),Z4971,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2238 u108 108),(R Z5702 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),(R (R Z7192 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z364,(R Z4318 u87 87),Z364,Z364⟩,⟨(R (R Z1388 u92 92) u95 95),Z5107,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2532 113),(R (R Z6036 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3319,Z7412,Z3319,Z3319⟩⟩,⟨⟨(R u44 Z574 44),Z4696,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5360 u86 86) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2739 113),Z6536,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3553⟩,⟨⟨(R u79 Z742 79),(R Z4834 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1905 102),(R (R Z5507 u87 87) u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3002,(R (R Z6906 u18 18) u82 82),Z3002,Z3002⟩,Z3763⟩⟩,⟨⟨⟨Z154,(R Z4110 u120 120),Z154,Z154⟩,⟨Z1268,Z4998,Z1268,Z1268⟩,⟨Z2295,(R Z5783 u120 120),Z2295,Z2295⟩,⟨Z3208,(R (R (R Z7227 u18 18) u82 82) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z447 65),Z4408,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1465,Z5153,Z1465,Z1465⟩,⟨(R u113 Z2569 113),Z6163,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3353,(R Z7685 u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z619 15),(R Z4733 u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1783,(R Z5408 u86 86),Z1783,Z1783⟩,⟨(R (R Z2801 u86 86) u120 120),Z6607,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3591⟩,⟨⟨(R u15 Z767 15),(R Z4892 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2001 u40 40),Z5561,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3031 63),(R Z6959 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z952 84),(R Z4918 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u106 Z2110 106),Z5597,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3086,(R (R Z7042 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z226 65),Z4184,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1310 u18 18),(R Z5048 u120 120),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2401,(R Z5861 u120 120),Z2401,Z2401⟩,⟨(R u63 Z3244 63),(R (R (R Z7253 u18 18) u82 82) u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4502 u120 120),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1507,(R (R Z5314 u86 86) u87 87),Z1507,Z1507⟩,⟨(R u113 Z2635 113),(R (R Z6223 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,(R Z7851 u110 110),Z3456,Z3456⟩⟩,⟨⟨Z689,(R (R (R Z4784 u72 72) u86 86) u87 87),Z689,Z689⟩,⟨Z1822,(R (R Z5440 u87 87) u120 120),Z1822,Z1822⟩,⟨(R u49 Z2920 49),Z6728,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3990 u72 72) u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1074 u86 86),(R Z4953 u87 87),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z5666,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u63 Z3128 63),(R (R (R Z7176 u18 18) u82 82) u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4290 u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1350,(R Z5086 u86 86),Z1350,Z1350⟩,⟨(R u49 Z2511 49),(R Z5984 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),(R (R Z7292 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4634,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1551 u86 86),(R Z5336 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2694 u120 120),Z6344,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3522⟩,⟨⟨(R Z719 u110 110),(R Z4813 u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u104 Z1863 104),(R Z5487 u87 87),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2976,(R Z6806 u92 92),Z2976,Z2976⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4059 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1236,(R Z4976 u120 120),Z1236,Z1236⟩,⟨(R u44 Z2248 44),Z5707,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3185,(R (R Z7200 u18 18) u82 82),Z3185,Z3185⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4348 u87 87),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1393 u95 95),(R Z5112 u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2536 113),Z6064,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3323,(R Z7440 u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u44 Z583 44),Z4708,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1712,(R Z5378 u86 86),Z1712,Z1712⟩,⟨Z2750,(R Z6555 u110 110),Z2750,Z2750⟩,Z3564⟩,⟨⟨(R u79 Z747 79),(R Z4847 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,Z5522,Z1923,Z1923⟩,⟨Z3006,(R (R Z6911 u18 18) u82 82),Z3006,Z3006⟩,Z3769⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4120,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1283,Z5015,Z1283,Z1283⟩,⟨Z2318,(R Z5787 u120 120),Z2318,Z2318⟩,⟨Z3216,(R (R (R Z7232 u18 18) u82 82) u92 92),Z3216,Z3216⟩⟩,⟨⟨Z455,Z4419,Z455,Z455⟩,⟨Z1471,Z5168,Z1471,Z1471⟩,⟨(R u113 Z2575 113),(R (R Z6181 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,(R Z7693 u110 110),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z634 15),(R Z4738 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1788,(R (R Z5412 u86 86) u120 120),Z1788,Z1788⟩,⟨(R u63 Z2814 63),Z6623,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3596⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4897 u72 72),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u104 Z2007 104),Z5573,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3045 127),(R Z6971 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1006 84),(R Z4938 u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u106 Z2116 106),Z5628,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3093,(R (R Z7051 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4254 u86 86) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1321,Z5052,Z1321,Z1321⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5865,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z7257 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4566,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1517,(R (R Z5321 u86 86) u87 87),Z1517,Z1517⟩,⟨Z2652,(R (R Z6231 u18 18) u82 82),Z2652,Z2652⟩,Z3463⟩,⟨⟨Z693,(R (R Z4793 u72 72) u86 86),Z693,Z693⟩,⟨(R u44 Z1832 44),(R (R Z5451 u87 87) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2932 49),(R (R Z6748 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4010 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1086,(R Z4961 u87 87),Z1086,Z1086⟩,⟨(R u44 Z2197 44),Z5671,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3151 127),(R (R Z7180 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4300 u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1361,(R Z5092 u87 87),Z1361,Z1361⟩,⟨(R u49 Z2524 49),Z6000,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),Z7298,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4678,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5346 u86 86),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2713 49),Z6428,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3528⟩,⟨⟨(R Z723 u110 110),(R Z4820 u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1886,(R Z5498 u87 87),Z1886,Z1886⟩,⟨(R Z2989 u42 42),(R (R Z6884 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4070,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1248,Z4981,Z1248,Z1248⟩,⟨(R u44 Z2252 44),Z5775,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3196,(R (R Z7217 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4358 u87 87) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1410,Z5123,Z1410,Z1410⟩,⟨Z2541,Z6095,Z2541,Z2541⟩,⟨Z3327,(R (R Z7574 u92 92) u110 110),Z3327,Z3327⟩⟩,⟨⟨Z602,Z4716,Z602,Z602⟩,⟨(R Z1736 u42 42),(R Z5393 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2764,Z6568,Z2764,Z2764⟩,Z3575⟩,⟨⟨(R u79 Z753 79),(R Z4864 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1960 102),(R Z5529 u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u106 Z3010 106),(R (R Z6916 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3793⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4138,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1288,Z5019,Z1288,Z1288⟩,⟨(R Z2343 u110 110),Z5826,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3225,(R (R (R Z7237 u18 18) u82 82) u92 92),Z3225,Z3225⟩⟩,⟨⟨Z471,Z4446,Z471,Z471⟩,⟨Z1481,Z5181,Z1481,Z1481⟩,⟨(R u49 Z2597 49),(R (R (R Z6188 u18 18) u82 82) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3393,(R Z7708 u110 110),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z648 79),(R Z4747 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1799,(R (R Z5416 u86 86) u120 120),Z1799,Z1799⟩,⟨(R u127 Z2846 127),Z6667,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4901 u72 72) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2029,Z5577,Z2029,Z2029⟩,⟨(R u127 Z3056 127),(R Z6979 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4908,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2083,Z5582,Z2083,Z2083⟩,⟨Z3068,Z6998,Z3068,Z3068⟩⟩,⟨⟨Z194,Z4168,Z194,Z194⟩,⟨Z1295,Z5034,Z1295,Z1295⟩,⟨Z2352,Z5853,Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R (R (R Z7244 u18 18) u82 82) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4466,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1495 u95 95),(R Z5187 u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2621 113),(R (R Z6200 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3412,Z7731,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4753 u72 72) u87 87),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1813,(R Z5426 u87 87),Z1813,Z1813⟩,⟨(R Z2880 u40 40),Z6712,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R Z4946 u86 86),Z1038,Z1038⟩,⟨(R u106 Z2172 106),Z5645,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z7114 u92 92) u110 110),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z249,(R Z4262 u86 86),Z249,Z249⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z5073 u86 86) u87 87),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2454,(R Z5870 u120 120),Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R (R Z7269 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4578 u120 120),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u96 Z1529 96),(R (R Z5326 u86 86) u87 87),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2681,(R Z6280 u110 110),Z2681,Z2681⟩,Z3500⟩,⟨⟨Z703,(R (R Z4798 u72 72) u86 86),Z703,Z703⟩,⟨Z1847,(R Z5469 u87 87),Z1847,Z1847⟩,⟨(R u113 Z2952 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3697⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4038 u72 72) u120 120),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1102 u18 18) u24 24),Z4966,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2235,(R Z5699 u120 120),Z2235,Z2235⟩,⟨(R u127 Z3163 127),(R (R Z7189 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4308 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1382,(R Z5100 u87 87),Z1382,Z1382⟩,⟨(R u113 Z2529 113),Z6028,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7364,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z565,Z4690,Z565,Z565⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5357 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6487 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3540⟩,⟨⟨(R u15 Z738 15),(R Z4825 u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u102 Z1899 102),(R Z5504 u87 87),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u106 Z2997 106),(R (R Z6902 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3759⟩⟩,⟨⟨⟨Z139,Z4104,Z139,Z139⟩,⟨Z1264,Z4994,Z1264,Z1264⟩,⟨(R u44 (R Z2263 u42 42) 44),(R Z5780 u120 120),(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z3201,(R (R Z7224 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z440 65),Z4400,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1420 u20 20) u32 32),Z5136,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u49 Z2547 49),Z6136,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3341,(R Z7641 u92 92),Z3341,Z3341⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4726 u120 120),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5405 u86 86) u120 120),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R Z2778 u38 38),Z6591,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3586⟩,⟨⟨(R u15 Z762 15),(R Z4881 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,Z5547,Z1977,Z1977⟩,⟨(R u63 Z3024 63),Z6933,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z940 u20 20),Z4915,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2105 u42 42),Z5586,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3080,(R (R Z7038 u18 18) u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z213 1),Z4176,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1304,Z5045,Z1304,Z1304⟩,⟨(R (R Z2370 u38 38) u42 42),Z5858,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3238 63),(R (R Z7248 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4492,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1500,(R Z5191 u120 120),Z1500,Z1500⟩,⟨(R u113 Z2632 113),(R (R Z6212 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,Z7768,Z3452,Z3452⟩⟩,⟨⟨Z680,(R Z4764 u72 72),Z680,Z680⟩,⟨Z1818,(R Z5430 u87 87),Z1818,Z1818⟩,⟨(R (R Z2884 u24 24) u40 40),Z6720,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3974 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z4950 u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z5649,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨Z3124,(R Z7168 u110 110),Z3124,Z3124⟩⟩,⟨⟨(R Z270 u38 38),(R Z4275 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1343,(R Z5083 u86 86),Z1343,Z1343⟩,⟨(R (R Z2503 u108 108) u110 110),Z5960,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3264,(R (R (R Z7289 u18 18) u82 82) u110 110),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z524 15),Z4585,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u96 Z1538 96),(R Z5332 u86 86),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u84 Z2688 84),Z6320,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3517⟩,⟨⟨Z711,(R (R Z4807 u72 72) u87 87),Z711,Z711⟩,⟨Z1854,(R Z5483 u87 87),Z1854,Z1854⟩,⟨(R u113 Z2958 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4050,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1153 u24 24),Z4973,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2240 u108 108),Z5703,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3175,(R (R Z7193 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R Z374 u24 24),(R Z4322 u87 87),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5109,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u113 Z2533 113),Z6043,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,(R Z7419 u110 110),Z3320,Z3320⟩⟩,⟨⟨Z579,(R Z4698 u120 120),Z579,Z579⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5361 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),Z6539,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3557⟩,⟨⟨(R u79 Z743 79),(R Z4836 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1906 102),(R Z5508 u87 87),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u106 Z3003 106),(R (R Z6907 u18 18) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3764⟩⟩,⟨⟨⟨Z159,(R Z4111 u120 120),Z159,Z159⟩,⟨Z1273,(R Z4999 u120 120),Z1273,Z1273⟩,⟨Z2300,Z5784,Z2300,Z2300⟩,⟨Z3210,(R (R (R Z7228 u18 18) u82 82) u92 92),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z449 65),(R Z4410 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1468,(R Z5154 u120 120),Z1468,Z1468⟩,⟨(R u113 Z2570 113),Z6168,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3357,(R Z7687 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4735 u72 72) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1785,(R (R Z5409 u86 86) u120 120),Z1785,Z1785⟩,⟨Z2806,(R Z6615 u110 110),Z2806,Z2806⟩,Z3593⟩,⟨⟨(R u79 Z785 79),(R Z4893 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2002 u40 40),Z5562,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3036 63),Z6960,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u87 87),Z4919,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u106 Z2112 106),Z5611,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u44 Z3087 44),(R (R Z7043 u18 18) u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z227 65),Z4186,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1311,Z5049,Z1311,Z1311⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5862,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z7254 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4506,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1508,(R (R Z5315 u86 86) u87 87),Z1508,Z1508⟩,⟨(R u113 Z2636 113),(R (R Z6224 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3458,Z7852,Z3458,Z3458⟩⟩,⟨⟨Z690,(R (R Z4785 u72 72) u86 86),Z690,Z690⟩,⟨(R u44 Z1826 44),(R Z5441 u87 87),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2921 49),(R (R Z6731 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3994 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1075 u87 87),(R Z4954 u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2189,Z5668,Z2189,Z2189⟩,⟨(R u63 Z3136 63),(R (R Z7177 u18 18) u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4292 u86 86),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1355,(R Z5087 u86 86),Z1355,Z1355⟩,⟨(R u49 Z2514 49),Z5991,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),Z7294,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4638 u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5337 u86 86) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,Z6411,Z2700,Z2700⟩,Z3524⟩,⟨⟨(R Z720 u110 110),(R Z4814 u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1868 u108 108),(R Z5495 u87 87),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2978,Z6829,Z2978,Z2978⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4060 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1238,Z4977,Z1238,Z1238⟩,⟨(R u44 Z2249 44),Z5763,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3188,(R (R Z7201 u18 18) u82 82),Z3188,Z3188⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4350 u87 87),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1397,Z5113,Z1397,Z1397⟩,⟨(R u113 Z2537 113),Z6071,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,Z7442,Z3324,Z3324⟩⟩,⟨⟨(R u44 Z584 44),(R Z4710 u120 120),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5379 u86 86) u120 120),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2753,(R Z6556 u110 110),Z2753,Z2753⟩,Z3566⟩,⟨⟨(R u79 Z748 79),(R Z4848 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5524,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u106 Z3007 106),(R (R (R Z6913 u18 18) u82 82) u110 110),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3771⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4126 u86 86),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1285,Z5016,Z1285,Z1285⟩,⟨Z2319,Z5788,Z2319,Z2319⟩,⟨Z3218,(R (R (R (R Z7234 u18 18) u82 82) u92 92) u110 110),Z3218,Z3218⟩⟩,⟨⟨Z459,Z4420,Z459,Z459⟩,⟨Z1478,Z5170,Z1478,Z1478⟩,⟨(R Z2593 u82 82),(R (R Z6184 u18 18) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3378,Z7694,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z645 79),(R Z4739 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1789,(R Z5413 u86 86),Z1789,Z1789⟩,⟨(R u63 Z2815 63),Z6628,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3613⟩,⟨⟨(R u79 Z791 79),(R (R Z4898 u72 72) u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2009 104),(R Z5574 u120 120),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3049 127),(R Z6973 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4939 u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u106 Z2119 106),Z5639,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3099,(R (R Z7052 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4255 u86 86) u87 87),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1324,Z5053,Z1324,Z1324⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5866 u120 120),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),(R (R Z7262 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4568,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1518,(R (R Z5322 u86 86) u87 87),Z1518,Z1518⟩,⟨Z2658,(R (R Z6232 u18 18) u82 82),Z2658,Z2658⟩,Z3464⟩,⟨⟨Z694,(R (R Z4794 u72 72) u86 86),Z694,Z694⟩,⟨(R u44 Z1833 44),(R Z5452 u87 87),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2940 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4018 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1096,(R Z4962 u87 87),Z1096,Z1096⟩,⟨(R u44 Z2198 44),Z5683,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3152 127),(R (R Z7182 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4302 u86 86) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1362,(R Z5096 u87 87),Z1362,Z1362⟩,⟨(R u113 Z2525 113),Z6008,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),(R Z7320 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4680,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5348 u86 86),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2718 49),Z6444,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3531⟩,⟨⟨(R u15 Z728 15),(R Z4821 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1892 u38 38),(R Z5499 u87 87),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2990 u42 42),(R Z6889 u92 92),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4074,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,Z4987,Z1254,Z1254⟩,⟨(R u44 Z2259 44),(R Z5776 u120 120),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3197,(R (R Z7218 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z415 1),(R Z4362 u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1415 u20 20) u32 32),Z5125,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u49 Z2542 49),Z6100,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,(R Z7575 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R Z612 u92 92),Z4718,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5394 u86 86) u120 120),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2766,Z6571,Z2766,Z2766⟩,Z3579⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4865 u72 72) u120 120),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5530,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u106 Z3011 106),(R Z6920 u92 92),(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z3794⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4142,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1289,Z5020,Z1289,Z1289⟩,⟨(R Z2344 u110 110),Z5828,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3226 u110 110),(R (R Z7238 u18 18) u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R Z481 u42 42),Z4448,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1482,Z5182,Z1482,Z1482⟩,⟨(R u49 Z2598 49),(R (R Z6192 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3394,(R Z7719 u110 110),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4748 u72 72) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1800,(R Z5417 u86 86),Z1800,Z1800⟩,⟨(R u127 Z2849 127),Z6672,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4903 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5578 u120 120),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z3057 127),(R Z6981 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30770 ok30770)
