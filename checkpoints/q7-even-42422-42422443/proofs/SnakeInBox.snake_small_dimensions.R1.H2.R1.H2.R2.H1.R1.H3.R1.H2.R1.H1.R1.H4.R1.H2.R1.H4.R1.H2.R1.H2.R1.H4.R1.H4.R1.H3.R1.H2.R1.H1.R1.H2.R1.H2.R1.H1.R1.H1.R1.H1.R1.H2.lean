import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s27422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 981897974504865832) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388905489) (lf 122607894986800) (lf 44535388905489) (lf 44535388905489)) (node (lf 16309182643) (lf 13959299108) (lf 16309182643) (lf 16309182643))) (node (node (lf 79174032212100) (lf 589891) (lf 79174032212100) (lf 79174032212100)) (node (lf 11289920815357025861650) (lf 954868679756546112) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108007568553951382) (lf 945864786217418822) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 936856480001851440) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 5100601368) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998013082) (lf 1117012562409111628) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 778319) (lf 7231790284410349322248) (lf 778319) (lf 778319)) (node (lf 1157563659344150720) (lf 13288128572) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 270363) (lf 927827290380369948) (lf 270363) (lf 270363)) (node (lf 57729259987013) (lf 860280997248581652) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 882786895388770324) (lf 15638257831) (lf 15638257831)) (lf 3375425))) (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 57728185999397) (lf 100067235512366) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438002440724053245970) (lf 127556167467056) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980582645) (lf 11140464678) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624369291) (lf 14227767331) (lf 13624369291) (lf 13624369291)) (node (lf 134152768077972) (lf 117660629778496) (lf 134152768077972) (lf 134152768077972)) (node (lf 9224371956933029675210) (lf 14966931530) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 13959299120) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237015) (lf 105557948629016) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 8265123246295321624660) (lf 1564847) (lf 1564847)) (node (lf 9445746397716005126304) (lf 7674593206973476683784) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277077) (lf 111063828348996) (lf 3277077) (lf 3277077))) (node (node (lf 1564827) (lf 113260167282716) (lf 1564827) (lf 1564827)) (node (lf 99739700883462732043010058) (lf 6375735332) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080093924) (lf 9002947938064399990804) (lf 136355080093924) (lf 136355080093924)) (lf 3260743))) (node (node (node (lf 1220741) (lf 113260637044760) (lf 1220741) (lf 1220741)) (node (lf 15772115115) (lf 864791189114060854) (lf 15772115115) (lf 15772115115)) (node (lf 51132995625029) (lf 1062972119552196658) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 8707800042780114944038) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892722831) (lf 9664004112) (lf 13892722831) (lf 13892722831)) (node (lf 7010591510958326464662) (lf 1117005965339246664) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555767885) (lf 14094426194) (lf 53332555767885) (lf 53332555767885)) (node (lf 1056863) (lf 882806686598266936) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345598984) (lf 622616) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 680003) (lf 14965792804) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 7674674271766769500168) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 129755660517446) (lf 3522847) (lf 3522847))) (node (node (lf 6509830161) (lf 100060658843688) (lf 6509830161) (lf 6509830161)) (node (lf 59929625469003) (lf 778276) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250187) (lf 4026925092) (lf 16846250187) (lf 16846250187)) (lf 3195219))) (node (node (node (lf 11208351879) (lf 1008908582051905594) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260750) (lf 864793388137316410) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007206597) (lf 891820484734795844) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303956283577) (lf 909828284765110320) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 114908697059465) (lf 8043744265628499492880) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953526455) (lf 954876376337989708) (lf 12953526455) (lf 12953526455)) (node (lf 121510733455517) (lf 15570108511) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958111) (lf 8117504242315940200504) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 1008892084880736284) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 882780300131205128) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564517) (lf 7674737322161552801800) (lf 7852564517) (lf 7852564517)) (node (lf 3162419) (lf 129756331606096) (lf 3162419) (lf 3162419))) (node (node (lf 1315073083908046852) (lf 1008911876090232872) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 131405532717255) (lf 93464864096298) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 120952453562404) (lf 16040911023) (lf 16040911023)) (lf 3293533)))) (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 22542605918217) (lf 1008922871206674472) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396644407632502259728) (lf 108864469516336) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 68727597867093) (lf 14093533220) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9664798852) (lf 116559171977292) (lf 9664798852) (lf 9664798852)) (node (lf 12550824083) (lf 1135012667535720512) (lf 12550824083) (lf 12550824083)) (node (lf 51133398278219) (lf 14966898758) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 1062957271447273520) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220629) (lf 327704) (lf 1220629) (lf 1220629)) (node (lf 68723570860061) (lf 16643981388) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 74770012209160) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 1062960569982206012) (lf 3252619) (lf 3252619))) (node (node (lf 221207) (lf 1008892084880998428) (lf 221207) (lf 221207)) (node (lf 57729259986953) (lf 891817739512496148) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 9932505108) (lf 16577781927) (lf 16577781927)) (lf 3506497))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 95662612480046) (lf 57727649128457) (lf 57727649128457)) (node (lf 118211795902611) (lf 122607492366386) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980549861) (lf 801731997163995174) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187973) (lf 1117015863829921888) (lf 1187973) (lf 1187973)) (node (lf 31339772796967) (lf 113254932774984) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 1062972121162809418) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 1098992666072973360) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5838921751) (lf 1116998268757737496) (lf 5838921751) (lf 5838921751)) (node (lf 96718788228421268288241712) (lf 138552693194836) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942183) (lf 828737101985349640) (lf 942183) (lf 942183)) (node (lf 3408153) (lf 8707800059272789360708) (lf 3408153) (lf 3408153))) (node (node (lf 1564815) (lf 117658213859356) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 105015708942372) (lf 129207314800843) (lf 129207314800843)) (node (lf 16644907236) (lf 129752305074196) (lf 16644907236) (lf 16644907236)) (lf 3162443))) (node (node (node (lf 1006706695) (lf 1008895937198424092) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 100060658991158) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 945860937456959544) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 11408900138) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 100065222246416) (lf 13892706439) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 1008922871206674504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555702301) (lf 990907373118521426) (lf 53332555702301) (lf 53332555702301)) (node (lf 115457138689183988937637950) (lf 7305793459875714990136) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107144219) (lf 1008919572671741976) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 1564767) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 936823494652952584) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 8707800062571324244042) (lf 3260709) (lf 3260709))) (node (node (lf 15100813469) (lf 102259413696552) (lf 15100813469) (lf 15100813469)) (node (lf 59929625468997) (lf 122610311200804) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941613) (lf 393252) (lf 1941613) (lf 1941613)) (lf 3342675))) (node (node (node (lf 13356032135) (lf 107215269199936) (lf 13356032135) (lf 13356032135)) (node (lf 26941189333009) (lf 954865381221662778) (lf 26941189333009) (lf 26941189333009)) (node (lf 1098999269653364932) (lf 1004417079266902084) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445854497302812360888) (lf 1044936275599491120) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 114909770817673) (lf 9150566924451595370512) (lf 114909770817673) (lf 114909770817673)) (node (lf 136352328261814) (lf 963886874261880908) (lf 136352328261814) (lf 136352328261814)) (node (lf 139103322218653) (lf 15839518828) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067577) (lf 115461069619256) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280084) (lf 95667980976156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98530627489893313900199942) (lf 945860934235734024) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241477) (lf 8560199052099731406856) (lf 15638241477) (lf 15638241477)) (node (lf 3326259) (lf 127557442535506) (lf 3326259) (lf 3326259))) (node (node (lf 1315106069256880132) (lf 5100863528) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092566125297862) (lf 891817740988891178) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679251) (lf 936856480001851428) (lf 7852679251) (lf 7852679251)) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3342709) (lf 1106053) (lf 1106053)) (node (lf 57727649128487) (lf 14362001448) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027440272) (lf 114362027737136) (lf 14027440272) (lf 14027440272)) (node (lf 13724936103172250566740) (lf 1044956066809085988) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5033517067) (lf 1335372) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 1008911876090331200) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 1098987173548294214) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 990900775847247920) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981044251920580612) (lf 864791188308672536) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564735) (lf 116562057658446) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095471648) (lf 909801896485879816) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3350935) (lf 14764703804) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 954848888547278876) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729796874249) (lf 945837291984273428) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500754985) (lf 9932603412) (lf 66527500754985) (lf 66527500754985)) (lf 3195205))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 10994520702000933650442) (lf 116559910174766) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133605361377491) (lf 1004413779524010034) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 7453367402570055188518) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 79169937670160) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 123151745384520) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 13960208464) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131228) (lf 15838576688) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429642887) (lf 117653516124184) (lf 14429642887) (lf 14429642887)) (node (lf 106115624272032) (lf 136353804124246) (lf 106115624272032) (lf 106115624272032)) (node (lf 1925349) (lf 9127198728) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 129755526299716) (lf 3375389) (lf 3375389))) (node (node (lf 2214830105) (lf 123155772080156) (lf 2214830105) (lf 2214830105)) (node (lf 1053955576127045770) (lf 111063492804644) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960491) (lf 882796790993436708) (lf 7449960491) (lf 7449960491)) (lf 3359055))) (node (node (node (lf 2617368583) (lf 1597480) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810471) (lf 12214435894) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672045589) (lf 14966784056) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515448) (lf 936842186350624810) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 44533509398537) (lf 981863889644355600) (lf 44533509398537) (lf 44533509398537)) (node (lf 66524816023607) (lf 14362001480) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 1062964968028889170) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105567) (lf 8560172056890246201400) (lf 2105567) (lf 2105567))) (node (node (lf 12550643867) (lf 15033171992) (lf 12550643867) (lf 12550643867)) (node (lf 97926681115943860034904130) (lf 105012487553032) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 1062924286098374664) (lf 7315726437) (lf 7315726437)) (node (lf 3260711) (lf 120959835799626) (lf 3260711) (lf 3260711))) (node (node (lf 1008911880453062800) (lf 1008908577555300392) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535523139655) (lf 129757338239012) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484331) (lf 11945787428) (lf 16980484331) (lf 16980484331)) (lf 3490135))) (node (node (node (lf 40133852274697) (lf 13087801408) (lf 40133852274697) (lf 40133852274697)) (node (lf 1369121227842846736) (lf 116560715481146) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1761367) (lf 13154115652) (lf 1761367) (lf 1761367)) (node (lf 1153058410180968632) (lf 108856349261872) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5570207763) (lf 864776894657298456) (lf 5570207763) (lf 5570207763)) (node (lf 67623924949035) (lf 1135023662652096588) (lf 67623924949035) (lf 67623924949035)) (node (lf 9298167940976811344028) (lf 1062970471157170268) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658034753) (lf 134152767569976) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361557) (lf 7822257242551085383708) (lf 10537361557) (lf 10537361557)) (node (lf 127008023109831) (lf 14966390792) (lf 127008023109831) (lf 127008023109831)) (node (lf 1099008067021611204) (lf 8560226073697495678984) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522871) (lf 129757136912476) (lf 3522871) (lf 3522871))) (node (node (lf 88859811084653856798556166) (lf 136347495497768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 945849386612178986) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 1062957271447273508) (lf 16577896691) (lf 16577896691)) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 31339370061861) (lf 1135030259721961512) (lf 31339370061861) (lf 31339370061861)) (node (lf 1728595) (lf 1564720) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 828753594659766310) (lf 16980549875) (lf 16980549875))) (node (node (lf 1663115) (lf 1008919579315667022) (lf 1663115) (lf 1663115)) (node (lf 16443187349) (lf 113262583201856) (lf 16443187349) (lf 16443187349)) (node (lf 138003542139035) (lf 945866978798223434) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329366077) (lf 990902974870536240) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537312389) (lf 1116992771199516696) (lf 10537312389) (lf 10537312389)) (node (lf 516143) (lf 123159127523406) (lf 516143) (lf 516143)) (node (lf 141302345474209) (lf 1044909887320260616) (lf 141302345474209) (lf 141302345474209)) (node (lf 3293449) (lf 7674737355146901635140) (lf 3293449) (lf 3293449))) (node (node (lf 1564833) (lf 10469605404) (lf 1564833) (lf 1564833)) (node (lf 58829174317131) (lf 1044940126843371540) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282128667113555558440) (lf 7674755343157132083220) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 954870333050617872) (lf 4630814725) (lf 4630814725)) (node (lf 12550791339) (lf 138550143057966) (lf 12550791339) (lf 12550791339)) (node (lf 8929188018558074372242) (lf 12819251250) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130803) (lf 8560199068592405823526) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301985295) (lf 7084252365015470014480) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 954876376337989704) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398294557) (lf 1044949475577888848) (lf 51133398294557) (lf 51133398294557)) (node (lf 1139548161054703836) (lf 1062977062656868400) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 84626873552489231146975240) (lf 113254932774936) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1153027620231119008) (lf 136354072559706) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925351) (lf 97865662087176) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 9003074065242245660740) (lf 3522845) (lf 3522845))) (node (node (lf 2214797329) (lf 864786790262095912) (lf 2214797329) (lf 2214797329)) (node (lf 51132727140427) (lf 115461539381284) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906726091) (lf 1044926379994693668) (lf 15906726091) (lf 15906726091)) (lf 3211601))) (node (node (node (lf 9597689991) (lf 13087653934) (lf 9597689991) (lf 9597689991)) (node (lf 96218744414351) (lf 136351656640566) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330785941) (lf 114355585286204) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775554793) (lf 11945787440) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 82209907429036952849072136) (lf 8265069165716397735952) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 35737953443865) (lf 15033172040) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709890978005) (lf 14765514844) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056415) (lf 8560181064089500958776) (lf 2056415) (lf 2056415))) (node (node (lf 12550627467) (lf 864776894657396764) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115943859833552900) (lf 860285394489851912) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 7674728314962298044424) (lf 7852630117) (lf 7852630117)) (node (lf 3244331) (lf 8707809073069113884752) (lf 3244331) (lf 3244331))) (node (node (lf 417827) (lf 105558217064488) (lf 417827) (lf 417827)) (node (lf 131405666967755) (lf 945847187588923430) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449731119) (lf 1044936275599491108) (lf 7449731119) (lf 7449731119)) (lf 3490139))) (node (node (node (lf 79791760605864921497911300) (lf 123156241842248) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 63225878437907) (lf 136351925076026) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116164807) (lf 1044942872669577284) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 127550328635440) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 1134992876326060056) (lf 12013707411) (lf 12013707411)) (node (lf 138001260044443) (lf 1117010363385823308) (lf 138001260044443) (lf 138001260044443)) (node (lf 1826911) (lf 1062977062656868447) (lf 1826911) (lf 1826911)) (node (lf 17249050817) (lf 13153894460) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506840682645) (lf 7822284264148849655836) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035941177349128326) (lf 1044909887320743944) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6912794663) (lf 129751499767816) (lf 6912794663) (lf 6912794663)) (lf 3522875)) (node (node (lf 127005875298439) (lf 622632) (lf 127005875298439) (lf 127005875298439)) (node (lf 53331750412361) (lf 14966669354) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880275) (lf 13556596772) (lf 16577880275) (lf 16577880275)) (lf 3342691))))) (node (node (node (node (node (lf 90117) (lf 3178861) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 13825065000) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750395921) (lf 6375833648) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 990906273405468708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79174032212100) (lf 1597512) (lf 79174032212100) (lf 79174032212100)) (node (lf 12550856883) (lf 963875879145504832) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568553853078) (lf 1004418178912763974) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599003) (lf 13153894448) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161240211) (lf 113254932480024) (lf 14161240211) (lf 14161240211)) (node (lf 9224227823600260169882) (lf 1135026961187029068) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 81372987424776) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 936859778536783932) (lf 3162371) (lf 3162371))) (node (node (lf 270359) (lf 954848888547246108) (lf 270359) (lf 270359)) (node (lf 40136939708425) (lf 105013292957716) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 9932406804) (lf 16040911047) (lf 16040911047)) (lf 3408193))) (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 102266258800686) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438020455122562727954) (lf 127550328922160) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905641205973) (lf 990883183661023270) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13624500363) (lf 1008926174237950042) (lf 13624500363) (lf 13624500363)) (node (lf 16376021140) (lf 123158187999296) (lf 16376021140) (lf 16376021140)) (node (lf 8191345281055680184474) (lf 990902975072010314) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245805) (lf 990906273405468720) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1677910023) (lf 105558217064472) (lf 1677910023) (lf 1677910023)) (node (lf 1581121) (lf 119860995244116) (lf 1581121) (lf 1581121)) (node (lf 1153045214564843680) (lf 91268592222216) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293461) (lf 114362363281476) (lf 3293461) (lf 3293461))) (node (node (lf 1826971) (lf 8265096193911231774748) (lf 1826971) (lf 1826971)) (node (lf 99740291179273090748661770) (lf 14965669924) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638249700) (lf 115458653700116) (lf 15638249700) (lf 15638249700)) (lf 3293511))) (node (node (node (lf 1613957) (lf 89620667236380) (lf 1613957) (lf 1613957)) (node (lf 8633913991695749628042) (lf 7822284278442500816950) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 882810542673657912) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 127554489745446) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222795) (lf 1134986279256391696) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 1135020364117164104) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057749) (lf 14093639762) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007735) (lf 909828284765143096) (lf 1007735) (lf 1007735))) (node (node (lf 10330428900450345582600) (lf 136347495530520) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1614019) (lf 14965792816) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 101164197019656) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 7748569370736682729546) (lf 3178789) (lf 3178789))) (node (node (lf 6510092321) (lf 12214255656) (lf 6510092321) (lf 6510092321)) (node (lf 51132727140421) (lf 1826852) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846250155) (lf 107756703318052) (lf 16846250155) (lf 16846250155)) (lf 3227987))) (node (node (node (lf 13355835527) (lf 12483584058) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 7822284280641524072506) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330671253) (lf 909834889686761540) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641238713) (lf 936849882931986480) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805715081) (lf 117657408552976) (lf 10805715081) (lf 10805715081)) (node (lf 16711622839) (lf 963883575726948428) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766813) (lf 15571083368) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 8560226100085774745656) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569877) (lf 10469310492) (lf 51131384569877) (lf 51131384569877)) (node (lf 47834058006599) (lf 891817738707189768) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778560549) (lf 108860778528776) (lf 6778560549) (lf 6778560549)) (node (lf 3227955) (lf 134154378182736) (lf 3227955) (lf 3227955))) (node (node (lf 1315106069458231330) (lf 12885426216) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 113813078204559) (lf 1004400584847409194) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 127550328635428) (lf 16040714415) (lf 16040714415)) (lf 3318163)))) (node (node (node (node (lf 155655) (lf 3178869) (lf 155655) (lf 155655)) (node (lf 57727112241189) (lf 14227767336) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709085573265) (lf 108858027065392) (lf 123709085573265) (lf 123709085573265)) (node (lf 13724936103172250681428) (lf 15570108452) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1138699) (lf 116561319460940) (lf 1138699) (lf 1138699)) (node (lf 16308986035) (lf 927847081589702720) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357961242) (lf 990900782491205702) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 1098986069003108400) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944596496389) (lf 136347495235608) (lf 15944596496389) (lf 15944596496389)) (node (lf 68723839311901) (lf 16912449612) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 828737101985251336) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 13959299132) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 10469572636) (lf 221199) (lf 221199)) (node (lf 57729796874309) (lf 909832138022010900) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 990873288056373268) (lf 15503777959) (lf 15503777959)) (lf 3522881))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 11677532206) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605361361107) (lf 882810542271004722) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980549845) (lf 7674674288259443916838) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286289) (lf 16644333688) (lf 1286289) (lf 1286289)) (node (lf 30239992635415) (lf 116553870311496) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 1098989372571549770) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 14093533232) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12282159251) (lf 5100863512) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268288241696) (lf 8265123247394833252438) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942187) (lf 74770817613832) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 115461874925636) (lf 3424537) (lf 3424537))) (node (node (lf 1826959) (lf 8265123215508996046876) (lf 1826959) (lf 1826959)) (node (lf 120410416439435) (lf 107764957872164) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 134150351650836) (lf 1925227) (lf 1925227)) (lf 3195211))) (node (node (node (lf 1543577607) (lf 10940022812) (lf 1543577607) (lf 1543577607)) (node (lf 26941189349415) (lf 954863182198407222) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 12348547128) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 990885382684278826) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892968591) (lf 105562780467216) (lf 13892968591) (lf 13892968591)) (node (lf 1515577) (lf 14227767368) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 1004423677276291154) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 7674728341350577111096) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 13825064984) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 127556167467103) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 9127297032) (lf 1597603) (lf 1597603)) (node (lf 3309861) (lf 9002947967751213940810) (lf 3309861) (lf 3309861))) (node (node (lf 12953329809) (lf 102259682132008) (lf 12953329809) (lf 12953329809)) (node (lf 12249124504285802504266) (lf 127556167467044) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1639378441399517284) (lf 127550328537124) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3359063))) (node (node (node (lf 7305658333200028598407) (lf 927847087293972544) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416622097) (lf 12482838586) (lf 35737416622097) (lf 35737416622097)) (node (lf 1098999269653364884) (lf 945863686705791044) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058410315284664) (lf 1062950674377408560) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 936836693155233928) (lf 123154966773776) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1531963) (lf 981901273039798348) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 16376127604) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067553) (lf 120958627840056) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478164998020239958042) (lf 6863008536317934354460) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 98531217785703672605851654) (lf 945830694914506760) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 8707773004689676255240) (lf 16443613413) (lf 16443613413)) (node (lf 3359031) (lf 129756465823826) (lf 3359031) (lf 3359031))) (node (node (lf 1368103) (lf 116553870278696) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 936853737262678058) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679219) (lf 13153894436) (lf 7852679219) (lf 7852679219)) (lf 3473761)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 14630469672) (lf 31338833174537) (lf 31338833174537)) (node (lf 123159329751184) (lf 114355585286192) (lf 123159329751184) (lf 123159329751184)) (node (lf 139104933028083) (lf 1062970465587003428) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171595) (lf 622659) (lf 1171595) (lf 1171595)) (node (lf 12416606357) (lf 12885524544) (lf 12416606357) (lf 12416606357)) (node (lf 121510733439131) (lf 936859779543466058) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 1044943972181000240) (lf 2072701) (lf 2072701))) (node (node (lf 10182981046450943836164) (lf 100060390408216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 532543) (lf 117661569302606) (lf 532543) (lf 532543)) (node (lf 12987084341976450596896) (lf 936823494652755976) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3416479) (lf 15570108476) (lf 3416479) (lf 3416479))) (node (node (lf 1319067) (lf 963856087936237596) (lf 1319067) (lf 1319067)) (node (lf 12101532530700077023240) (lf 12819005460) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 66527500738601) (lf 7674728321559367811092) (lf 66527500738601) (lf 66527500738601)) (lf 3227973))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380318601250) (lf 117659421818926) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 120410953375891) (lf 936853737799548978) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147479) (lf 107763280150566) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973575) (lf 954842291477086224) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407757334) (lf 622664) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 13959422032) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975724) (lf 16375513136) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429905047) (lf 123151745351704) (lf 14429905047) (lf 14429905047)) (node (lf 140750441922744) (lf 138552827412566) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990885) (lf 990866690986606600) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 134153572876356) (lf 3391773) (lf 3391773))) (node (node (lf 2214830097) (lf 136349911810076) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173196812426) (lf 111057050353700) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7181262891) (lf 909818389160312868) (lf 7181262891) (lf 7181262891)) (lf 3408207))) (node (node (node (lf 4764852231) (lf 95668450951214) (lf 4764852231) (lf 4764852231)) (node (lf 91276186993368266130636814) (lf 116560447045686) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327135043605) (lf 1044940129259290680) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872496543863466164280) (lf 107763548586026) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10035244966473436872712) (lf 9664266256) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 31339772715033) (lf 1135024762163740744) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718491165) (lf 1062972121699680338) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105535) (lf 8707746009480191049784) (lf 2105535) (lf 2105535))) (node (node (lf 14698127515) (lf 16643981336) (lf 14698127515) (lf 14698127515)) (node (lf 97926090784102505085681668) (lf 860280996443275272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 1098953083654209544) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 127556905664586) (lf 3309863) (lf 3309863))) (node (node (lf 303139) (lf 12482723880) (lf 303139) (lf 303139)) (node (lf 100949364644900102929465358) (lf 134153237332004) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 101159096746020) (lf 16980484325) (lf 16980484325)) (lf 3359067))) (node (node (node (lf 40134926016521) (lf 13086851144) (lf 40134926016521) (lf 40134926016521)) (node (lf 1369129474381381648) (lf 9298113878533520130106) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 12617996332616565440534) (lf 14966882372) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2056315) (lf 114354578489392) (lf 2056315) (lf 2056315))) (node (node (lf 5570453523) (lf 85767007469592) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 981902372551442508) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 1062970465587028060) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657838145) (lf 8707854095871248138296) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506572230805) (lf 102265050841116) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393151111) (lf 990896930509520904) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892455) (lf 8707800026287440527368) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 134155183489116) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120682653817520134) (lf 138546787188776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 1004418177033715754) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 1098986069003108388) (lf 16846332147) (lf 16846332147)) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 16643981352) (lf 26940786647049) (lf 26940786647049)) (node (lf 50033618231379) (lf 778288) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662549) (lf 91263492030502) (lf 16443662549) (lf 16443662549))) (node (node (lf 11476787339) (lf 13825761358) (lf 11476787339) (lf 11476787339)) (node (lf 12349489300) (lf 116561118134336) (lf 12349489300) (lf 12349489300)) (node (lf 138003407855819) (lf 1004418179181199434) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329235005) (lf 1044946171204288560) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14295474325) (lf 102259413696536) (lf 14295474325) (lf 14295474325)) (node (lf 1581247) (lf 136353267253326) (lf 1581247) (lf 1581247)) (node (lf 1153045214564942032) (lf 6789149491433807593480) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457297) (lf 108864805060676) (lf 3457297) (lf 3457297))) (node (node (lf 1826977) (lf 1116978477548535836) (lf 1826977) (lf 1826977)) (node (lf 58829979623499) (lf 1062954525352886292) (lf 58829979623499) (lf 58829979623499)) (node (lf 108807751456828358694338600) (lf 7748569341049868779540) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162439))) (node (node (node (lf 1122437) (lf 1008895936393117712) (lf 1122437) (lf 1122437)) (node (lf 11745452171) (lf 837769591349788726) (lf 11745452171) (lf 11745452171)) (node (lf 8929206032956583854226) (lf 11946156082) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130791) (lf 8707773021182350671910) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956875) (lf 85771570872336) (lf 9731956875) (lf 9731956875)) (node (lf 101717107859607) (lf 981897974504865864) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605901) (lf 1044949469739343952) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609204256988) (lf 101167015591986) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10330320810210796666888) (lf 117653516156952) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 565315) (lf 136354475212896) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 828737102253850632) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 114362497499206) (lf 3359007) (lf 3359007))) (node (node (lf 4362346521) (lf 11677319208) (lf 4362346521) (lf 4362346521)) (node (lf 59928820162635) (lf 115455096930340) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906726059) (lf 1062940778772611108) (lf 15906726059) (lf 15906726059)) (lf 3244369))) (node (node (node (lf 10134560903) (lf 1008906383028650038) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 138550679928886) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319301) (lf 122609640030268) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554745) (lf 101159096746032) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10035389090458612408328) (lf 7896161305839299887120) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 66524816023593) (lf 1135030259721961544) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103322218715) (lf 14764728412) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056383) (lf 111063023042616) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 85766739132444) (lf 14698111115) (lf 14698111115)) (node (lf 125358554259650) (lf 860288693024784392) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315693637) (lf 107761266884616) (lf 7315693637) (lf 7315693637)) (node (lf 3359023) (lf 9002956978249003581520) (lf 3359023) (lf 3359023))) (node (node (lf 1368227) (lf 927847081589604392) (lf 1368227) (lf 1368227)) (node (lf 114912858300559) (lf 1004418176765280294) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943823) (lf 111055640952868) (lf 16040943823) (lf 16040943823)) (lf 3539291))) (node (node (node (lf 79791760605869319544422404) (lf 123158389325896) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11289668611578869858322) (lf 138550948364346) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 118211661586583) (lf 1062957277017636932) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 129749620326448) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 100059182333976) (lf 14161191059) (lf 14161191059)) (node (lf 855786745484361882) (lf 1135024762163740748) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 794719) (lf 1099005865245966440) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 990899676335603772) (lf 17249018081) (lf 17249018081))) (node (node (lf 14832378013) (lf 8265006121918684200988) (lf 14832378013) (lf 14832378013)) (node (lf 1035945575395639430) (lf 1062954524547579912) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 134149546344456) (lf 16040927463) (lf 16040927463)) (lf 3244349)) (node (node (lf 819750800901554310) (lf 136347495530536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535523123217) (lf 1098983323848310826) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880243) (lf 990902974870536228) (lf 16577880243) (lf 16577880243)) (lf 3178857))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 1117005965339246632) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750363153) (lf 107764957872176) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 1044949469739221028) (lf 2007157) (lf 2007157))) (node (node (lf 9195012228) (lf 138549404860488) (lf 9195012228) (lf 9195012228)) (node (lf 12282388627) (lf 1008911876090298432) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 13289119814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 990899676335603760) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161436819) (lf 116553870016536) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026781) (lf 15033172044) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827035) (lf 8559955857719852957704) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 13556596796) (lf 3187075) (lf 3187075))) (node (node (lf 270351) (lf 963856087936204828) (lf 270351) (lf 270351)) (node (lf 57729796874311) (lf 882810540257738772) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 882786895388868628) (lf 16040911015) (lf 16040911015)) (lf 3440961))) (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 31339370061833) (lf 9297996778346138517550) (lf 31339370061833) (lf 31339370061833)) (node (lf 102158438020456222074355730) (lf 129749620613168) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712114405) (lf 1044926379994775590) (lf 16712114405) (lf 16712114405))) (node (node (lf 1187979) (lf 1008926176385433690) (lf 1187979) (lf 1187979)) (node (lf 16376070292) (lf 136352327729216) (lf 16376070292) (lf 16376070292)) (node (lf 9224371956933029675162) (lf 1062960575552520266) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245789) (lf 1044949469739221040) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3691192343) (lf 1008911876090232856) (lf 3691192343) (lf 3691192343)) (node (lf 35738222010417) (lf 123159530176596) (lf 35738222010417) (lf 35738222010417)) (node (lf 942181) (lf 8560036922513145774088) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 8117504248913009967172) (lf 3326229) (lf 3326229))) (node (node (lf 1237135) (lf 116558702215196) (lf 1237135) (lf 1237135)) (node (lf 99740291233316286277107722) (lf 105015306240036) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136355080093924) (lf 120956211920916) (lf 136355080093924) (lf 136355080093924)) (lf 3342663))) (node (node (node (lf 13221666949) (lf 107212853280796) (lf 13221666949) (lf 13221666949)) (node (lf 1941675) (lf 105565330604086) (lf 1941675) (lf 1941675)) (node (lf 51132995624981) (lf 936853738202202168) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 8707908129171172032550) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 8264925050528321617936) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 963886874261880904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555767837) (lf 14966997074) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007711) (lf 12348522552) (lf 1007711) (lf 1007711))) (node (node (lf 1269787) (lf 138546787221528) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 12818571312) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 8560117987306438590472) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 114362765934666) (lf 3195173) (lf 3195173))) (node (node (lf 10805813393) (lf 1116992771199516712) (lf 10805813393) (lf 10805813393)) (node (lf 59928820162629) (lf 120959097602084) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 111055640854564) (lf 15772246187) (lf 15772246187)) (lf 3277139))) (node (node (node (lf 11208417415) (lf 1135009369000796218) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 105565599039546) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206549) (lf 909834883244310596) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303956185273) (lf 945857082320945200) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14026940553) (lf 8265123208911926280208) (lf 14026940553) (lf 14026940553)) (node (lf 136902151184567) (lf 13825065036) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103322218709) (lf 15839256684) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445859000902036996286) (lf 8707800052675719594040) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478020867438799962132) (lf 1134992876326158364) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 56630687883271) (lf 909832137216704520) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906709733) (lf 8560181037701221892104) (lf 15906709733) (lf 15906709733)) (node (lf 3277107) (lf 8707854109065387671632) (lf 3277107) (lf 3277107))) (node (node (lf 10773348921001831055364) (lf 1116998268757737512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532717199) (lf 882810541734133802) (lf 131405532717199) (lf 131405532717199)) (node (lf 1076488969238724782) (lf 129749620326436) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3375457)))) (node (node (node (node (lf 155659) (lf 3277173) (lf 155659) (lf 155659)) (node (lf 31339370061863) (lf 1117009263874179112) (lf 31339370061863) (lf 31339370061863)) (node (lf 15034097870) (lf 111057050353712) (lf 15034097870) (lf 15034097870)) (node (lf 13724918087124272316500) (lf 15838576676) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 2885804043) (lf 123156241842252) (lf 2885804043) (lf 2885804043)) (node (lf 16308920467) (lf 963875879145537600) (lf 16308920467) (lf 16308920467)) (node (lf 104576584825608357357895706) (lf 1044943978019749958) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 936857579513495600) (lf 16846250171) (lf 16846250171))) (node (node (lf 46731190542357) (lf 138546786926616) (lf 46731190542357) (lf 46731190542357)) (node (lf 1423205656064114716) (lf 1135043453861691468) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 12986944728738600452128) (lf 74770817515528) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3318163) (lf 1044949469739221052) (lf 3318163) (lf 3318163))) (node (node (lf 778267) (lf 1134992876326420508) (lf 778267) (lf 778267)) (node (lf 44535120437257) (lf 909808494965243924) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 1098959680723877908) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3547567))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678582280) (lf 11677564974) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120410819158163) (lf 891817741525762098) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443547861) (lf 101166210285606) (lf 16443547861) (lf 16443547861))) (node (node (lf 1286277) (lf 702640708586242064) (lf 1286277) (lf 1286277)) (node (lf 65424633258023) (lf 117653516157000) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817045) (lf 1099000918181838922) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224653533) (lf 14764703792) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429642899) (lf 113254932742168) (lf 14429642899) (lf 14429642899)) (node (lf 96718788228421268288176160) (lf 119861129461846) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 106994141370981130044981282) (lf 882780298319101960) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 120959433146436) (lf 3490073) (lf 3490073))) (node (node (lf 8191210140627507527822) (lf 119857237147676) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173398212802) (lf 122608700391460) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742795) (lf 91262686642212) (lf 7315742795) (lf 7315742795)) (lf 3244363))) (node (node (node (lf 2617319431) (lf 13086818344) (lf 2617319431) (lf 2617319431)) (node (lf 26941189316623) (lf 12214403126) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672045637) (lf 12819300408) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 801734196187250730) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 79169938063376) (lf 1187857) (lf 1187857)) (node (lf 35737953558569) (lf 1135023662652096584) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718556749) (lf 1044950575089516626) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105591) (lf 107764488110136) (lf 2105591) (lf 2105591))) (node (node (lf 10537361555) (lf 14227767320) (lf 10537361555) (lf 10537361555)) (node (lf 46734412161093) (lf 129755190755423) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 990866690986704904) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 115462277578826) (lf 3326245) (lf 3326245))) (node (node (lf 15100813457) (lf 927843783054671912) (lf 15100813457) (lf 15100813457)) (node (lf 12249124504285802504260) (lf 129755190755364) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1639370194860933196) (lf 129749620228132) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3408215))) (node (node (node (lf 1122313) (lf 1008911880586788928) (lf 1122313) (lf 1122313)) (node (lf 35737416572945) (lf 1135009369000837178) (lf 35737416572945) (lf 35737416572945)) (node (lf 1098995421161226388) (lf 945863680263340100) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1121531563521933496) (lf 1098979471933243440) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1204243) (lf 136349106503696) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 1008922871206674508) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520916) (lf 16375513183) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658067521) (lf 127555697705016) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478164998020038606868) (lf 100066027552796) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 98531217821732469624815622) (lf 12818907144) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 114358336749576) (lf 15906676933) (lf 15906676933)) (node (lf 3424567) (lf 134154512400466) (lf 3424567) (lf 3424567))) (node (node (lf 30239724216359) (lf 123151745351720) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125297806) (lf 936842187357421610) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255332403) (lf 990899676335603748) (lf 8255332403) (lf 8255332403)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 1117012562409111592) (lf 57728185999399) (lf 57728185999399)) (node (lf 123159329751184) (lf 115461539381296) (lf 123159329751184) (lf 123159329751184)) (node (lf 136905641320661) (lf 1062977062656868388) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269899) (lf 954876381639639118) (lf 1269899) (lf 1269899)) (node (lf 16443187379) (lf 1116998268757835840) (lf 16443187379) (lf 16443187379)) (node (lf 138003542139083) (lf 1004417079669555274) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889558125) (lf 936859778536783920) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537312403) (lf 100060658843672) (lf 10537312403) (lf 10537312403)) (node (lf 516155) (lf 9298122896727891165262) (lf 516155) (lf 516155)) (node (lf 141302345474257) (lf 9127100424) (lf 141302345474257) (lf 141302345474257)) (node (lf 3383707) (lf 16375513148) (lf 3383707) (lf 3383707))) (node (node (lf 1319063) (lf 981870486714155036) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 9932890132) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 107762072190996) (lf 66527500509225) (lf 66527500509225)) (lf 3260741))) (node (node (node (lf 2483200005) (lf 89619861930000) (lf 2483200005) (lf 2483200005)) (node (lf 10994736874783047434250) (lf 123156980039726) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929206034056162730178) (lf 936846585403932722) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147447) (lf 8560172046994641551398) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 981863889643962384) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957927) (lf 136347495530568) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294605) (lf 14966980688) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153060609606975708) (lf 1062970465587003440) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 963870385950048390) (lf 589848) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1153027620231119008) (lf 9298276023513268551766) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876163) (lf 1044909887320358920) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 8560280149878373056580) (lf 3440925) (lf 3440925))) (node (node (lf 4362346525) (lf 138548935098396) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 122609103093796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040960235) (lf 936839987327189028) (lf 16040960235) (lf 16040960235)) (lf 3539279))) (node (node (node (lf 4764917767) (lf 1008901984982138926) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122169870) (lf 9150539923744552026166) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330785989) (lf 107764957872188) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872528070710259417144) (lf 127554758180906) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10035389090457605750792) (lf 9664299024) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 66524279136297) (lf 1008926169741606984) (lf 66524279136297) (lf 66524279136297)) (node (lf 105181121531399715726983244) (lf 1098993770618060882) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056439) (lf 7674737348549831868472) (lf 2056439) (lf 2056439))) (node (node (lf 12550627475) (lf 16912449560) (lf 12550627475) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 105012487651336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 7305793433487435923464) (lf 7047258181) (lf 7047258181)) (node (lf 3424553) (lf 129755928952906) (lf 3424553) (lf 3424553))) (node (node (lf 319523) (lf 1135009369000722472) (lf 319523) (lf 319523)) (node (lf 100949364644900102929432590) (lf 134155384815652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554371817700) (lf 936849882931986468) (lf 138554371817700) (lf 138554371817700)) (lf 3391835))) (node (node (node (lf 40134926082057) (lf 113262784528456) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466419) (lf 123157785346106) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 990899676537126980) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615731) (lf 491568) (lf 8389615731) (lf 8389615731))) (node (node (lf 10134659219) (lf 1008892084880637976) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 1008923970718318668) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135028616763703452) (lf 1098999268176199772) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050873) (lf 909834881834975292) (lf 17249050873) (lf 17249050873))) (node (node (lf 14832345243) (lf 864776895194464284) (lf 14832345243) (lf 14832345243)) (node (lf 1035945575865442498) (lf 990866691188293640) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274567) (lf 115457848393736) (lf 7047274567) (lf 7047274567)) (node (lf 3440955) (lf 129757942218856) (lf 3440955) (lf 3440955))) (node (node (lf 100617059360903) (lf 119852807847976) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523156041) (lf 12819185706) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662547) (lf 13288128548) (lf 16443662547) (lf 16443662547)) (lf 3195235)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 16912449576) (lf 57727649128485) (lf 57727649128485)) (node (lf 102158438020456222141603906) (lf 1826864) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028069) (lf 882796790993518630) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624270987) (lf 1135020366734786638) (lf 13624270987) (lf 13624270987)) (node (lf 16376070322) (lf 9150539929242110165056) (lf 16376070322) (lf 16376070322)) (node (lf 120410684874907) (lf 13557555274) (lf 120410684874907) (lf 120410684874907)) (node (lf 68726792364093) (lf 1062960569982206000) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14295408773) (lf 12482723864) (lf 14295408773) (lf 14295408773)) (node (lf 1564859) (lf 138552290541646) (lf 1564859) (lf 1564859)) (node (lf 1013431976714698912) (lf 7231871349203642138632) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490065) (lf 8560181070686570725444) (lf 3490065) (lf 3490065))) (node (node (lf 1269911) (lf 1134992876326453276) (lf 1269911) (lf 1269911)) (node (lf 50032947060747) (lf 105014769303588) (lf 50032947060747) (lf 50032947060747)) (node (lf 13282196222757233557544) (lf 114359142055956) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 10939924496) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 102266795671606) (lf 15772016811) (lf 15772016811)) (node (lf 8929206034056095482002) (lf 14966734898) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 114360350015526) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956871) (lf 79169669365776) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 1008919572671742024) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398229021) (lf 1062972121565462608) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056891) (lf 107764085456946) (lf 1056891) (lf 1056891))) (node (node (lf 10330428900450345598996) (lf 119852807847960) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 581699) (lf 138553498501216) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 7231952413996934955016) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 8560226107782356140102) (lf 3440927) (lf 3440927))) (node (node (lf 6509830169) (lf 864791188308672552) (lf 6509830169) (lf 6509830169)) (node (lf 51132458688581) (lf 122609640030244) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 11408850980) (lf 16040943819) (lf 16040943819)) (lf 3293521))) (node (node (node (lf 11208302727) (lf 12215148598) (lf 11208302727) (lf 11208302727)) (node (lf 855780147877691534) (lf 9298276005921082507318) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 117112149942421) (lf 1564732) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775456441) (lf 882806686598234160) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731956873) (lf 8043735258429244735504) (lf 9731956873) (lf 9731956873)) (node (lf 66524816023577) (lf 16643981384) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709890977949) (lf 14967079004) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023663) (lf 7748569360841078079544) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 85767007567900) (lf 14698373275) (lf 14698373275)) (node (lf 116561454579844) (lf 105012487749640) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315693605) (lf 8560172030501967134728) (lf 7315693605) (lf 7315693605)) (node (lf 3211569) (lf 120960238452816) (lf 3211569) (lf 3211569))) (node (node (lf 1400995) (lf 954868679756480552) (lf 1400995) (lf 1400995)) (node (lf 131405666967751) (lf 12819152934) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943791) (lf 114354578489380) (lf 16040943791) (lf 16040943791)) (lf 3178845))) (node (node (node (lf 79791760605869320014209028) (lf 589859) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11289920815357227327522) (lf 105558217130048) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1108007568553951430) (lf 1062957271447494724) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255135803) (lf 891820483057057840) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 105557411561496) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998078634) (lf 1008926169741606988) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778331) (lf 1099008064269221996) (lf 778331) (lf 778331)) (node (lf 17249018049) (lf 1044942872669356092) (lf 17249018049) (lf 17249018049))) (node (node (lf 14832345237) (lf 105563585773596) (lf 14832345237) (lf 14832345237)) (node (lf 8486466157489704943750) (lf 1098983321566609416) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 8560280116893024223240) (lf 16577798375) (lf 16577798375)) (lf 3277117)) (node (node (lf 1035927981531652258) (lf 138546787221544) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 53331750412305) (lf 105015306240048) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315731) (lf 1044946171204288548) (lf 16846315731) (lf 16846315731)) (lf 3211625))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 31338833174565) (lf 1135020364117164072) (lf 31338833174565) (lf 31338833174565)) (node (lf 12396644407632502292552) (lf 107758515421232) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 68727597867123) (lf 1062963868517138468) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9664798854) (lf 113262784528460) (lf 9664798854) (lf 9664798854)) (node (lf 16308953267) (lf 12885491776) (lf 16308953267) (lf 16308953267)) (node (lf 1794139) (lf 13288333382) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 1044942872669356080) (lf 16846315739) (lf 16846315739))) (node (node (lf 7748434236364146507923) (lf 119852807553048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311931) (lf 1135030259721961548) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827031) (lf 747672307484622856) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 990902974870536252) (lf 3219847) (lf 3219847))) (node (node (lf 778273) (lf 981870486714122268) (lf 778273) (lf 778273)) (node (lf 44535120453641) (lf 882786897200971796) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 936830091722620948) (lf 16577781959) (lf 16577781959)) (lf 3473729))) (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 57728186064937) (lf 105564793733166) (lf 57728186064937) (lf 57728186064937)) (node (lf 120410953392339) (lf 134153237332016) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712114389) (lf 1098969576328527910) (lf 16712114389) (lf 16712114389))) (node (node (lf 1286283) (lf 15033720928) (lf 1286283) (lf 1286283)) (node (lf 1499191) (lf 138551351017536) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 1062960569982378058) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180253) (lf 1062963868517138480) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5838675991) (lf 12885426200) (lf 5838675991) (lf 5838675991)) (node (lf 96716463925156082222497824) (lf 136353669906516) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 876647) (lf 93467615510536) (lf 876647) (lf 876647)) (node (lf 3375385) (lf 8560226106682844512324) (lf 3375385) (lf 3375385))) (node (node (lf 1564823) (lf 9298113862040845713436) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385788735498) (lf 122607492284452) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16644907238) (lf 127553281785876) (lf 16644907238) (lf 16644907238)) (lf 3424585))) (node (node (node (lf 1105927) (lf 927831143905607708) (lf 1105927) (lf 1105927)) (node (lf 1933482) (lf 9150449851752004452406) (lf 1933482) (lf 1933482)) (node (lf 64327135158341) (lf 936849883938816056) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 93462515286058) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222791) (lf 95667175669776) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 981901273039798344) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057741) (lf 990907379560972370) (lf 68725987057741) (lf 68725987057741)) (node (lf 974959) (lf 1062950674377441336) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 963883575726948376) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 107764958093380) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 882780298319200264) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 8117504252211544850506) (lf 3227941) (lf 3227941))) (node (node (lf 12953329821) (lf 864793387331960872) (lf 12953329821) (lf 12953329821)) (node (lf 59929625501773) (lf 120952655151140) (lf 59929625501773) (lf 59929625501773)) (node (lf 9224444023324234301610) (lf 114354578391076) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293523))) (node (node (node (lf 13355901063) (lf 105564055601216) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622121) (lf 9298023806540972556346) (lf 35737416622121) (lf 35737416622121)) (node (lf 134704470204565) (lf 936856481008582724) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153058410315284712) (lf 12348489776) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14027071633) (lf 119856431841296) (lf 14027071633) (lf 14027071633)) (node (lf 16711688377) (lf 1135020364117164108) (lf 16711688377) (lf 16711688377)) (node (lf 123709890928797) (lf 15838576735) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105473) (lf 9002947957855609290808) (lf 2105473) (lf 2105473))) (node (node (lf 10478164982626875818004) (lf 6862972507520915324956) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217821735768226848834) (lf 936823495659749384) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443580645) (lf 7674755336560062316552) (lf 16443580645) (lf 16443580645)) (node (lf 3309875) (lf 120960372670546) (lf 3309875) (lf 3309875))) (node (node (lf 10773348921001831055364) (lf 1135012667535654952) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532684431) (lf 882798991828877354) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 909834881834975268) (lf 1990771) (lf 1990771)) (lf 3408225)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 1135023662652096552) (lf 26940786663433) (lf 26940786663433)) (node (lf 123159329751184) (lf 122609103093808) (lf 123159329751184) (lf 123159329751184)) (node (lf 13724936101522781798484) (lf 16375513124) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5033287691) (lf 123158389325900) (lf 5033287691) (lf 5033287691)) (node (lf 102816619585683) (lf 981890277923455040) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 1044943972181205062) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 13288128560) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182728842672787832836) (lf 11677319192) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1423205656265465884) (lf 7896161339924160348238) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 12987084341976450695200) (lf 882780298319003656) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326211) (lf 14093533244) (lf 3326211) (lf 3326211))) (node (node (lf 188431) (lf 927827290380402716) (lf 188431) (lf 188431)) (node (lf 57729259970569) (lf 936830092729516052) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 101165002326036) (lf 1908841) (lf 1908841)) (lf 3178821))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 113261375242286) (lf 1400875) (lf 1400875)) (node (lf 133604958691475) (lf 1004411580500721714) (lf 133604958691475) (lf 133604958691475)) (node (lf 9298276040563618513108) (lf 8560118003799113007142) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85771571773572) (lf 864770297587499024) (lf 85771571773572) (lf 85771571773572)) (node (lf 93694038668630720082395158) (lf 119852807848008) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555817037) (lf 945870277333106768) (lf 53332555817037) (lf 53332555817037)) (node (lf 139104664527069) (lf 15570108464) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12282159239) (lf 116553870278680) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268019740704) (lf 123159664394326) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892581) (lf 936823494652854280) (lf 1892581) (lf 1892581)) (node (lf 3522841) (lf 127556503011396) (lf 3522841) (lf 3522841))) (node (node (lf 1318945) (lf 9298140883638609985564) (lf 1318945) (lf 1318945)) (node (lf 981897982089117834) (lf 108864469516324) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742763) (lf 828753594659684388) (lf 7315742763) (lf 7315742763)) (lf 3391821))) (node (node (node (lf 4764803079) (lf 1335336) (lf 4764803079) (lf 4764803079)) (node (lf 25841409253391) (lf 981884780365316150) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995510293) (lf 12348809272) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077753) (lf 101166478721066) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 26939175854089) (lf 954842291477479440) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737953558553) (lf 981902372551442504) (lf 35737953558553) (lf 35737953558553)) (node (lf 51132995575837) (lf 1062964973599031378) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105583) (lf 8117450199120411656248) (lf 2105583) (lf 2105583))) (node (node (lf 10537361547) (lf 1117009263874179096) (lf 10537361547) (lf 10537361547)) (node (lf 42336097181701) (lf 666607518017028104) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876069) (lf 1044909887320457224) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 9002956974950468698186) (lf 3162407) (lf 3162407))) (node (node (lf 15101075617) (lf 954865381221548072) (lf 15101075617) (lf 15101075617)) (node (lf 1695823) (lf 129749620613156) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590604) (lf 134148203610148) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3424599))) (node (node (node (lf 22541666230281) (lf 12886237248) (lf 22541666230281) (lf 22541666230281)) (node (lf 11215908654132681310224) (lf 12482871354) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1098999269653250196) (lf 13154902084) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153058410315186360) (lf 107756703416368) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3422724115) (lf 138548129792016) (lf 3422724115) (lf 3422724115)) (node (lf 32439015923739) (lf 14227767372) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008927827197329564) (lf 16376389748) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658034785) (lf 129754720993336) (lf 8658034785) (lf 8658034785))) (node (node (lf 10478164998020239958036) (lf 837755297430192156) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 98531217821735768159698950) (lf 9127583752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547845) (lf 8117504215927661133832) (lf 16443547845) (lf 16443547845)) (node (lf 3506487) (lf 127558113624156) (lf 3506487) (lf 3506487))) (node (node (lf 56628540153895) (lf 589864) (lf 56628540153895) (lf 56628540153895)) (node (lf 8781650092566125265038) (lf 945860936517435434) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7718199347) (lf 1044942872669356068) (lf 7718199347) (lf 7718199347)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 15033172008) (lf 57727112241161) (lf 57727112241161)) (node (lf 15034097808) (lf 115455096930352) (lf 15034097808) (lf 15034097808)) (node (lf 16712114419) (lf 1099008059235991588) (lf 16712114419) (lf 16712114419))) (node (node (lf 1400971) (lf 963883580894396494) (lf 1400971) (lf 1400971)) (node (lf 16443138197) (lf 7896134310629814681664) (lf 16443138197) (lf 16443138197)) (node (lf 121510733373595) (lf 945866985240674378) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366109) (lf 13556596784) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14295408787) (lf 12214255640) (lf 14295408787) (lf 14295408787)) (node (lf 516151) (lf 119860592590926) (lf 516151) (lf 516151)) (node (lf 123709890896033) (lf 990866690986508296) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211529) (lf 1062970465587003452) (lf 3211529) (lf 3211529))) (node (node (lf 1319055) (lf 1008892084881031196) (lf 1319055) (lf 1319055)) (node (lf 50033081294923) (lf 14966489108) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196222757368004648) (lf 108861583835156) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3293509))) (node (node (node (lf 4630683653) (lf 954852740864573456) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380117200906) (lf 136351119769646) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8043744303020015894674) (lf 1004417078058942514) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 8707745999584586399782) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 9663873040) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957911) (lf 138546787221576) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605909) (lf 990906273606893648) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606910172) (lf 1098999263142838320) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 31337759285257) (lf 138546787188760) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441922720) (lf 123159932829786) (lf 140750441922720) (lf 140750441922720)) (node (lf 1876131) (lf 1098953083654111240) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 8707908145663846449220) (lf 3490077) (lf 3490077))) (node (node (lf 6509830173) (lf 9298275991627431346204) (lf 6509830173) (lf 6509830173)) (node (lf 44535388921925) (lf 114355585286180) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846266603) (lf 11140382756) (lf 16846266603) (lf 16846266603)) (lf 3178833))) (node (node (node (lf 4765048839) (lf 11678277678) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122137102) (lf 123157516910646) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134705007206611) (lf 108864469516348) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710125199416) (lf 97860561813552) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10035389090458612408334) (lf 7822347307946563190800) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 66524279136281) (lf 14630469704) (lf 66524279136281) (lf 66524279136281)) (node (lf 105181121531399715726983196) (lf 1099000918718709842) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2056431) (lf 108863999754296) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 837755296490520604) (lf 14698111123) (lf 14698111123)) (node (lf 97926681115941660810297348) (lf 74773166424072) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 7453367386077380771848) (lf 7047258149) (lf 7047258149)) (node (lf 3162411) (lf 115462680232016) (lf 3162411) (lf 3162411))) (node (node (lf 352291) (lf 105557948629032) (lf 352291) (lf 352291)) (node (lf 114912858300615) (lf 882796792805621798) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449960527) (lf 12348489764) (lf 7449960527) (lf 7449960527)) (lf 3440987))) (node (node (node (lf 79790579942186610048679940) (lf 116561319460936) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 63225610002451) (lf 9298167921729048674362) (lf 63225610002451) (lf 63225610002451)) (node (lf 12618104422856248573974) (lf 1044942878508122180) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615723) (lf 120952453562416) (lf 8389615723) (lf 8389615723))) (node (node (lf 10403094675) (lf 10469212184) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 14362001484) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232471708) (lf 1099000919389798492) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249050849) (lf 936856480001851452) (lf 17249050849) (lf 17249050849))) (node (node (lf 10805813397) (lf 864776895462899740) (lf 10805813397) (lf 10805813397)) (node (lf 963883583311200390) (lf 1044940126038065160) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274535) (lf 127552476479496) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 134155988795496) (lf 3506491) (lf 3506491))) (node (node (lf 127005875364007) (lf 123151745384488) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412365) (lf 11409285162) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 936859778536783908) (lf 16443662515) (lf 16443662515)) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 1135043453861691432) (lf 31338833158153) (lf 31338833158153)) (node (lf 102157552558725185994768402) (lf 120959097602096) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028053) (lf 936839987327270950) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11476885643) (lf 1008922875703066708) (lf 11476885643) (lf 11476885643)) (node (lf 134152768077972) (lf 9298113881832055013440) (lf 134152768077972) (lf 134152768077972)) (node (lf 138003407855771) (lf 13556768842) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 945870276460675120) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 954848892909928580) (lf 1135009369000722456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564855) (lf 117661971955796) (lf 1564855) (lf 1564855)) (node (lf 1153045214564941984) (lf 7453232278088559411208) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178773) (lf 7674755369545411149892) (lf 3178773) (lf 3178773))) (node (node (lf 1269903) (lf 7896134290838605381660) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385855918146) (lf 12818186276) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136355080093924) (lf 8707800032884510294036) (lf 136355080093924) (lf 136355080093924)) (lf 3227975))) (node (node (node (lf 13221568645) (lf 13086818328) (lf 13221568645) (lf 13221568645)) (node (lf 12550758539) (lf 864791188845625398) (lf 12550758539) (lf 12550758539)) (node (lf 1744981) (lf 1044940128856637490) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 8560226090190170095654) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745239183) (lf 954842291477217296) (lf 11745239183) (lf 11745239183)) (node (lf 135801968418967) (lf 13825065032) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718605853) (lf 1098992671106433104) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 108863597101106) (lf 1056887) (lf 1056887))) (node (node (lf 10330428896601853558792) (lf 123151745384472) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 614467) (lf 138555109113976) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 7305739390291907379208) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 127556637229126) (lf 3490079) (lf 3490079))) (node (node (lf 4362346513) (lf 100060390408232) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710789) (lf 1564708) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 101158828245028) (lf 16040943787) (lf 16040943787)) (lf 3162451))) (node (node (node (lf 13355786375) (lf 107214866546746) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260774) (lf 864793387868880954) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470319253) (lf 891820491177246788) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303956283625) (lf 891813885987192880) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14026940559) (lf 116557896908816) (lf 14026940559) (lf 14026940559)) (node (lf 66524279021593) (lf 16912449608) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103053766869) (lf 15570821224) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023615) (lf 114361557975096) (lf 2023615) (lf 2023615))) (node (node (lf 8043618171440365453450) (lf 927827290380107804) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125357547602052) (lf 882810539452432392) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852564549) (lf 8707745983091911983112) (lf 7852564549) (lf 7852564549)) (node (lf 3244337) (lf 127557308317776) (lf 3244337) (lf 3244337))) (node (node (lf 1466531) (lf 981890277923356712) (lf 1466531) (lf 1466531)) (node (lf 114912858267791) (lf 14966636582) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 491556) (lf 16040911055) (lf 16040911055)) (lf 3244381))) (node (node (node (lf 79174032212100) (lf 1335368) (lf 79174032212100) (lf 79174032212100)) (node (lf 11289920813158002606098) (lf 927847081589669952) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 999917328870719638) (lf 1098986074036666436) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599027) (lf 909834881834975280) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161207443) (lf 4832165912) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078618) (lf 14630469708) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778327) (lf 666607514057605128) (lf 778327) (lf 778327)) (node (lf 17248821441) (lf 1062957271447273532) (lf 17248821441) (lf 17248821441))) (node (node (lf 990879889489084564) (lf 85767007830044) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 44535120453701) (lf 81370236092436) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 8707908112678497615880) (lf 15638257863) (lf 15638257863)) (lf 3350935)) (node (node (lf 1035923583015338118) (lf 963883575726948392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750395977) (lf 105015708942384) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315699) (lf 1062960569982205988) (lf 16846315699) (lf 16846315699)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p27422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a629a8533087e111c625402780923bbc2a783df1de2001c2b68ecd004e07943cb870d0e96375c0e980e91fcd079619d8351087e3f52024c5c9000e0f7c2c785710f5216b40f2804907763b7a3d4c08b000f0f7c77880070a6e14d47f18ecd007e00ac3d485e90bd63ba40828eba8f53375c3d48d8f1fc63b3401f856d1dde0f7c778854f0a6a3fa47ec4fe1819a02023d4cdd707be3bc400385370a6a3f8c766803f005603e475d85eb0a9e15b47778fe103c61ea47f4c43f06b9078e0e981e29fc33f846eb4fe380763f8c3a5870d0f2e375c01c833b000e0f7c778854f0a6e14d4015874f1b1e114c1ab838b1faf3f5c76f474f81da1d2c38687970e861c143df833b07be3bc42a780f901f63aec77485eb088e10841ab84710e9d3f8e7f18dd68ef7058408947578b5e17323a7c5350a5e0e04390c37b1dad07ce3ca870b0e42044a003c77b01d23bbc0038ec481d315b46eb80391d99001e023805d1c5a017c76b8575003a1dec0748e4f1bae16bc00181d507be3bc42a785370a66082c0f187430e0a1d3c3ab876103e608dc00382a705d60a4475d40e98ef6017471681d50a9e375c10580391d9a15b477780e903c51dee3bd8fe91bad3fc61aa85cf1fdf1e4c7f5c81310093fa602e8e2d03aa153c10581e68ef7375c023805f1dae1d0c382874f00ba38b40ea8575041607c43bd8e4f0496399a3bdc0e9048a3bba074c5310a6e017c76b857500ba38b43a187050e9e011c0ea820b03e2092412187470e121dec3f9833d00b601641ef858f0a9e14d46268c510b9215c47f483851dbe3fac29685ad1db60ecc0ae81ad01d2021a7f6c6990c1d3fae175801d00223bc42f48ee91d8a0a9434c830d08ba058408f4fe98e8a1c1c3fe805f1dae3f962ba85989fc700e42a78fe287bf3f946eb856f1d9a00e40e9856b1dde153c1ef8fe79fc2079a7f2cdd70ade3b3401c833b0ad63bbc2a78fdd1fca009c1aa4fe59bae15bc76680390a9e1e5c386874b1fc73e147f0c21d1ccd3f761df808a87bf1d2c38687970e861c143cd8dd70ade3b3401c833b0ace3bb42a785350a623f746c783df06aa0efc1e483c51db63bac76f817d008202bc0728d4307623f7e1e783d71dae15d4027836a87bf15bc76685671dda14dc29a852f189a31441c58381071e3b7c76b8d4300be0de401e83df00563e8c07480809fbb1d2c38687971bae15bc76680390676159c776854f1fba3b6c1df835507160e041c78edf1dae350c02f803b1fad3f762b78ecd0a6a14c47ef8fdd07653f7e6eb856f1d9a00e419d85671dda153c29a852f06b20d5c1e28381071e3b7c76b8d4307ae017c1bc4fdd8892113c7edceeb091e3ba27ecc03503a63f3c3d4cec50e921a64385880d0c1d0e9632481330589009e013808b81323b6a013c08b0a9e009c3cb870d0e963f6a045c0391bad009e19d854f0a5e022c013801b0f523bc42b585671dde3bb42d683811dae0de41e783a48f530cec2a78359087e111c77487a91dae0dfc1c18edf1fb2350a3d4c0270a66008c21d84870676153c297808b00360de41e783a10f521c143a18fdb9bae3f1e0e981e898973ba4247843a90071ea4410878e83cb15b4777854f0a5e022c19f80491dbe07941d2c5cd10060e8a0f2c02700360f3c1e883791dad01266eb80491b1e15b477785ad067e074c2b48eed0a9e022c01380131fb2350c1ae80310446118c22e81e51dd63ba43a183c109121c143d483a4809315b477785ad067e15bc778854f0116004c0e983431896313c01a80971c9e0d7421f8fcf0e861d1c3a487050e121c2c3818757100a1c8440682371fb60f0477584551f8e3ba40a385e901e2183c34c80489fb716b42e64fd98036004c7ebc0e501013f5619d87131b1e008c0098351089a3bac7e9c17d023d1c4e2af803708a60d62091c5470a660d82024c1130222003c0d8812302d61cc439987150e261cec3948191009205027e8c44b01e2044a7e7c56103d13f36324813309013f2e0db81910a1e1cec41787e49f93121c2478ee9068217a407884229f8f074c21f84551dd203c40f48fc582263f0e3a48fc1900e1c827dfc7470e1220142e64fbd88223b7a7ddc6590cbe1b927dcc04306bd3ede093863302823ed632a8fb38e5a1fbc40e4fb1862e049431a82b30caa1dac417881481131a0c2524087811200440434faf8a06148a7d4c3471f513eb62c082bb00ca08027d5c5ad0782173a7d4c5c501460ec27d3c68d05f93e962a685e50be61b927d1c0f701ea06b21f6c5e307d9098619082609efb14242f183f08d7705c40bb80a7035a03d47be46b98d721b2c35d4f7d83b602bc015817102ee3df27d0c50907d91d4e3a987a38fc61e8a7cfc8210f513e46382879a800f001c0028f9090130d0c4044f9d90421d5a7cdc79d0f553e661e08e848f8b1c2c3e24f978aea0daa7cac7070ff93e4e2b48f8e9f230bb42f582808ecb1c2c3b2479d8e0e1e72401c7a91042200a7c7c34306bd20262b7846706c10976190825c8ec720843a747598ec6204c3ac47eb8fd61c6e404871a9f1b04b4098802a9f1704bc095802a866f0c6c19b4f8980d20802196c31306593e1e1c0838f1ac53e160e981e491b323647c1cb0511aa101455948d991b23e0656c840311a523661ff840107ea23627bfc0611efb01940d64f7b80860d827bcc1c30655) (q (ReplayFast.packedGroup 6 0x206c3b6504384720bea820c60d06ae1e5c407503f81de1c9281ec723101d40ee2b6836086fb01a42c5837ca073077c342867f0521030e06380c300550d5e19d8356a06f14f401081fea06b13ec379850ea067139428f50318de6131408688fd1d7640b251fca3f0896111c6ca4a3f9b46114c7954913947e244c47f82cf137d244e16c8912a05f1a0c27186b4947f248451f82d313ad10e61a48438a05b06d4182902b828e05a2523c6ef098a23f40db87f102d21ce63c68738937b070c52349198d0a0bf2289c4fb0a2524463f488199036206247ec4fb036e131428748fb9222246447e82d111f5246616e82d71379244616f82d505b62442392c33b006e044439283568873180421c490b9232242a21cc1050871291e27d86f30a1e1c3419649c5868e17142a649298a7a008410042ff863a0bfa48cc91905b20b3c4e2491993ca0b4c523490b9232242c1668928a05303ec21d5027a03e408a812c1590601408e02e8200a04314142838434a03f16242c286e4a03b08e417e427f83b209fa80dc4491ab540661a480fb0871405e34282fe866b1be419a5015869210e2489c913059a2482809c7ff0e331f8c38c5011858e04bc042500f83b616040fe4301863a0c02806c31d0d0a0c02805c4e9082d098e1908262a0130c6c0e38330a00f15542cd500584be400e2f085dd0a990d4e19d8352a003400479783891e3540061c783831e7d3ffe1c7855506ad3ff636a86cb0cdd3fee57f8b0b09622c127fcc1d7012208da3f6c55b06b11e5e3f187968e471f8c391473385be1832392c7990e0f1dfc392429f8de60c140da814b062a1f943f387ed105e20a43f787730e661e2438381691ef209d408482cb053d20162c588049fef15942c08d668cdb0c6c37f866c9feb1be435b4ff38dfe073c19b4fe98df20cda7f3c6ed06553f8e0e583368d7702ac05386bb00c200aa7efc33b078a156c1aa4fdd9ace1bd43724aad839a2ab2291c6ff0a453ce632e86650dc908d604882348ec320843b045238a06073c2914df39be615842ae8f389be737c42ac8df29fb7086c1078db09c3b370c1048e1c9fb3153430985d49faf041421e42b1862e0ac2024c0490f211c2618987089fab00cc1aa4fc9856a20127dec099075d1d6e417875a9f1313ec28881671d771f9c6b9c8290e65359e340867f0a99312e0e58aad817e03aa520cdc71c3e082469741ff83b607fa449c099076120160ed8f888ffb3a9c1df8e948f5335646b983bf1acd0ce618d83388f37159c33185a08e9f062c06b4721829212321f6c50901960fb238bc099076510ae343842b09491c5627186b88e2313ec0e187090a221c363c4870b8fde1fb2384c1c3065d1c1e33e814b05e50d7e022835e8e0b187c35a466d839e0ce22e5c45301de044a2cec2d905a629020f3c55703cd0f7e10481e99f0a079603c808b8e8a01264118716800f153c0038eed0ad2375c76681d3007207a4762874b0e1a1e5c3a4870b101a1d1c3848805000e3bb42b48ecd0676375c01c85671de21594777854f0d3201241ac85cf011616b476d4049800e3bb42b38ef10ad23b342b28eef0a9e14d429883bf1fba0f2476d8eeb01160ecc7f6848f0bd23ba2003c54f000e350c0f28dd703a6088c3368e2d00923b340f3838f0e8a1c1c3fe859c8093001c6a18dd7044607940248edb07be3bc42a7856d1dde16b47c287471d8a1c2434c88050b9519b60038d431bae088c0f280491db6153c336856d1dde16b47c287470e1220142e5866d0ada3bbc1ef8ef10d323b12336c0071a86375c11181d303ca153c0f380071a863b341c783df03ca012476d833f1de2153c3a5870d0f2e0d541ab83bd087e114c3368eeb1b1e01a4020817d0e9e047a336c0071a863b341c78dd70446074c0f2854f1dae013c33887050cda033403c87170e0e1d140f3467183a61d0c0f3466d800e350c76b804f1d9a0e3c0f280491db60cfc3cd8f97079e0f447de459d8aee085c2cc44738ce21b3433641e58062375a024c0990a6a14c4024833b067a0d047668ed71dd215b477783b30762123c1eb8eeb1dbe0f1c44940498132001c6a1854f0a6a14c40248ecd0ada375c77782230762010c7c287430e9a1c1438887c90f3611cc0f28ede88e7001c6a183910a6a14c404c83b3090e0f7c778854f0a6e1d143a387070e121ff440285990b3a149c29485750aee3b5c7168069005603b42e683c71dd6123c77484230c12172a0f2cfdf07ae0e2476b40e99fd61d1a024c0990a6a14c402483b280f71f2c4178726809303a477583df1de2022c04c80071a860e3c024878f0e0a1e6c1a585350a6214bc1d88fdf1dbe0f0c555846908de106424e842702122ab403d8047009e1c8203dc00707be3bc404c8d43071e01243c787050f360f3c3c887070e2e14d42978f971dae07941bd812700d201ec10b8e2c83cb001c6a185350a5e31346288c4f1dae11cc1bd83e30f96019c0348715035a38b439381af042e04f403d40e987be3bc40458099000e350c1c780490f221c1c38b878f0e0a1efc0748487091e3f247748d8f0bd2108c005804102fa02bc0668dd7044601e2074c0990a6a14c41d9408b88a611342238d8f1dd63ba407d80e88093153c29a853106ae11342238fdb0765009e7c8878e800f001c04580491dde009c2b68ecd000e006c00983b71fad) (ReplayFast.packedGroup 6 0x436e0e686f71f5d34866b88d130416348286cc10d02cd435e196816b21ab1cdc3c450d3a12a0d5a83ac6f720e943468548239066e42960c981972149433e36b9080a0bf1bdc82f50cd8472403284fc22f029f051c84f414d829a053c015509f8612427a865c125028143260e58fe88f671f543d950c78a2641240a150c58d9a1b5435b50c38dee1a1435b50c18c821b9285fc3970bb20f4a2fdc5fb0dc942f62cd90bb9f2a1d1285cc7890e16144a853c151214d42de2e18242a16b1a0c26d86b6a16708e4840819f201942c60a3830502d542be18586ed0659422e184908a81af02d413580d6a15b09d415850ab89961bac28850a984721b2c3678301033e4202853c239214b4204851c6d7060142860a3909f8cf60bd284ec6ed065a1a8484dc8070f054196058818b20c9426628990490281425e021835ca12b1d343cc467d8cfa0e5c24645c7847a171a849c32b20a60502848cf8b058d423e1f9851aa11b02a4052802aa117051c2659089836e416a842c26b016a4212843c041015d4216196906301ad420e05f90818472098283fc6a10e731ce4415507d80ba07fa3a7c74f02d541ee2c081fea0f315b41ad5077824e050283ac1c909d21482839c1c91f5d41c61f98522a0df054c253506d884e1282835c58b06f541a633c848ca0cf04340b4472f8e5e1f6a832c2f5045e0982831c71d0f11418605f8260a0bf13a4821505d8de60cb282dcebb02d541663868510a0831bcc8205057839a147a82ac1cd1f5d414e3968788a087072428f439386c60e4a820c2d90f1940ce20d848aa04f178c13042578bb2095a80ec56906b540463e28794a00b19e42454fff900e1f9a7fbc1c706713fc602c805b03591fde0c887f69fdb157c8204fe78cf21c827edc0b701b13f663758fd5899640ea7e7c7790fe11aee02086ba853f12cc14f4fcb8ad63f627d8c4fb1f953e5e19d8ff09f130c7c8084f798642401270ec1db204d242e0db8f8887bf00c41ef48339fb63872287c6ef0a1d20c62b08fec8e230c4c388482f85ae3ec2416c31d208520a62819032904f00cc7ff482386424072410c8fb1215206e0ed8ff690270c4c7f347ed86761fb2406c33b1fa908d62d982348e4313f439047ef867a3e5a3f1c0351f9d1f662b08fc683cf074c0f345cb806e172a382c6f50e0909ee0ec827a83c3074c0f0432f86260cba12ac31904a908ce0eb8232846f075c11b43a7867e0e9a288c4fb0a210d9e19e836686db0cf41b642b3862e0aca0f8c1d503e1095e18c825684a70c6412943a3867e0e8a157c317055d08c60eb823085030764140427d83b209f23c6c3131ef10cae189832a86530c4c194432786260c9a1aac33b06a90d4619d835086b30cec1ac4421868210821b4c33d06d10dae19e836a86df0cf41b7441d86821072212c3410849107e1a0841e891b13f424643d38a020f4a39ec78d0e791e2e3c6878a8ef31e343bc47718f1a1dc2397c78d0e5d06463f781908e6f1fbc39b477f8fde1f6238ec7ef0e391cb63f7872c801f1dfc007474d8efe1d323b4c77f0ed11f863f187e08f7b1f8c3de47c78fc61f1a3e7c81b0f9d1e9e40d87a6900f20a441347d590521f523d7c8290f5d1fd641787f48e1f20bc38747d3905e1f4a3e5c82f0f951ec641787b08ee720bc3b9476b905e1daa3fcc80710191df6403877c8fbf204c3ef47bb90261eea3d6c8130f591d7e409875e8f73208c3dc475d90461d723f9c8210fe51c0e41087028f7f20843df46c990661b223fbc8310d911fd641686c88a5b1fd429647f38fe614b23a0c7f90a591cfe3fb852c83231cfc0c8473d8e82064239dc73d03211c3e39d8190801f1c3c00747038e06003a828c04508c60d82179c31505e50bd618a82f4891713f4245447589fe11d223bc4ff08ed0f5628083d487430cfc1d0439f867e0e7a211c341084540ee27d850e8a1b13ec2865035868640ea814c1c32069246618e891881131414044433586360cd2811c1db204527160ee89c4a02f0c7480b5021869240a27e4c58b1f911c2637987089ff316cc7fc4fbd868e3ef27ebc6011fad1c5e1a387168e270cec3894893868e224a091c04302450d7e1a1835e9f730d0c7dc442b8a0a10aa7d3c31d1f4d097e190825e84cb0c8413243f18a120fc27bdc3471ef5128628284a086bb0d0c1ae436186860d821adc34306b50ed61a383b4875f0d1c1d743ad868e0eb21f5c50907d50fa628483e887df14241f742c3863e0b0a163c31f058d0b2618f82c8886b0d2421a4303863a0c0a17ec31d05f90bee18e82fa8403076c10041fd83b607f2101c1db040510f61a4843c886f0d2421b41fb83b607ea1bdc34506f5121628384848907141c24144818a0e1202160c31f05810b1618f82c48523077c148424383ba090a1bcc34506f10dd61a2837486ef0d141bb43b1868e0ec21d9c347076510ee1a4843a88fb141c23e447f8a0e11fa199c31b06650cc618d83308a3f140c28f44a98a0a12a2252c5050949128e28284a2894f1414253451d8a06147228dc5030a351486281852086fb0d141be4929869240822a5c54b1251413e0e38fe89f9b141c7e643a5863e0e927c9c0431f253eb60ed8fac90130114404504d81d601840ff504b827a41263f4872b90361caa823c25d018e02fc03f5045806e0d5a3aac81b0ea91f463f787d08edb))) (q (q (ReplayFast.packedGroup 6 0x88c8d74b73a352091a51dc31d063e31dc6468bcb19f630fc01c91770bee0a4414b8ccd052a005407680231732314c2248fc70e961c8c3cb811302220d5c0b0813706fe02bc5bb80e5197109de13b8cde84f3025c121427784ee09e46378ce514762f148d48b730b5e45745a94b7394762f145d885ef16e52f168ae8b6496e700e48c8831f064207ec0fe915d175e006c29c8b6316d23e441d983810f1e123c1aa83c916e52ee61c08c84976328ec19d8b9d03b214b43ce8bafa3220c7c19081fb03fa4574023801b0a722d8c5b283b107020f3c3f74b9da3220c7c19085730aea080c02e8b62947716b41df80391f7e3f1a13cc27722ba2d4213bc1d923220c7418f83212366088c0fd81fd17562ebc5e98bcd008e006c29c853b0ae60cec019838f04862e742d7827717620ec41e787ef1f221e743c7852d101a17bc5e28bb884ef16bc19d81d9063a0c7c1df809106aa1e3c3f9870304f209dc51d51b3a33246c45df4bc5863e0c841e48bc508ae123c04c843b0766007429c8202a33700c48cd51b1806246be0f391ad8aea0e2485d51ab80621d0c0f351a9863a0c848d3c5c50146090a8d2d0bb1f09466e8cd8798a3470eec2e651a197ba3ee4190831f0a5e07f28cfc74303c542ee85d8598a33b16cc1d1519b8e9a079a3e2c53907611e863e287a0a17b155c85e81e6a333464464251978062079a8cac7431f221fba8c9c7c70e95464618f8321231f162c0348202a31b3134675864f19bd462e18f8321075a0ebc29c801b040546262dc871681d315747e380e91f55461e0409185803602ba8c1c56920a146061eb8fa8a2ff434c7e343678aea0d9a8bec48f0e2d45ee02f837aa2f315bc230835aa2ef0c7418f9175820a180414851738b7217528b8c003000a08dc3ac8280a2db17ac077916d04fe1d9c3b087231016044416e860ca2db0b44167916ca2df17ac077916f04fe1d9c3b0872310161cce3998110a2df0b4c16a916d822240f4306436d871215d4027836ca2d700d40888fc31f0945a61c08575200d459e7e3860d22cb1fe43a45163807e3e3a8b0c5eb0c19457e36986df0ccd457618f832100ba07ea8adc3150cf61fd28acd0951f0917fe0ee81db04bd17ee2ff85fa8d4319ec35050f58056030c87a5157806a07828aac1b302d5454e2b78fb8a2a31b3c7d7514f833a12a28a6c633024e11da045c08b1f09452e0ae868f0949452637a861f0cd53ffe3758ffea28f1bec33540bb817602f4015514589ce450e37d9042a0c7418c1975141828e44fe33d82f2936f18dc09482b28a97072c05f854b136e09826f2c4cb02d52976093863308e9152e0e5872d219202fc1178a5d03d6152c05590d11fe60cc41708b3b167a26c453a895114ae0c24850912f0eda1dd26a8cde51aa2086c73d513d8e9a1d0289dc2750c0a0a8a2a5d13b036e072c396854b045e43244aa84cb21a216a448e513b83961cb42a580ab11ed41fe0e5833094f3087c6e5496d8ac60d5a396c2e70dfa0ce22a5c72d0a9608bc05590d1136606f44b645a9828e0c242d44a3d861241fa4b6ca79061225b22d4c5a9214125b64d98a79099642840a385a88e5b072c39683308edf1dbc4b68dd9043639a24b6c229044636fa3b7cd291a8a0874685472d8156152c37581bd039602fc52e81eb045e0b2c170872d12da072c05f8a5d04b64202396c1bd024a44bc3b7870b0e5a144c0a083f300da312a4b6d13b12da0c2451e513b8dd625b451e84cb214244d67e7903a8a9744d4055854aa273144c89787718ee21fc289ac1cb0dce0cda2a5c1cb017e29740f5854b166b0b841984b0d9f1600ac14282c494bb098c4dbc6cf066d0a2614482fe8a9702fc0e583370d9e098c2a5880522321bf48648b3f226a2c2c1fb8b1c8a9702fc0e583370d9e098c402854b06620b2c37e86cd037a025c0ee90c907e602a489a89b714ba2c3409284c90a221fa43b682b30c6e2cd489bcf8d090544d60de85130fd21db48978a5aa2670fe44d05131836e0524259905ba0b640ea081c2d7020544be16b81250c6a0aca896c147061219ec88b512b8b2a20ba894c2211d5d44960de8140935f18cc3284103824a449207fc10301fe06b24a2c9d3143a42844b148f9898e132425789ae91e723e426384cb11e523e64a284c911f1449e1f8840ca24b1bbc84cc1bd2131448e18e81510359448626e8520a23f0544180511d80e2432a88dc4c3137944662f180cb07dd43fe09490fea0bb070c82e51178ee60bd287bcb3b16120fdc58d45a9a1ee05aa2d3c5a70a5e16a23a7c1b30e3a1cdc3a75115818e07d41315113884e1202067c147062a06cc0b287350e621cac38780cf0271440e2f19102a22309740d282c8a21f01c40a0510d8dfe147a885c72d0edd442687b81689337132c263899aa20f04cc2414fffa0763ffc34f51058186098a881c0cb04c544060a8817ea1ff18dc158473b8e7605023dac73d0f6943f60ab81aca1f71b2c36784a721f3067c7d050f78e6e1dda83fc1470cf641fc0b5473b8e561cea39cc7390d3d43d611d8260a1e70c543b9870f05e6048413a82c4a1e3067c25350ef84c6069416350ed884e3f32813c0cb204d43ae36d86b6a1d31a341208300a1cf00f47f8802aa1cb3c546c884531df1438e7ff903aa1c3067c07550df807e0d7286ec72b0f0a0cba3fec7fd1d01) (ReplayFast.packedGroup 6 0x331c2b385f7052a18bc62486930d5e081c7c28ccf0e8e3fac47d85cf0b5616bc2438bee91f7333c1df8b73192d0d061a088fb0c0a0a9247dc59700720c7418f87a31f0a1d2c391811302c21cbc14888318a7614cc2d2481d8076461a397c015004602ba2cbc59703b117361ac8fef0b991c661048f8486830c7c18d82e880ef09bc5c9834118de09bc397807684e31124660407783b200e406682071f0a1d2c38c80770e8e1d7c13847a381da1e8a138c1d9040e2db440e80cd03b215042fb8487184e2fec1258270903b00ec18e831f05221d8e00e80848e5f181416582a4868331bc137827706822e4c6269177052a00e46758b491982023e0478f84891b15942cf439b871a1cfa1a0c1d9040a2e0c0ec82050682309c14a8bfe86830764102803922ee3f1c188cc15168a023e2f4844b01e20d040ec81d506221d0c3a587490f7e1c8c3fc842108463f44088860d0c1e18cc0938679097e05240d886e90caa3edc40e804d0efe0644381808f091901de026813700ed09be13b81d9052e32e42a0853305260e6c6218041040e078c3a187471f3a1d7c2438be518aa076439780cd180a092c192826e8e5f30142438be503b20754369824b048e08d463191890132175481780ae87370a4c0ec8039073620443a68f850b2f08141038bfe890f0c741908278873701041498cb90a66179c29d80f9052e45dc1cd8487087e165c223844d1fa6331a2cbc487087e010466a84411fa633d2243c6d30dbe183467d866b0b490e6e3268293197214cc29d85a5063e0c6c47d8c5284ef45dc0ec820b0aee165c01c839b052e32e42f3829303ce1d243a287f91f2a121c13b8721871e1662243c1d90aee163c2438bae84ef2da45be8277088e1832243c38b0702121c0728cb0890f00f4041805f19090e6e5c9859700720cec0ec8577041645dc0ea81e70e861d2c3a487230f2e1fe424384530e26209c66087bf01e217a47e881110fe61084211860d0c1e06c4093839b0cf212f4390864f0e5e0502243c03903b2082c0f387471fd61d2c3cb8723067645dc18e8321090e1d8c8d48097170a090c2d58b530892209c4184b53992e333c4dcc3bf0b9920c618e831f0642025c12185410522007400a8359010a2d923b1c33b22ee0c7418f8bef17f603c422485f70226209c1ab829102c22d4c1c58015004602bc0728bea890f00e40ec820b03ce45dc660874b0f2e1c8c19d81d90aee0c7418f80f10892044c413835702c20e2c2438291002a008c0578831052a1d8a418cb7d01ca32fa3b1c01d002a0764190831b010a2d6c5ae8b55064a092c4dc44878bce17dc19d81d903aa1d0c3df87f3084616bc2d9848719fa4624655459783b2082c0f187430e921d1c3a287630ff21d7c7ca883116be2e9463d81d90aee082c2cb4ba580762e145f28c0503b215dc105824b03e209c40238fe090631d0c3b181d90aee082c02681f1106231ec5c28be5049630125c2c31d064216ec13c483183b2082c2bb87451f2a1d243fc85978b2e0c7c18d883118fe0a5447d8c42906345dc635864f0bd2310c1498c55170a112c4184b9d9f7e078a5ccc079202616625c4cf9b074503a634e80e896f73e1484a835483b32f7418f8321201e07625b2c31d064246a41218b650b760efc5bd4b638a82090a3d1c0f1063a0c7c8bb82910bee335239fc03306ae012403c43998f461cfa0ecd1a103b20e642ab855517550e6663b85631795076666f8bbf073207625acc5390ba90e665ee864d23220c7c190915d03fa15cc5ac839904462db21ccc03907312d665ee915d2342464462f8b5f04460e245d243999f0a0e643a28b631f2a0e3c80341d997ba2efc0ec8b99067600e45ac8f850e961d143cb8f95173a0e3c413843f08a611342cc9191063e0c842b9857504062e246458011003a3f4a5d7d18d200d2e768ae8b6c96b300e419d81d3063a0c7c190822303f607f48ae8bc5173a006c29c8b59048617ac5a98fc70e863e443f985b3175d07665ee91a103b231bc8c88bb883b32efc0ec843f17d2320601c917e98af1e643a68fc697d346845ee8ba5044645745af4ba597ba46448d08c5f0aea2e920eccbdd177e2fa40ec8801185b1d340f14be9863e0c6c110822322ba0ba45ad41d983b22e625e6c56b0c5e15042ea4b99a34231ba0eccbdd23422efc0ec919100723e143a587490f2e1df41ab83551fca32441228be917322e2414b8bcd185a315c64582ed099e13341864b998ad611242278c81191617d45cc4cb9863a0c7c652c0f9052132367d9813c987f1a6c3074bd38b72224a5e6c56b063e0c843578bd30c5d2ec62b58b998d5e18ba51dc453207d0e6601c83991f0909de5be864f16b507668c881d918be31dc5d5857522ba2d7c1c48223006246920ecc2771732466466f8a3b179a07648ae8b7a87331d147ca916883b300e41c085750bd6076419d804f044646ac8cd8f910fe60d5c1aa836b089a111c1e7839919e2333c652848f231528ee66f8bbf0bd60c7418f83211476088c0fd81fd22ba2ec400d85390b5e090c5a94b9997322f1461f4b99978a2e62615d0d31f092f1618e831f064230ac0fd4a3b80720e042ba91a484ef464418e831f064209dc51d8b99178a30ae00e829117a714ec0fe4bc5863e0c840fd4ba5a176078a5ccd191063e0c846158c2d174a07ec01c805d16b2)) (q (ReplayFast.packedGroup 6 0x112c3bc50b18ede08641138d18a143123c1d9408f8aaa00e4047506b8c92441a81fc57b0afa1b9281ec56922c50ac631a82b0a06b08e41805007812609827f0c023002a039c0bd80ae9faf054c2524fd3839214727dfc07505a644927cdc595109d3cf603383769e4f3c9c1c683871e353c9e6b1837f1ab53c762da85650a993c662c183789e0f1b8c36e85070262120c77ac063035935966b2840507fe23526b2c8eb08022c126b0c403156529e6112822b14f135566aa8d611dea0e246b24d619aaa35846ac83851ab935566aa8ef51e0e35926aacd611aa93c1e77a83911e313bee17181fc9acb35947934ef5871a0e3c1c18f3c9acb0e441c38f1c9ac335946b883811ac135961c5837f1ac92d560ec8209040a2d5267ec509018206b2456c1bb02791f7e0da81bf037622b23e1c7df0f8533ee67d83c9077e3c1a67dcefb07823bd267bc4c51b4933d62e280a309c60eca678c5db0a99335e36b8fa08e231bcc38841cf839e443266ac0a1092e0eca13bc03904ed333e37a8666999b141487e4ccb8c4e11ca663c1b702d132c60da90b099170eec1e88ae48ef300d43bc45ab8bd609fa2ccc381208912268a9837d067a321428285090b1e322c63985550b322e5c2448cb1198e2f0c6748cc5187a074c01c85ef0b561fcc3c78355077e32467de8ca08b5716ac2d68c911941331e2cc8297172d166663984ed06fa322c2aa803706ae1e447ca8c850b322f0c10e8c1c98af103465a4c2b8dde44c2494cb11164a0ff446f44ed89da24a4639845319dd24a6494843f18ad24a6276844918e513b6663843f0a6624a42b78c2b0ada13b2663c43f06b530ae6158cf70896332a615c451088a335a602c56f06b5103e2818509081d18362ca860c9803285c1fc8a02979345947c2467182fa13ba047c2211f0900160e9808f0fe600143384bad807230aa244cb9719c614146588c01177a46244048c05176a2eb45e48555077a1104244835096d311041de8b68980330045cb880918e530066008ce30aae2e5c658850500723e148c4874b0f2e0d541ab8c05198e110466e4cc799960ef464d4cb188be2eba600cb9719c608741108299180132ae2b68fb8992f155c10e85989923141428483ac99170e046394bb988ae2ee2642c5770aea0df21efc04d07bd1f5e1e887d684fb1d8413e44f182c21a4c2784c7f8aaa0d5463dc38b196931de0e186f3065e1c3481447b58e4e05021e9c7b507a50df6283850917be0df46444c6b807a318e02e808498bf011481a4c558a06141425c8c5498af2ee46624c55898a2bf2244c4890f1e1efc1198297174d314e0f9835297cb14142848fbc8fb7140c28286af09e51f5e02b857906d51de62f48be51fa117b64888654801f17ac383855f0676172c077860f0c1a06c40a485ed050209fc25f848b061204943eb87db0eda1de439e912f001e4282624c2df1f6d13b636c86d10a06141435984ec9887141c2848b8a978b140c2828bc4980b1abc281850508ca13b25fdc56d20a10ed62828509014617141da4bef903219525f5c5070a0a2eaa5f4c03922b20d625f2d03d0c1d2f7608d817e8117426c34f407d811601f25e5c38f071231cc644837706ea00442978f8e978b1abc2764baf8a0e14145d74bb98bea24a25d7c0fb086d2eae1a48fd6974b14142848b9b8b720eb25c5c05f06ed2e1631981270de20b7419787850e561f3c40c8141170711dc1c4865486031a3c0ae83008b9b16b42ad85cc8bdb17b433d8280970301a48354b7d89f6130c304850f122219425bbd13313152dce114859883e3015c0f84b6d8b022d2a3e3c57f06f11c7e3df871e8ecf1f1c3b347a18f4210725b4c48915d52d962dc83b08fc7074c3f14b5f8b8a0eca5aec223232d2d6e2d691a296a715d41c4804f06d52d2e15a8200968b1a1435949b98aea0e242cd48fb83a61f243a687e2903f1b5436687a38c521aca3bdc5310a5e0f5c1bc876980360ec22cbc23f02b20bea1a0c0f305020d047e3400d8b2e14940f187431f3a1d84006459784fa45c43b2874903c109ee1028f84846f123c810400d84fa09ec295800d046d121e184860e86831d843a14311836a435a13bcc5706b108ce079823284e3158c01c8fc6846717bc211423198ba2efc03b8c6f187200e42b18fc70e8e3fac3a187611f3a09dc1188b8123522e142438b8b173616ac4dc423185da09c411982310a560034140427184e2076213bc0390ac63f1c3a187611f3a0764077827705da0a0429582330496306213bc0390ac63f1c3a38feb17ea46a45c284870b5633944dc8c9c84e3092c5c1426f8de2194419780ed8f16207a047c2810ed21d02046c6f1065d01462e48246801f07540468051001d01de5df80770ac631ba03bc27704de31bc03b917703b22e4c0768ccd04e2023c1028c20811f11240788b4b00723e14047874b0e460444089813702c220745bb4271a2ee333422480f10072076418e831f19f617dc14a829118a6005400e82071f0a1d2c3918111026e02045bb40ed83b20d0432680ed04e208142cb8295184d09c68bb82710f4600e418e831f1f0a1d2c391811302c21cbc14885f719d503b601c9177063a0c7c22983111f0a1d2c3a487230ff218342f3829101da1dec3974311807207640ea8205040e0c443f14341807245dc0ec8341087e1124227845319aa) (ReplayFast.packedGroup 6 0x17dc925529b9e8a3c8c7ab8b691eb94a662b29258913314c42f2487387f20fdc439488f911e22641fa887a885f1b5c36e85470c0610bc01545438a7a150a94bc5bd07614a5604a80930359018e0318378a52716544f152918bea1282870c19321c14a3e1419017251b0674162528b8b7a224a925d24b08d94a26011811ea50f492c151528185ae4a02414c1cd10514a1616e84c923452e0e16e8b82a5070b749395231898a48c27d8c12105913aee25981491f6137962658ebb1bc91f463e88788a5031ba40d8810d191b1824646527f85c219b2485c4c91215291e8258189148d49f630c8602948f0434523511183ba076c0ef9110a4f7077c164523d9c02081471e4cc785ce19b2202c57b0b4504ee262810d037201c4202850d02761f9c0c48cc69c3b48f41148e1ca4f341e46aa52778436348a93ac53b0a8217925c1c1270c6606ec378830b1026424c3c287cf10322e0a8f1c1b123c60caa939c10d03760c2c268881323c71e143c4872b0e6e478a646c1250c6a3232938c195090149be16282c3025e07fa936c1a501d549ae092904aa4d3067404452678c4219aa932c10d069a36522a1c5430bc9498e824903aa4c3054492fc28305fd46663159198a4bb076c0ef82c29223244432951e3a3c604f292dc6d70d9e1aca92cc57b0b3d33c62ef8cf0a4af0a2c17f413b898a043428690490275365e6ca8d970706340a92ac6e30dc23e8c08f525382a2405a3b2c041023d1d463a8876505014946240847d02620de2927c349068a11f2926c13305923f34925c1df069218042a6524980760212289c1bd0a2648a43f4504b837a043482588fca47b41f470e51bf83ba076c8bf4e1d8dae1b84367923d1c3a195e32b91bea48f10c42774657843a081472146538cae1afc32952458c661952858d0b1044a1dba921c3631e354866183867b0c121a7a844d0890a1942fe241921908f91ece7af8f2307023cea33ec67d0f6642fa920c4a9033a12127dfc1251f7d48fe0de81252461331e6b98cc6a1c7049c849494ba1c60fdc4a550e392560fe449c46a1a1c61a828d0c2dd234148f668a821d1aed48de0929236a47708741028d24a473049c91bc6eb213141f610d8e0aa09b41f482652358452083c10d8db8a46704340b6506f89c641ba40bc8170ca1323664686508a271bbc2895231a0961432917c283074948b609982c8a45704a423a5229824a1cac40c8141045237ea75dcebb2075489e37584c32075489614182a2a447064c2525221883611d203dc07b0281487e265830b23454876272846ea4370b446fd5219825a10ea90bcdef0436357290ac283242a405a82cd059045208746895215833a0b22158c1250561484e25384a102ae405282cce05043635c21e6c34d099e0f323c6c6f320b21e3289cc6ef2271205e4038816a27306f489c5211824a04f2907d1ed0e4d4006084827505453e1e8008f86a41b344c6f4838f1c09482e7d18134a413102c82a52078c6a0b5c32a407d806201f2902c1010359480e7d98140a4033cec1c18f22a3ff0efc3f651fd82ba055421d51fb887612028d2d1a51f0947e60188b5d0712013c0f251f78dde47d60a08fb30ca147ce09982c69aff0e346bf51f180723e128f7c6d70d9e1ada5bdc03916f546968d28742a33f3e748cf41f18af207c28f6c76b056547ae0da830b102547a63129146a3cf1f543c1515181fe10ea0c0cd791e620e0c7a0416f839a45420b6c16d030205ba8f2c3f31f5d1e8e36b86cf0f45050e25581ce827f050c0c1813ea3c706240b451e188a609da8efc379018e09728eed1cb00d2178c78c51db80020d528ecc92b14fa0b7455a51d7844e08346dc51d58de2424a8e9c2df124d47460328200a39f24244f182cf1385435e70090d71c15473626c81ce9c272a4c55183f7153137b66f68dff1be20ef470951cb80d207fa8e4cd0704223462600cc0113dd46d603291b4a38f34541078db69f6b18d47da911c8093013402451998dae1b3c8cc4b7d8c6a2df27c3cd771f0e356a8e2c5e308192fbe1958bef0f09470e36786dd0cdd4706009801b010946fe70582111b6d46f602e805b059146ee37791b9837a144a8dbc3bf101946d615d8200a36734546f583831be90e6e068839aa35f00bc68750938376424a8d0c1bb234146b61b18476a357070c1f991a0a353070c8d051a59f3a08d28d1d0290e1a1e328d0c6f321721e328cdd01300f1466627286b0a32f072c19c519181fe10f28c6c6cf0dba199a2f6c5ed0a2537ee31a86549bdb37ec6f683c11bcd37ee1df83c91bf501260198048a3170574254518780be1f1a024c079009220328bfc0bf04b945c612d85e4a2d30f64449515d824e42628acc05f06f145062d68f96969714cc29782b51696007414846bb83b61aea5cec55d17390d062f78340a1eb17fc87a50c7837a431a7cbc55b1f2d2df63748b7c8b9b0efc2e64b738aa22dca899c55b235937960db8de4a23b06e488e5085837e421270ed15d1c393c762bd8f1c9ac310146b042778ac609da2ccc5550b312d6e2a88b5aa17f02e485f467d829619f206bc1bf01ad143e27d850ea1fb158c87e4c55899e3152890c309228144360e49120a15f06d485750ab836e42aa883c6f71051209e19d8826846b075c11a478d8de61e3287ec03906a9435e1c28df4a177158c22782768ef3)))) (q (q (q (ReplayFast.packedGroup 6 0x10bc0fa8ccf046921364399059109908d617488211c3a08d21cdc5d31f7235548c4843f07363724698822313dd04162e98fb9014a02a405e862b256e10fc4bd90c90dba178c43d92b3199e04121cdce9b1d4a3a1c6e583b704ed0a361468d2f1d4a0e3c740428d851a0e2c1c88d2c851b34d41c68e86820b177c8ee85d30b6a1b7408281df0a9a0a34143804705d220847338edf1bae1dbc7768ecd1a86155c1cd4105853a0b2417440bd92f643846ae85b521921b5c36786dd20f2174c12280a9014a02ac80680bd032e35f45b291fb24f220fc08286b5094e1864241843525364bf456c8a6b16ee0c149508f10820b16d437186d70dc21b3c35781051ad242ec015901f00d547ee2c191dd262135f66ae90790152029405590e1017a065c4bd86d70d9e178c2ef92b31afa49e41f591fb0d6a186443f92d8a3f7177c2f185d30b6a1abc8be90bb19e20a34727828703fa01aa85dc02903be49b26bec5df0ba616d436b86cf0dba0f846b486b5094e186496c801f005247ec1bd4d698d5e13bc08284a9023e4a1a05ec97b21c216d437186d70dc21b3c0758cfd017a02fc5b28f190bca49e442fd01f15b2217c4f741058d5e13bc25480fb020a0a8a6aec6cf25964812682cd191afa35746b48d05077a42ea902c6dd199e1b5c36786b509d2136c96f81cd219205bc06f80a9014a4812988d17f0bc9481637186e124aa0a8c152920505d24be614182b725f14bde6988dc904463aba4f0cd431bae082471649d1860a4bda4b0c9e112c20c144e84f07914e0ffc4484e3f950e1c4456c4d119ada38041048e3c957f29f416c892a90f7176c38b92b090ef3b2c6a0838f1dc521a643f88832005217e5598d111c7e0fde1fb8abe8a43139429048458c42333a41fc85f107e21ec43b886920622112690c3751e32467c98884931e0d347e2ca8b089a23348498b8d1f041634441db8d0e9a3f347c1db8d1c9c7f38fc10b82231b6938fe70282091c7d4c5e6ae83b71ad14c5698a8d4f1a8e0e2c6a45315a62a0e441c78ef6a62b3bf41c68f0ca62734c41c68e82a6233c648cf801d08754b4e01b84531fd9180630092d29a0300d4680530f8ab637ca8c5c34923154c3672e8e5f070634a2749ceb11d1e3a846458e969d1b3a3c74183811d5d39f61dd83c51cfd24964928e7d1d0e0dfc74949259d023a341c08ea480933ac474b8049077e3a0a47ac8f512494c2636b86cf0d661e8c984530b8f463e92984c61919e14c1e4cc83f513414c162598aeaa5ef051c18852f18dae1b3c359829b0c324bc2952caef098a266293ed2f713612496952892481db1bc4076832ea33f1b742c192511b3d01266e48e211d0634c42b180489c9f1b5c36e927c96f7158c5bd42359db6375c7668e4f046a158c8cf53039d5a3a0c74b8b691d5539f61c2838b1cf942e685c8708a603399c757864f1d654bfe07c811e99ef043467b52fd95262a1c1ff8aa2a1b306c486c52fb8d9e1b743108668a5f3057c0d652f7964a133c58248f5a54a06ec0da88f4a5eb0414236511f8472447a145c23905162462979c679029212fc24552f1a40a0a42977c0e520a94bb614882a2a5d708e412352e98bc24b9c30c92d8a5ab1b5c36786b30d6e4b9c315834925a90a3636b86dd00564b6430c828d054603ec30143cb87961ebc3f352e78dae1b3c35987a30c32400a7e7d0ab1f9e053a217c0a50152400c846828d085d4b96357851ea58716f41ec83ac81371b8c37085bf04864b0c04d81aca407137c358513589961bac89a46538c12130c7ff40ed81da194a4d7c127240626ba833c4d120cd3f563748fd4a13f1dcc84f52e3832a147a763c4e50d693b0e30c82a29d833b0476383bf1d854b8601d80aea5bb4b7454d52df8dae1b3c27292b4917306ec0d888b8a5bb09ac51852db8b6a175296cc5b525af174c2a652d5895213ba969c1050875252e4a58246a5a31b5c36e928d85064a3417f4bef8c6a0b445f752cf807602027d2c6e30dae1b8436786dd048e1acc0ee861919e216fc7d2524186e601aa519c8e3146609ac55051859e463d841df8f449297025c057488f81f611a2012c017004a02ba443c011230921d64698a2b04d62a1a439c88f10e621d41ff888692931b5c36e92409267252c499894907ea24fa966cedf1d9a0dfc76b52cb8d5e415a350c4cb0d414b261418596a58f15ac2ea52c58c320a1c14e52058dc61b8407e9204a587027c90051f7837a47da960c039006a365295fc53f0a8a179295ec6f106554ace1a292b2a5771b5c36792bb0d6a18ac30c8434a5771abc277845905454ae607d811ea56f1b5c36784df256b18ac35a42af824a0aba4b7c30712dd4a161829284a5670d1c2a192b181820faa957c6ef0de22a8a5f7c6f117dd4ab605e806aa557013c0f4c03103d1079601881e503c13cee58584cb1331358e79d92ab07220e146b152ab9aee0e1c79f4f3b9ada3cec1c48f5ea5532a1c953cadd05ba24d2144c6d7048e0a2490049ad899212bc4d652a5838606dc0de88f0a5473c4c77c838f1a9548062df82429e4f3c9c9008d6ca54312cc2628ac6a53f35b4791838f1ebd4a7682b840c9b3f160c1ba412f817a04bc03548998a5e22626cccaa712fa0c245324d939b32367c1df8d92a4db047c1515137a49e44da4bdc19524d9173601c85cc924b24940d8897aa497) (ReplayFast.packedGroup 6 0x3c48b551dd8afe168a8e5c04f0aa208a42ba8389173127ee183895693cf0d144fd49c99392256c18289d6938f25644f38309138d462e18389b4a2d31bac5535129966e2cf425f89b0a0df34d450b502588a634927c4cadb150a0c2c4c447798ac21de211fc23f204938ee2df8e3a8b4b05f42d245218dee148268dc5c9261d22e60dc88b885630b5c1584c6b8d0641ba3d1c64923e51b862c591ca87a716f48b440e18a020f4a024c04901ca1b3c82a86d718d61acc31586b70f46038402486e30dc21b7468d803b01ba038c0558f89010a462c27792f102ba3fc2635c04901ca01240708d69017a4bec2e991630d9e415436e912918d6021402e805f1f1220849668e258cae27ba635c5d322c648ec05e8019007a0a9430c92e919e247ec91a8c6a817b1b5c367857b07361acc31480bc9b9738941038dcaa39316148ee51298dba399c4108f8900ba021401f91289f1300ec7c451298b0a477474689ef225237221eec3dd1e3146f656c8ad70966262a8b8c20b1c312a5616c82db129d27ee2c1854c928727ec8b88943152945c616d82df1245250e16c89428ec700543b150d387860ee473f40e18dae1b3c07086b3052a188486480490dba0ba48de80a9010942867418ea106fe3a3a81bc57b0ad2168a3aac49302bd08b611687550f09393e727895c9d872a4c53783051331393e4e5830513b10eb62de83ac9b1b112469240e19b1a012407085d321921b741cd88450b6a470417480e50092177c36e85e321a649348bd86cf2412458c36b92b30f66478c7838cf10c32393c85086b49b1b03842f190c923f60124869839b240a27ba070c0ab009248d42e9916307361b3c07092ef18d710343d98ae5a3922c641fc8ae481c3432436e839b108a012437186e10d9e47041748c6b039a4b7c82a905701c21abc26d918b05460a1497c4c6b8092432416586dd073621142e989ef05d248d48b18d8d0cae31ac15a805d1d8602140ed858522e1363620690371d063a846e48d8d15b20f0c262827685170a2c801523b802e007c042523580be3c6271ece011c7a082c7af52319b8e34947404e4f850e393a902cdc91d5e082c71051fb93de28ac1338a86a3c7177c8bd92b0a3932c64582519d84ce28b28ccc3ff1675462e01e9254a2e3006496c4b1987fe0fd458c50d380ba22aa85dc19d09493a2e25e84c916413636983898a9b0b3a2c6c6844d1b093a2e228844f1d1542561338a30a113099c5175037924a38fe71f92fd18ee2b627d2ceed042238b27cdc58503f93a9652282d3124d34d65518267146926b693e89ad2549214669a88509d370a0c48c4e93907e278a71dc58522e1270603a8926920324044ec82cf1381387608691e29c0f06dc08692309bef3b7c6a183911dd917962c183dd0bc9376603a81409b8b16545934db98b2a254a5c2c1bb170936be048919c9afb0bb41a04d6b889a3fb26b4c1cb066935760ee82469a6b48d491d91c89a4b09c42b1803921a5079610d81e493f724044fd82dd13b11c9607884490e493486138909521f9346e2c2824704b640dc7d24d0b854a4bfc14e4d07854a0ad415148739a3621cc68c8d07042a342a439c8730442081c692487390e6351268dcd1b0456084c10f8db89a37346c6d782171bb1346e11182091c5d1ea63d483b7078a35aa682c5570aba158c79b4b65876e38ea455c58503fd21fe70383bf1bed21ee1df8dc490e7082c68d48698ba61e8a42fc5eb0c1d21667418eb308a636222d2c04108b24ae22a1cd3504423422217c5e90c1d02f631085a4809302f4024857b0f46168a146cd311c4208246e442899d1e3a0c1c18d3082df4c4c7504049817a1e8c36b86cf1f7205bc073885f0d6618647c38869017a05bc073885f0dae1b3c86480490f4610bc7dc8f8713de1b8c3708fa5203e195a0b7c0bd21c205bc05582890bba178c8df889325a90a2605e87a325660a3495f828925661e8c2c18fa4851b177c7d24049817a216405e88730dae1b3c05586b30d6e18ac024840d09de178c2ed83d9048e077413c918b2611012636b86cf017a1acc30c87a3051a21a405e88730dae1b3c052840b252e1e8c14680cd0dc61b842a18fa5203e21440244873817a21cc43d80a5252e3a4a144d2b3014a02f43d1897b21c21b8c36b86e10d9e3e94144901f255a423243dc0bd0bc6177c959930a90e702f41a2858310e63c6400f87a325ce3e92439c583068a02f42f1930a851b02f414680e710be21c67478d3107123aba42fc6d70d9e0d142c183dd081a3c648cc801f25ce1adc93a8d20851b0a3405e88598f463ee205ec39b017921466988eaf042e3882426c1b721110e6e2bd82358aca168a05ec5b521921b5c3678d5d017a037c073840d22d2178c1ee82450ba602a40558fb9046a10bc1cd86b50c32188467888ab10fe076c7cd884f216248d414c8d04873743242f1842f0dba1abc1cd8f8713de42c466792b705d2195c83581db056a33c495d8e4e907f274c1828962885f2144438826710b10e6e277830107363e1c4f790b1217620fc92a82e919e20a1c151439b8dba333a11acf87019a3a3c6988dc91d5e013c082c557044607a205ecd5d0b6a1b8c36b86e10d9e02f495b91890ba609147dc810523f6355411a885f0bc908d62e98fb90b6a09148fd8d55231218ac86486dd049246fc8bf839b109a)) (q (ReplayFast.packedGroup 6 0x100445a48e996021004474509d8dee4b9a783cc6d1e0e404436786fb0102140427e83f32042167c2bf83ef162d40860018ce0a02331b41f984fd20aa239e56b88e708022bfa783c50109fa2c5c56b8aff018210044734cfd86b631c2636c4fb09fa2cda5c8c0c111ca100457e4b87970e31b42298b90970f111c5c34ca3834a12125c3c44b170d32661f483eb0dae43c2250c4a109461b5c87c4c8f81020d6a57dc879107610044464af995f22bec3048ae8971b0eec63e4ac18786111c1db845319462e342d28c9892932b043048ac28d1725241f446878d0e1a2c2a64c818ac2110c34d842e98a3323c1bf8c78978f03041f747ed8abe1fb2562c4ff09f62cba46dcac50802236a5bfc0a107652de636e83e109092d261c68b789017202c1cf8f8d023e121407c857f0c061532405c0170052047a3e4c01325111eee7838878873f15f4320854c8007000c3dd839f18e11eee1c583c52635149e28084fd2021000e1cf800288131bec28d439f81023ee20f3c1e719850d56185909c86a311445ca427d8b7215320f3c41d0f9209f45e0400383ce31c46738ced0aa6000c64f8351078602641aa839f08a6154c0018c9f01320d542dc8cdb22fa40845dd8c17008205f405780cd0a4d0e7e1cf8c81178d0e7e2dc917d19022eea1aac5530a0213ec22387ed083a00b401c80370f822f1c5bf87b902fa0e7c057435199da000c64f85b906aa00e42a9850109f6101c3dc879106a243f4223917d17750d5667685530a0213ec1aa40038aa6140427d83b700060d56628835480070edc28084fd09f6000c1d08cfd0f550e9e28084fd012216cc1d3439f819a10220f3c08107160e44638916316dd020667680810ada0e7c673856903ce338223dc6f70a35079e2a7839108f6079c3dd8cc3087e115464f8cdb07761f7698b87dd16911eee86f8b6e83cf010c2f4835d087e079c5e0447b87220e142a79097087e2f043dd85e903cf107423d87c90f7e118c3a6880b03ce2e523ddc52f0a621c5c84b8cc3084e2dbc8bd8c8688f711ec66d41e7806a079a23dc3c708f50e7e0408ced073e1eea3ffc6fb25bd0e7e2a785310ffe306c0218bc1043a0e7c28084fb080e10241e383bb019a336c64f80990e2e45f405784e1198613740be8b2508962e523ffc56d19cd1ef600e811e8f7702042b48ce08f6f13747e945278a0213ec10e8409073f1eec0f14081810231c211bc50109fa13ec20387b70f7a3e7c3ff839f0a4e325a040cced046e020298ec50109f60f14203408181020f0c66d50fda1fa0d442268bc68103020498dd307178108de11b8bc0a0231e7c7c887ad0f1e0e840018354846f33b40409011076e153c01c87ed0a6614c46408453046e4082808c54f007240441aa5021971a45f45c850118f321d341384237887e113466d8cc3046e327a67ec7b9080d2d2627e84fb263d1fb622383572022107627e84ff0bd21072040c0810f8731c4306c38b19c1079e30681e689ab038c67e447b89fa13fc2f4844308f61f0c20e447b89fa13ec34b844309a90d6604c802a810331c42b285370a6a14cc2a7852f09f20e341bf9319263a2dbc6438b491782461c02f80390fda330c23d808106b21c4c21f844d172a408466d803d01f6124c01580c5035a05e495c40818a5e11ec02f8b490a6e14d427e84f909f61e3c3cc8f9f0e9a4c5c64f83e30fc62e5401e80fb005602841d581ad15fa073404047ed89fa13fc22385e926361fb298fc69709a94c762b28ce6a637404420e5319878a339a98bc50109fa16b41cf43678a0213fc1b35313a022107a988c43f06b9107e27e84ff01e2107a3eecf9f0fb91eee3dd8746a60f140427d930684ff17bc13f452b8df20cca13dc56304f50aa61eb920484fb1d345ae400d840e0aa40f0800d0e8614ac13e478d83861e32987c31f0c7e1b92624c1b900de31225afc0a316bd481603492049eff3dfc10152058b160de232bc65724094c2e3228482a2cf15848b35109828e44240a745f98bfa17e437253098ada3e3a983d0fd18a3314420352fb8b020802458c1b1036622c2466c92b119a01bc4f44c518f761e4a626c5f30be21b92159c1150232030a12bc0b904ad05a66288c4d035904e609281690e6a35cc395876d0f0604e41958327041e1afc15952f98c7618e42a652f1865e063c3c2872b221d44760df82cf21ba4472829c2d920a54b5e2e892d69fef1bf41738ff681b306fc06c52e99dd23bc42238ecca5cf139428d52df8c7a199a06cd06301b1414e037826d224a414c38452dd824e18cc378832f0f0a1cac3e78819115a29742258650a5b31bf48cb510f8372443a96ac61f199d1ac637a86b0a59b0b7438452cb8c26333a95fc1d9177e082c66f447b88f64aee033837aa56f18f424152b39e4e40746b151719a623abc1c78e829b9726ec460826b13c536b696e88de842b45c46e58221042a36b26cfc3751b3e4ac62c386e4a54340fc2cf52879702098c2f18d9ea4fb1bec28f52798bfe00ac061805d04c538be10282191c5d49d60ed82649f8706fc196410f806a3e147e1810e9d6f17d421a4d8b8a76018a6c2cd851d0a3adc2298d8a8107020c02c805f07dd45c673491711b7d49b6022835ca4ab13ac35c524d84f2091a91ac6cb0daa199a8f9c6210d7142e60e190b88913122467151e38df63eba8b5c5630892) (ReplayFast.packedGroup 6 0x20dc1f9838707520d1c11b84fb0f761532430c6870a9a0ea42534837958a08de8478237106e1364596483789fe011458f8237846e033484784fd106e13644734837906e01145654837846e423c022840115de1004066800309fa1b041f9845708c213647e68b010f8622d44748a4f0b1e3ed211bd08f000613f41f9823708c2136482a88d1010e20ea11bc045000613f427c83f31f5e41540ca81970332237441b856f0ace1f0c4674045846e011242ac5f30bea3f5a022c0451589214e0ae868f05fd08de022843f000608dc60283f3221a000c30286c5031a061c36084ff0a46146c26d8853150626144988ad30e730c2c39c4853970e21843e14237808a13f427f83f3159e4154470804509fa13fc579404589f613f411b885315aa08dc022885309fa13ec5c84853808a065c8f24835906a2d2463c4237808a065c1f98faf046d0f9e55b8a49125625fc9408ab4846f01140d484f900060f9c62680c109f60fcc24d883907d20d1c57d82371151202e1a3800307e6202c45448438006336c1e18c710ade3dea41cc6d508f243e224dc0c10352069427c83f30dca126c1a2837107c613ec57d868706a23594558449b890a126c1f443e7808a069436e83e7090520d61c5839116c1202e13e856f0c83190440547ab89f219043d586e5092a202e63a83c519e51eae5a383c516991ce6268873920cd19061e183c718f910c62b78361002e15321c3c5df06e20fba1aacc5107160e146304045808a404213ec3470ad609f2022c43f000613e427d83f3008a3e841f7834707520dc411b835b08620e1c673860d0a9a27140ed826506aa2f9c5eb864110aa092c60346418a36123c5808bb086ab1b140c384fb07e60d341e188790a46146c82a907309b6214c43388351086221413583548c1b31342fa860c870f011411b8431078a0e1a218c3f307de0dc47d083a9068e000c27c84fb086222442a686410c1b17c40d3848088630d1c2fa848f0a9a146c4464387887e33f211bc0030ade020663880030ad6339c2b383c50c1a2aca022c00309f60fcc04080450ade08dc24783e10a362e1c56c404580060fcc04085f50dba493c2ed85df008a153211bc0030ade159c1a8823718e218341c39317260e2eca1c3c7ab0f724c7211bc3510006159c2b5856f194e31f467c8bcf071608dc6124351800615ac2b783039292329c1db8c7c81031b7423e848107c20dca022c3f310164154839802480070fcc676808100063c1c18188db1f5e065c1c38351008a3e842028ce086a30e1c18183f311b63ebc0cc8197032a3c1c28d84d920aa0d4404084f9106e235c4458889086120de41c88370863238c32086dd19e210c424046418d0e1b947d086410752153246bc30307e6236c783851b09b21004565438786063c1c1f988db0a36136482a8501070e235c570840115710e1e18183f311b63ebc0cc8f070a36136426d907306a2148c0408ced0a0213e4574863d228e0b2c58084910dca4b6c1ad83870a0224e45738a8b24e6263a1c3cced01023c1c18183f311b6146c4c9848f070e41445f74ae9963a182458d494987760f1463248db87e63c1c18183510d9a2b0446d86f70df6000c676850115d22c444a48ce1170e461c41d4ae987e63c1c18183510d9a323c560c4d9222624ee0ca851c91b70fcc0408f0706a21b3492788e306061bec46d48e38a7614fc1b888a891b7167c8104351860613fc1a888db0df62cc246dc50109fe2c4c1818f0707e6146c26c905509fe238c46d8ae891c70c0c1f98faf032e3c1c28d84d909b641cc82a8523010233b427f88e306b60e1c1f68fa10bb61754519893b13272b045c68c64927706340c384ff151a264c49d830b215e435483348e386060fcc783851b09b613fc599435186063c1c0408ced0a0213fc1f98af911c618241a8851b1f5e136c0cb8b15008a3e821a8cced11c60c0c27f86f706a10116022838691c70c0c78384ff07e6335c26c851d039a2bdc27f88e308022b42471c4ff11c5335e27f8b1e95f319341818f0719da13fc1f986cf0a36415426d84d915f2236c1a8c6091665011621f8361008a0d4466d848f17df2e542258cc29093055c015438798e2111c2268cc3091e336a181c0810a0213ec1818abd10922e1c8b18c87070e2dba42dc43117dd212642d884897df1904928485b8006216a424c4fb0a020c0c55e808106f24564424430389f60c0c56c48a999e20fa41f783a9034a4c2c2a6430386063c1c5628427010222a41ad8b8798e20dfc64348a9a0422b141b880810b4521862bf917b10750c0e1818ac490b715fc670484980223e3c41dcc71071a2dba1b9c19d034a335c25443039e0e0fcc23e83030dba1b5c1f0914f09010c0e1f9847d06063c1c0d28fa1075604b41b9834509f6202c0158ad901523592405c4fb0f750e7e98c8c7086070fcc23e8371068a3c1c04084fb09021b5432090f91f420ea42a6887920420fcc23e83710102120432089c51e0e0eac1d486d521f218f436f83451f9a000c67684fb073e005c44688a910b63e3c200883b0606054c24b8469113e202c5c3430383be13e40c384fb035a0c0c0e281cb10c22124436830517dd43e60cf83e3095111f623f847d034a1b741f750f1a4b233827dac2d71f692cb627f84fd16592bce2008af29603478c31e9270927b435419548b5927a))) (q (q (ReplayFast.packedGroup 6 0x482c0d644a7952646744fc44a59d9a3ba42248d8e85b70b6c8e944a192a60b64552449b9e023c2c1e88f04891714fc29b85a088fb151429b85d488eb14e4298859e8863077493a44238c7e0b121f3c1d9063a0c7c4ab81ed12d50b566d48f3108923daa0c1c6ef0b2a0b540f68dfb0bda20540c191ec87c34b5c359439f8ac22f24217435981e2112c2f4842286a3055c0834349899606dc7ff434782a6072426e817e8607065419c42378d7e1af420d847509161f543e6418d8c4618542a64089864217843724081836e416a016c57f06e9000e11b800307e600b4044808107ca15bc28e851b03261bec1cf85f508b618ba040c02d000608dc04484d9180900b6016850109fa0d440408aba8113140401684fd162d020604083f3046e1edc1a8802d00061b14280818d030e1b0427f83030a7602244c083f3046e0f94291802d000618143628501031a061c3608347084e2ae45618a7f0e7224b21a3c02d0a0213fc589430387e608dc3db83e50a4600b400186c50a0206340c386c109fe0c0c2f985f5068e2a5c4cf834909b20f821a4cb15161e18142184347805a216a181c3f3046e0f94291802d000618143628501031a061c36084ff06b207240448303112e2274423884110d6109c39c889486070fcc27f86c1030e063428086c5000600b411b808906920d640c983e50d0e153418184d9084e0d1c3208ae287cb1bdc26d851a86070fcc27f86c1030e063428086c5000600b411b808906b20664291860509f218bc37d851b091e0f941f383030b6a1b9431e8b0f152e2c54218c739128d0f9e5458ae712721ce457043e5846e07240168501134102261ac81c90326148c3028089073e13643178b01161e2a5c58a89470e72267a1cfc4a50d96146a044c4db01110d667d7851d23c61aac26c862e82b7056c424435580760d6211bc4fb0a0200b455e8351046e3ee21a8c02d10761f0c8c38b86868f1a1c13e84a6846f000c2b3856f0a5e00b428084fb157a0d548ac8834805b00b41f2823709f62b62022c73702cd00b602286cd068e493c1f9823707ce00b436784fb11c61eec2a683a91f4203046b28ad8868f13fc27d8b2f046f13fc11b8af707ce011437b86cb00060fcc1a384d921f614741d48193258e129422d8640868f011437b86fb005a000c317856f00062f341cf423787ce011437b86fb005a1b3400183f3158218bc1f28add000600b402286f70df60fcc1f386cd158218bc1f28bcd180a1bfc30286c5031a061c3608431046e3f4c320847c846f0f940018567179a1814362818d030e1b0425584dd08fa0d442478fcd068e2b345408237130511f64bf8a7d156e24ac39c8aaa846f0c2c11b4431800600b402286f70df60fcc1f386cd158218bc37f83e50006159c5e68c0523b20d44320848f09ba3f341a38a4b05a22a021f3cc6d165a13f456b80450dee0f9c326802d0d9a000c1f983e50c5e10c45c387c306e2167a218c45b08c224ec24043e7808a31b427e86fb16710f8e0e6851c846f1a7c84d92bc805b01141f186fb005a000c299853b0b3e08dc1f38c050f850f9e27e8ad687c713ec01684fd07e601143678ad50a822bf420088e506e7030438b8fa0805b000c2fa80450d9e1b2c1f98373005a08dc42183e3008a1b2c00185f5005a12940ce86cd09fe13ec2408af487c701141f986cb000617d401683e1894a064c28e42378c36000a016c0030c3600b411b8ac48757426c196437387d243e47d04237805a011400186ab09561b3c0c686c109fe0fcc37f84dd046e44641f780c114662ccc55089a906160c4211bc0450006146401685f50a761b4c36786cb09f20fcc87c8fa1092e4aec0d6402d808a000c35585f50a92151c299853b0d9e1b2c36683f3046e43e47d083ab180a3f342408f8d005a1bec26e91730b3e1f0c5658347800630143e18ce707ce0f14638402d8006301435584f702c200b42fa85f70bce13fc08c8c3b198631c45ca80ef0892108438f8112846f328c1f7404580060fcc0228237106e0f8c1a385f50be20f842188373090110c6001853309fa13e427d8b2115aa118430a860d0f86163c87843e180060d1c2fa883709f20fcc30683e108f90d1e001834707ca08dc02284fb0c5a2b221a3c3f3106e10c41a3823709f213ec3dd849a868f0d241a383450d15126e67888e311521a1c2a683a91f4206a441c86e488630f8c41b8237008a000c27e84f909f60fcc4528b211146115c230847d06e22b543e183e519e2153421886d50dbe18f49504431890206940d38fa10b821b921f1c23709fa13ec1f18b3687cb000c2b783e487c720dc11b8045000613ec1f983e3094232641a485f5084e11e41b8889f159210c424d8fa08863000c2ed89e708620f962b387c287c720dc11b8045000613e427d87ab033e06a41f283e3189a126c36a8645094a109c44f880b15d91eae1d48837046e000c27d83f3070e219c36a86d70be61eec1a3800309f6153413e856f0ace1eac43c486789f2000c41b888507e60e1c1d48347046e011427d888b111215342b788670c822bb2444c237008a13ec00b85371111222e27c8003106e22141f98387046e011427d856b04fa005c444c89f1f1e219a442c5f5094a06740d08b791899219e41b8237000613e427d8427094a06740d08b79189a219c2b585670c8221e63e18ab090cf) (ReplayFast.packedGroup 6 0x2b1609b8d3095870e2476444c189821c42560c6f321712af669f83811a892aee1c1838f1db12ae636b86b48cef18fc16346758dd640ea296c6770cea14b2168c63505a2194255aceb50d163a62550c6d50d692a5e67d8f091dfe0ef478b4a838de20b7470e4a7f80921b6a287d0490a1d29ee09388ac94ef132c4de4a6785060a6a527c2dd23d5292e184902a85db17bc1764a3f881a105c06083f0947b0e5c7f34a3b8c7e19aa519c6790dda1a7a513c63f228d220e0d186e49013202410c820d1b6d20266e482071c411d662b191f08abb18fc16142ed81e60bb414087591ff114f60a882fa8a6b1ecc1bf838b1e7d109627f84fd08490d160e9855d0b5a44f47e343438ac62fa2042c8091d9900863758eba80330d0c010801901090d0e1a2834311063e1c29a853d0b4528963758de48d8b012483042c185060b0c16086d50d8926862ad91b6933f471c102927693273a0c5bd8dc8931f3a0c1df8e96930b1b54365866a93031bd49334973947e3ccc6d584491ed91f5636a86b2842b1f5410a496b8c561ae24b3d0ab0fce35cc074433983260ce24abc1c716690cd60e3833492930efc7a349479ece3cb42238f729277064c28f493981963df2498c28308450b9617283328ee306f47ea8771056124b64029102925735944f7491fa2063c6413148e98d5a1a9c37248e785060b220c1c635030523967918f6308a63672471cda108923d6a3eac7d523ae3e92470c4c70982283a46ec05f2491236e0e691e291af001466645b58b6a16dc37248d1824a0b5c892481190220cda465c52f16b122d6477826d154d22a6801854d0b76098242dc85b121122964d28a9b164a487c59448a38d461a9c237489f8d521ab4237489d8c7e452244bc6f50cdd22562da85bb20c122363128570911736644458973061629ea445c305231522260be8fd2910b22146f883b71bfd22161e283bb1bcd21a6881929710d121e613688d490d7065c367826090d33ea412f48678df641ca432cdeb1c1211246c1485b916e09b44934429885204b434e48498bea10ea30ec6130c3a1532423ca1b11da09b4552484191be21045054843a2063ea2420c26d153520ee37c8b44907320e4108821d1b7520e670a82051c8920de84a8a9a906b20d46d882111bdd20d610e82051c69205640a821d040a38e240acdfd042236ca407c55f1475202e407880a9023065c131480f84d2099c465480b918e09b451348099dbe0f1477747d5843a38ba3e6cb7b1bad1f161db83bf1ec11eee05387c88f57025c12347a18ac62eb23bdc6af258d01ee093807b22991d0637d863d0cdd1c8e37a86b30daa333a36dc0bf04c51a7631e8480892b1bec90443e78c9248b21b6c7a106d90c362e08495076507565af9027075d027604e83db075d069e231926c80271dec1eb8f8f0022004c3e2837882d30f5c1bc41238d1e497a089c4d3147a03a42e48731213e091a074c147061205aa028c2cf2195003611191f8800b07640d381a9033206840028c3922ee33040068cd918ba01445c98293052e2efc0b48ceb040e32042b08c2d102101465df8005187245dc660800d19b2111462e816301e207640d381a90332068401a81131f821c8c3a4880f190233ac14a8169040e455a006cc5d0f5633ac0028c3922ee33040288c6f0246339434c80e917262efc2f4844b0019048e0288cab18dd03a665c853320a100362b080350c1e45947e34005977e09d40288c6f01d2003400291790545001662e8bf505da0144637834303b21b6c18e86d317f6118c672835b024615742d791790a5e14dc2b483e119d6337c95f85eb0d3215dc4328004801b003466c819918ba03a45fa82ed063a06841908b9302fe058c1f38966801b01446378809001a00c40848cd903321b4c28f8c5d01d22fd4176827503b21b6c18e8321063633ac14e86b50d360b2c5128a6714ee247c12586f30bcd003666c81990da6147c62e80e917ea0bb40ec81a70db60c740d481a1001a05a414c8ceb0d6a17ac3ec85610d361d2453b87f90efa183c262830c81d331740288c6f03b20c7419091a7193a03a401a8b93048a09e467285311832157410281e30e8e3fac8288cd90d3a3eaa074c321063a469c64e824519ca16b419f8c5d04ea014463781d903aa15740748fc719b21d343d58ceb054617ac3a085772306337a3d5c05122f231ba028cbbf0f7630e462e87ab00720144672834b03b2069c0d48199034208c41228bf505da003414c81688f571eac67547c38aca17523d5cbbf18ba0144672824517ea1eec61c85eb0072158c3ec82ed0e861d241a08f9d0ff233047fc8c9d0b7246248be87ab187e33623ddc34b00ed01460288321063a469c64e83bf0b5a07645df8c19040a2e723d5c447089a33042478cd88e7b1cf4658473f8a0e430239ed1170e610a2e2fd8290830b14cc2ea415790d20a2a06dc157085a128a06ac0d5030a036a39cc317024a1cf238fc1d916a2083c5cf46c5833a0bfa35fc6ed029212fc18846bd8c860a1c164468b877e3e62344c6fd05ce0cca343c213042e1952320c68924ad18b60e5872c8c4715541c7873e8c3702fc8bf8261035a17848e84615819617e48a8460d8c4211ca2f9c63f0cdd17c624884348bdb07b489545e7827e176e0dd90dc84ff03cc13f45478aae078a2a2c5b9076514660dd92dc89bb)) (q (ReplayFast.packedGroup 6 0x26345b88bc3095a338c42f8c89009e068c7c98c730ac6103c066899d03d1068e65a8bc316e226342568ce310be32247c98c73134614142848fbd03462aa24d1c5050a120edc648499d84363072256c5030a12268c111855703d20334256498d96e2141c284898d1796338a4c6cf931319265e62d8beb1851265601890bc931b217c4c68c8893232fac5f1498d96e20e0c639496f9756320a42fc5070a1200b236cc03718a515862b0885e896317a42f584b117791b46283850518622eac64d44bf8a0e14146208bab19a512c65f58ba6895b236420a8cb4877325bc4c642118422082c5d141a387a232820cdcc31186e0f446174081810212ac0cd81a307722f7425f43b98db21b4495a408181020ee4255819b034612c40bf43b98772140c28284ad15fa2c1c25b8aec896312ac36c86d10a0a142408d86b7175e2e6c62f8c73198a2da465044ad8962130c2568b0289632bc42588aea897f0ee4281850512ea2c1c57e84bf132d25d64ba899d096226524bac4b309962c0a040c3b90a0a02044ba84c5260925d64ca84ad13210ee61dc875197ca32821dccbe50a0614241dc83bd081a25d43a849a3809a013c1be4975995631a23a8c751078e0f0464a475199520ee465e40818a06141404089a3132e12d44d540818a06141462a808115d911de18e85030dee1a141b741f18c6e43fc5e484770bde1d440f84711898e1c4230ac5e30a120c8430a496f92de25d25e7cb1d168d2f2631b922a86070c1c8d142ff85c20bfc94682c50d960c0a5dbc4c70f192ece31286170a992eb6370906a973b03c4224842097270c041484b918c7a19aa5c7c6f121c52d4625f8b50971b019c77a412382ba048a5c3c6f925692de68c483b30b821ada5b3c0c90055207e5a48241103e15325b0c0ad014e2bd25acd1fd202d2d56213911309be49a25a8c149200a2d368f391ea8a7f1b841f6920482230f145bd40018002002c088439987320daa035c53f0b0215fc035802a91531a0c359475389b2147c0ca91128b0716040ed85670cbe3eec62685c30a9915e62c085a286df160c95840578af2015c125836f0ea607c200cc0191151187600c861c9693006496b4b47803244120c6c01903190d5600c835487c300641f04861803221820adc01902b52d1600c9278829b00640a64b3980324be2159c01905652cd600c9090966300646784b2d80323c72590c01921e902ee00c80ba961b00645864b1d8032400a58dc01921cd2c5600c908c962700647bc46bb80321aea40dc01910352c3e00c8fdc960300647e54afb8032359a57cc0191f152bd600c8f8c80570064015454d803215321d6cfa903aa0eb480345cd99d231cc2e68ca08e671fe47e0873295e717ac8b3488387ce0ba20d0c1a111051a860db86a08a2714cc2894a25836e2892178c6ef05e1122e0df848a947b12ec51e46bf86161afa498c683240509ee01c827a8dfb0b8c49842e58dfa0b922f8c5fd0be11c7e5aa871e95d318e49654a478de645a2001c003171d29060018c129233000c63348a780062d9a448c003197521be0018cb690db000c61a48638006311a42ec00317d9215e0018bb6909f000c649484b800632ba41ec0031965030e00c8249055a030a007c4fd001d1ea616992288d431bac35045138a76492a178c2d70a250bbe1a587a885572b9456c42518362419a127c6ef148d0706376921883230b748ea4081899e3a2a03fc1b11fa90096378921a802f212c0128ae9209e005c03f82ac802f20f40128ae9002e07040df8080802f076c00b8e1b03ba391c42b8c0303220094574886f0de6417c4534191855a093c43182f104a20bbc00b802515d20c64155886f10ba42140c883f320ea229a00bc017109702ac01247f581823e82245c26b065d005e0128ae9209e005a040d05f10d901fe040886e805346ec00fc2d705621fa200bc01703b6195c4274017804a077c57482ad04921524014801f002e122c37a8621205e0a8c08d843b00fe202c0ef81dd1a6237247248e591d563acc01885611af90206135883c804b0094427808115d21bdc0ed853725de214229bc5370a7e168a274c6f72169064627d82ad0632077c0ed86f320ba1e243c0819109d21fd2040cae9010243240124081914e218c4378081060a212a040c6f3109622440a384c90101218e0ef81dd15d22464431489b87863bfa42bc2ad03be076c0ee8e4d1cae092c71447f780063162274c6311f6110c61048d2a855b215c0ed81dd22fe0ab2109c2131b6d0ab61568857086213a420942ad9136213a155c2f105560ab43fb489b90ae10c48df8af3148220f41fe889a9483215c0ee81db04ba065c71e848b0e5a2bcc42b85ff0dba44440ee81db04ba02c48df883d10de217413686f3059a290403680d895e713a44534265834a0992218c0cb0bc610c2274c857237e17fc01286cf208613a4574c47d1ab92b9e6b98783064d2b8e34186b495c3077c0ee89188f63073488343d5836e3f5219cc1b1226a448217fc6d50d9a0ce417f41578032055a1b1c3630f621f2c1ea86c723591946421917e856318d4092872b0eda206409e82b10ca2042489d4ad58b02408a569c0370abe45ba194c17d0132421a045c6ed01160ca2567cacf21a63a641db8e84959f3a5475183bd1d01202e4058dca895312a4251868309ed21e6549887913f1) (ReplayFast.packedGroup 6 0x144ce4009801244a24d5c9a306fa057a4d1c0e701be01524cec89700b91ea6190825f04c201843d4420180c20802399c01b0e65265e37a82a6932325747e789ca8f5306b410043d587aa1ea43f4498d83a20ba415d80548e670044399473f8e7e19142a64975a0c21b3c8cb496f81fe405249eca9b129a0b3c52948f988a6114479648e99a823b8c1c48ed4912f191c321854c90bf092415685e10bba06348c6482f8dea0924156865b01121872408c5c100b9203e8a9847285432ecc15047fd8cb6198402e47db8b7615322c1c5831df106a600b8afb0ea106660cc81a901d51ee6788844f1b211e666938e55071e394a3cac00500a91e4e59c86688f231d4436a88968eaf3b143ab8d4a8ec312a42774757826e364218bc1eb03b2015457c83168ea3188439dc6f50d651cce00e8b448e4b067c0cb817e8e1b48343868d0f072237ba386c38b071a34620bdc17b02ea0152383c02f23951b961df8dda84230d4c10882a28db30c8412d85810d751b4610e821b1a9d1aee2cf86959672066a338c6f91021186e02685771731183e0d682028bf703e401545f9a5b2169a1fcc3f90a0511fe57a847e8b9b399c6eb82051c59172e6ea8e63040a38aa2dac20d043236d21fcce1320de099c8fd83f9145d08b6116832e8b5f0be4121415982b216ae0aa802a82230e3410d81108b07352c1c18f008a870ef41e1844d1e9514a63fe85099cfa3a741db8e888a0f46ec38692cc8a0b0c043004083978e020a281c9ef142e23041fc8bc714050bfe14182fe89f315948ee44f189b2444c366851e87bb11e4248849300ba00041ee44ed80ca018402a44dd871e088c3d044bf8f4610e2258c55f208912b634286b489131bbc9038fb311a10d2633d83090691121e12d9200800300045c6442f8002160a1b7c00106dd101e00085b4876b000447443a380021372145c00105150e86000861a81130004044437d80024a521b5c0010bf10d4e0008c4c867700046cf431780023dfa153c001261d0a06000903e842300042fd41f38002448a07fc00101fd07be0008b1a83af00047f841ad8002407a0d5c0010d75068e0008f388337000458740ef80023eea040c0011f45017600086e480ab00040d64053859629e48588542807f06d4182893d2059006600085f92321003e59c866a801700045c68378801323e44ba4001801210fc000808119ba140c2828671172d00260048ce3178600fc3a883f318f612b45ef81a30076318a004c751007e068c284918700120dfc64440099786349401f400197ca0024677800b01e200fc224898d006e1d440408cdd00020f141db8ca90fb6268c0b081f312d90006650803f0016112401b898d06a61e3c3b08f910002159c28481a3230e1d441a581ab19121f5c5ef81db15aa160402e82a704fe30f42fb80190b9a2f0a005c9ab00131d4401f800b00120f141db8be5001e1b42005c03f0abe263401b845306ae1e543fc87990e0e18142784009801200fc2af898d006e114c1ab87990e9a1e3c005800f04e22e9a007c03f0abe263401b845306ae1e543fc87990e0e1e3c3b080010b1e217c0d1806d0a06141c28285eb101e03bc56985ab0b960a04969860f062e121c0d886e9001e3edc3508b2a80173e7c7c88509034600048c3898d0ea2141c28281df04ea2eac25f8c8317361594368819b0fae002c5ed85bb15aa1604143854c801300fc2af898d006e114c1ab878f1f3e14240d18001230e015400481d70b5e014c5f2819b8ea20fcc28385050da236bc0cd83d112dd014e01f855f131a00dc22983570f2a1fe43c787610002163c42f833b0bd6203c07785ab25a6183c3f986e903de20ba004c03f0abe263401b845306ae1e543fc87990e0e1e3c3b08081001217ac40780ef0b960a0430781b10b51002602a803f0abe263401b845306ae1e543fc878f1f3e3e4428481a30002461c3a8800b076a1b442d680530c1e14a464483d1074600241b5405380a6015601f855f131a00dc22983570f2a1fe43cc87070f1e1efc000858f10be068c03680f10bd23f4421787250e662e7496981b10d2a3eda029c699132d002e4c88bf28003338c0008ba5076a1d441f9803f006e267463f87931fd61554674875717f10006554800119c6217c1088b410ea20fcc01f803719c6267463f87910f721e543fc878f1f3e3e442aa8c85131a0df424484ed07a22f541b584b10012002c02a80530c1e0e8436c8021080d00063a883f3007e00dc671899d18fe1e447ca87990e0e1e3c7cf8f91190a217c4c68221192e082c1be84ed07a20dac004800b00aa014c00083a10db206c40a481a300da13e45a1873a95532ed4671875107e600fc01b899d18fe1e447ca8c85131a325c60749ab810233746778bb91989268e3a8803f076e0f14282850917a22e6c5da499d807e268c3a8485f90be2f0a4c6c03f0ea2068c28385091319217e3a8803f0346141c284885f131b0dfc5c58c8890bf00fc3ac874b0f2e00dc3a88fdf16f6217c1db8be51951217e2848505010233745cd803f0ea21e845bd843f08a60edc5e28cac89e300fc229803702120d2c0408cdd0a06141420c8fd1085e11b427847518a06142462b44ad807e082c3d0405d80ba41ea01fcc73034600fc98481a3095a310c2848c8919d232d46458750895b140c284840c881f14ec29985a28347))))) (q (q (q (q (ReplayFast.packedGroup 6 0x126e639849b010e169c924805f01ca00ec6318c510a6a45fc9548ab3048a021224dcc7305d20b2c04380ab0b4e492402f80e50076318c0368c510a6a41ac88c873322fe20e43288ab30092091440a849a98e7021c924805f01ca00ec63185a7070b3a847578e8f0cae0e144f74c6da492017c01d808701ca318c2d389250b4e30fe32b89ee907300ec11c9046847f41ac61f833705461b343658291047e44da40ace3d10720eec40a411f823e31a60028080981f48f46074c6781022c52632c909121e099c49349659d623a0c1e28ea081fb03f44b24215842a1e846df485f90be1b6a580c6a3035a2c022f9c6fb0be530e661c89e298c308743d04c5d9566347c4fc4493892610f262dc5bd076525e62c289788cd31bd43344ba58aca0e6c8ee8bc690231be45d245bd8b7a204262cc4330d39315e253911918ab2b94559413f827e06f49314c539d02371c75490251b0d314629a91fa989b187c2394c47a1921752621c0f925e931062e185bf0ff90636330818c987f0ba41524c3d87ea280a3e1cc290f8530e62ca8aa48f271bd43c94c359852159461a87c2986f1bd435a4c358c421bd4007486990d23062574cae9169130c62e98978925b24b488c4c2f8ba2225c616c04907692fce17b8b6396c60a425a3c23d168d128631f89c685b70b6c4848bf313c50b6e16d84a0985314e429885a2984b3ea48304abf957e27a25b4cb691d4120de41b8a0a968b47043b18b4523f530765438ac115b12f8e0a88be298332d7c42991a697db2fb44be4c138c6a04948fb4a0f88823db24e7c9cf13ba46a450449cf939e27741838a0e96ef2ddc4d84a5f852611ba480c30b14bd16ee2dd92c6841b08344804b9d9d663a0c2268eac934f3be46908dde92f31bd45ce497192e2269c18389788f6719843d94a37936616544b148ed91da286a477c8ef04d228e2350c963143a285c35089d291db28dc13488ec981f284450e8a1724722422601cb3107dd2fee58e826297f309a45164bf5912a418402485d497e70b7450d4befa22a2c825f6c96304ce25a25f5cdc11a4239ba5a3c1f70a992c4e44b89fa92072664585830b152506162a081848cb711bc23684d90879126e41a849b1205063632d840703191c660188718932b088c4ca4b0d8dd22c32168c6f105a1055e57081568bff17fc5a345138a82144a2e5c0171625081e10385ca975306dc7ec44ad8df212b24b6c03912d906b60f581ac82730b6409c4b0d85ae32321d0c321074127de1849108938f497458649899b92348474147c59e5a3ccc2288d9487870f0c4c44543938e1f146f68d250a863d424e3cf311e460f1c79645cd8b9a271a48ac91513ed17de2fb8ba88b3b49243b1815f03ad08362ce820c8ecf0b8c21146d18da234341148de284ff3ee47c3423384661d9c13f4be99d4635bc10d8e0297cf0b1492e8af8978b41f46bb4b359ce6377410e8f0c909b1e344264adb843234c24eacd41043637521e1c9d507860f1c7694a0d941a277416e8904950b37543d08eca93fb13dc279849308d927ee92e8b3493ab3b9476583c91dc1271e0428bc49323374c72d821b1a7526267798ecf078a3b824b2c10100a924564c889fc841b248c1668914840f0764103820d173d25664fb91a913b1172e2e581d8926f132c55b4835906a271c185830513a920d64b289fb12b10ede71e8815076e20d20b6cadb156226247c48a8523d6134c86a816c801b3c4c6ef8d4b001a3c02490c6b9115213ba48dcaf509010c0e49b891b06062482536c30514d92f960de8922909b21344ac4be3813e090a5efd17505452f6e2e18bd7800a068a5eac049132d2f46897910b11a12f2e13a9120978b3b7c76b8ecd1bae0dfc5bd473f8e7e0172350c3090d412f0e59c92d4886337042188e1a975317d40834b9d96722b4c351805c8b972ffc1028ba8814302841d745b58b9616d45ce4bad89da07fa4cfcbad1ccd0bbe1778d5a851b267c1464bbd8452087468a4bb99a4a37225dac8090b992ece00b8bb2975f21646e48d251d052eb66a1821b1bad2eae18591a8974f00140774ba58d0601725d1c115023200aa5c7cd4b1e260e44785403d807a1d8c08f4b7f843e081c69141ad83b206b21a2c33f068916ce5d683e68947154c2d943a382b6128a0a6c14d07452926151843912e51ece32d87b294530c7c57c802b00aa04041644a0582b62dfa048ce231d46392c74c8e8501223a423d9c40717651dbe040811e84af07b412b405380a61dba28cc2dd0a3114d63d985351e360e1479749ff93d2292451449db8c8a1632481c90313b628145c789fe8323049c0c84b9d9b8e387c1038e62971320cc696461d802e1874359487790ee2e241c8838d1da12e2669e838b1a892d9604080ff08d9186e57c82e88b67085c30d43d19c822d9471b4091876e16cc04883d117121f5a524c1ed14912e6e00d81fa9733189c6024b9787ce48148354b8d9af23dd4706800d1e812e2e6e48d311d5e00347474b71826619244734b699d5e0e2c7414b4394fa2b045584b41834a3eb41314b2b912e0b2258dc00500b92c3e37786e91679157e2af85631a36385a583c35306d611b2581c6fb20ad2bf609b916a95e30ef47aa4aed8dba1b3c3354aeb822e00aa005c00500152b5647f89ed12b633dc4f54ad39672199a554caf500a929e631d8202933b) (ReplayFast.packedGroup 6 0xa7465282a4835704540d5460b931e3ac2112c219044a344a2f5c7cd1d99057e00e815e8b9b0ef474e4525a40a14922dad2fb042516ae8458ba88b4334246928d2c86ff399c5628d88847f267c11f899f044a0dfa2cecdc71a5e087c731454385021532109c21313c114963d183751e7a161c163438da53e0e346bb838b1ab50e361c8838d1e5d140e1df8f50893f006c00e87550001057e00d815f09d90b0e44b82c2893b49bc807449b8ace168223fc7510daa2602233c2f702bd0f8e0408764876f1844292860a823b047457543859dc635041118dd486ff34c410f8dc884272dfc109430389da41ea13bc80523a24ada11fcadb1a2908c62b385788427084c68a4215a59216ac17d420b8c421c8a06ec66106a60372103c7b91df1075e55b8a7d061625fa0b6cf3504ee3842071c0e312e22a7c1848a6282bb131c56f413f95022b34185898281c725c4185830514e5037634887fc810b174461840839d7a3cac79082ed1ca501de35486a3133900f69638701080d00ee924805f010e039401d803d0dc6020c18f8321063602148fd84a700ee081c61e91cf188901de043803d0642021418d9249094e47ec02f80e500761b8c041831f05d2193403b903d22a6457a03bc1d918de01dc1188bbf0ac609ec1a68299040a1d2461e87f91866458465f4085807a0c7c18d8085040e473c5ff4085807a2e7c924805f1812021c0728c1103b21b8c18f831b019a0ba43268085207a236c610820b0a0502165cf8c6f00ee08c41bf803917fa0a6461385eb1fda35ac2238c1f0b4a305201ec085010e038c92481d702e200f406e903d08ce05747dc813f08e6314209fc087027e492406e815d01ca021407181d702e200f423183e30076017c91d91c108ba11fc81e8cab18c601b41658b4312d6126c607415d810e039404280e32492075c0b8803d08c60f8c396875c827f0374924803b010e039402f903d18e5037604380dd20fe037410a80872492016c01d805f01ca318c1db8677027e236c24d85b5239e126c76f413f80764924043808501c6075c0b8803d0c4e2bb45a240dd842a021404380e32492075c0b8803d00b600ec02f80dd01ca318c3b191c105260a6424e872d256e08fc20786650cba0e147d7813f15ca3c2c1818469087a127c0ae870502d90c0e04380e501c63ebc924803b010a1cb40eb8171007a318c8e085cd048e0c0c498875105f21672181c4f302ba05b691e8834827f021c07280e3093a08fc3328faf238200ec63180dd2492017c0428293042a1cb41c28c291126075c0b88299059604240368b4523f62acc1cd80491072150c0b684ab148e04fc181423f810e085492480e3093a1cb411f449da492021c02f80e50b4e14d401d85a7042a318c71243b7810e169c9248215047f017c0728535076d0856042808701c649240eb8171007a10fc02d803b00be03946318763047e1944326872d256e189c33b8215081e42844898e5d1b7e386472f8e631cda25b401c878f1fda3e442f487d71cca398424e843c842b249448982148ca308fc042808701c649240eb8171007a10fc01d805f01ca318c2d38925042a41fc9544215842a397211fc08701ca31b446d92490076021c0428c6d00be038c0eb81710e5a0a4c16580dd01ca318c8e0823f185219748508ab1070a224c56785290b9b30b43e1438587d62e944348246847f492401d808700be03946394085847e021481e880f0b9a021c071823f010a49240eb872d07090fe61ff8a16870b0b2c0a2924900be40f404380e511b60e1484b843f22a602ac65580cd0076318c8c6885f010641bc1fc8bed094e132471e8f5d109a435c6ce8f631ec2115434c8035073e3d5a2e6d24900be021481e8c75010d021611f808701ca236c04243b7810e039401d8c63156647ec32883b68937315c57283ff223241ba1c2c08701ca00ec6318ab323f645fc3288245102a27ba042c087047e126c924805f00b6039401d8c63247602142fc8677070a20248e74385986a1732042c085010e08fc1c2849b081e492402f805b256e038c0eb80dd0ec60b2c3328663092625bc4b9872d010e492402f80e50076318c91d883715de446439988390bc22c6436b83e1247a273a249c46f092611b2042c23f070a126c924805b010e039401d8c6313fa17e433b8b451566244c1cd808493fb021c11f80e30e5a08fc1c2849b0cc61994043840f2492017c02d92b70156038c0eb803b18c6470491d91fb168a20e432885e10dae16741f089fd08de484a24dc08701ca492402f849a968700ec6318c3e870b0e1411f4ab194fa2d0c4bf8ab118aa487c5e38049156d0e16924805f010e039406e803b18c648ec1c2840f175e159c3318c031d422ed46004baf810e0394924805f21422eba63ac0e5007631ce6318384847f021c072823f18e6148c3aec323010e038c92481d7028a017c07280cd0076318c05590c922a6169c32b8385143627e44b18a1704e627bc58783ff12161d7486b8f630e8a1f8a1dbc3b713dd31ce043924900be169c072849b8076318c29a8c3e847f126c7dc823f18a30b6c003423f810e126c7dc853322a6425c055924900be038c01d8c630ec648ec03682e9047e492402d808701c6039401d8c6323823ebc28e86cd09b2239c2ce423f8596169c32b823f143627e45088909142e27bc95783ff22b9)) (q (ReplayFast.packedGroup 6 0x20e006803d033202540d58d0701050256465875c8107232c0c28203003a01840328887039206ac0f992ec801b00340f581d90332020c813856b08fa00f45fa829517a61044155817312763f4c567809482e70a541f592c709ce3e9c1dc8e74810700340cc85ba801b00f40cc800d01061bec1719235231a10248a19057100a1ea411c83b9055605cc5214083801a00f40cc82e91a0e091417681ab132a0ee455c8ddf157627ba006c03d001a1bec1719235231a09143d4400d833211f417482b503ea341c1229027240a06ac02082150772003421f808315722aec6ef400d8f76421c066800c810709148138bd301050bb685490a50a3d020e21f829308b20bb43d080831df10bb61768dde879f440c36d841082af055c85942ab93de2b6c4694291a04e2d7c49c41999586005c01e905f03d625e4574819903b20ba415e82b5052247ec1558b9d15950aae1da89fd110e22aa148c199002e2ba482f86f70ba2174c0fb8afb133e180c4ce84db13fa4724835872f086d09f61f990da835b21d442c8aca8333427400b8ae914e50636019803719fd00f6122803c82e70f3c59a413f9b863a1c1118d2c812705cc3de403d802e00f4055818d027e06640d684f707d6024c56541ad807a04fc2e9804917ea06b456186e1178e074615583f718a906b601e85d317ea04fc870900d0092063405580a9002e0b2c13e8ae90dc22f1c5e981ad059604240e892b90ec224ba0e8caab15922a044c18a690de6132401f413f831a00f4055801705960fcc20680df204e09f437081d10b2e13dc0498aab159a2b24540813f176d0746165803d031a0fcc206902704fa005c57481d1035909f642891fb13d627a44eb84c113d9074607380df015607ac0ec83e2831b00f428980ab087e0a440e88ac321c206642fe8185031a0a5462182b508de2e4c279418da5fa0614465801705460bec2b5818d04fa4b6c3fa86228bfb02ac06680170526045c17d8b15077200340348ac2852300f428990e1201a012431585d10ba6066400b85fd1146227c58382a3133a310c14845fd9786012421f80ab015202940668117162a011c2fe92fd0c462f1c0348b2a8c470aac5358c5521ee24cc9428b768bfb2ac491881e520b238143118de88b2f0614465856b04fa4b6c1f8451387e6103481382cb23f630720e8c1d1124902561dc8bea8127263c49785fd077100f656181eb03b2005c0498095007a0fac0d6cd0703590fae46587b3179900f60498095030a232c20b8ac303d6076400b843f0a2621d43708efb246200f446c820300ca0184443817b153e0faa289c43f082e409c46c83e9a462075e82c89ee83a30ee47c481d706022bac2798be907d102564658ac303d6076402082930356221c843859707722c640e882bb0405024e5618093002e2ba468382a3012a06b64e78aca812b228c44f85130359024e561801712f206ac8438093012a07ac0ec898c96ff029c056802a96cf3a0c3d08dc8807b07ac0ec82bd007a341a5a2cc690ec92cae1498bc30c362cac1744ae98d461aa430c81ac835707ac0ec81aa92f307ac0ec85d10ba625e45744b4397023f348c74b359b8239e46958e7116ba013c8ca4b198492409c20988d917a62cd46ee8e511a923c3478180310aae4692576cbed060a3a4c1338a2295d712bc264898695b709b45434ad5a04e48142e58d8b04b9180e5a48afb0c052b0e42889ee92db214456a4901818609821dcc3b912da2b0c4804ac586162cfa561c2eb06120ee255eca8715be0c2c4c54abb9a4a088c6a34ab99bc6349477e4ab789f23c9a558cd131a4a356252fc627246a2ac418082fd09e6297a558c85110692a8637081fb1f3601841f84a9f84fa11ba1cfc69b073d2a7658786eb167d03160628b66952b1e8479143e99e4a1e8470143879512267c408838706e203142a283e895131b3c55c4a7389ca1bdc883921d08d23b1c4cf8195022e1a0c33f843d26160dc452145138526144a536c0fd0515298e367858c94ab1b345504a43a53a10424edc37113b506b60d68b4887b733541ed4a0f8dbe12020bcce09088e383a0b9c17902e60152506c57d076927f618f85d3185d27862e985d10d4e1bd40248bd715a5022e183808a939f0a8c2828972931f263c788499f802e174c57d86b4928f2be416449259bba349477b48bd93e626fc47f89f1124a22f249dc2fd05f61b2c49d47d18fa24532497c92f128d26564ca888b131d26564458f1092db29b4544481b986e206c667492f925e11344b6492f941e3cca467c92f13d601bc467498f9e2a113477c45fd8602180417e82fb0bfa47f23dec0110f7925c6203877a85db38246de8df905da374236fc6d50dba1b7c39f496d88863caa282c50522e924960dc8b0c8b83170444948699d96111c76e468fa2ea1a3c30047558eaa08323b4c37506ee14e43b447cd8f9a2aec55e485f94aa0b3c54e484d85ae0b7452147d79a861f5c76643db87b6015241cc573132920562de8716819304c406448099a06114c6bd4029837a00a2051c0a310d11fae0be90868faf0e0c76b40c9819249023e6ced1158634f23dcc7eb0a191d8e7658b7b1ba91d7644381fe8eab14947c3473389ca25aa396c0ad014e27ea0e8c1d10e470df405746e3941a2a544a682df153919861b584348ca33c5477c84471e1d0d7e1af82a48c23) (ReplayFast.packedGroup 6 0x4fa1fcc3f913f106865af84f2813f027c0d085c30b5d223e5058dc5159521d66bf8f368abf157c6f9486b83b601a401543c7878e226a434d2ad1035210e44c840490671624242481f818e0a4240dd27b14511c4e71d805c8da71b4c87545cf8ab2173c7f7871286870f241a1481187922bc23fac8dd0a691f7e79b83911abd125e38f854c8143125c05047dba5ee2ef45e24467813e119a1fcc3f913dd1ece61c8a868f5f165456c47a980aa03f436e47998482091a3bccb891066343c1028d1c8107020c90b4761800a08423aec7df11e116760028352844b167411289d486d700141b5471f8d9a298a125cd9d04963c8c2248f5681a706fc83180d2870b1eec3f5422b870a08ac6b882211a2508ae115821f1c09074657281d08033221c00c46df83b62ba236ec09f17e5128617184a08db3005c5fd45df8bbe276a35dc50b15391a9e0968c588bf7077c2fd41f183ba1f6a094c12903e10ac616b82b08ccf10fc524466581ce26aa1ccc1db0db10cf619e8398827306d409c431783b60c5a311c09916f11876570881e87c3005c1f046038dea1872132c287112e0b1c58e82648bfb0ccc43583308bcb37546908eca8b931bdc26d8ae28b772a144348ee68b2f44540fa86dd13f5162636686de8b0b255447b830b124d151626c906c8a272ccc18589a889f30c144d244f78ef23a7a216c023020e10b41d944f3900a24e455044c188322d4225ac92b1d4111f658e82850bfd11be655800c85db35941764437916a28721e6d07900190dde6d28f7308963d9a1aac8d91d410c867ae8f6308863d5a18ec0050501003601d800c859318d409291f484972a5470041fd800a0f72035c00506dd006600b872f06a9003600c800d051213e400c9171001900660068019156e0ddc00cc0190f8601ac00c85650af209148bf80e7015607f427c86650cc6432400b85c907362fb4632824b13c2147a125c1b1094e41bc264831c83fb169c00c40859a723af41c18ebe803301ac00c862d003201ac00680e7010a232c0fe840b04960dd47c3424b8df618f4002851f12e2199a0fec085119601ac055824500320fcc00685c9081a409c83784a717da291c0db84c90a221f9c3d783cd106e3bec52f92a2810b01ac07380170032174c2e880850dea4b945694085801a3e1c122840d204e006400b85d10bca021200cc00d003201ac7f186cf048a418486488cb05c207f442889bb0f32092c7218e33071e348a00cc017086e01ac0068321048a02ac05280a901ce037c174861b063e4a8c445812305060bf42d986d50d961b5c00c82c916863e1a190c01700d60c8405f889505d20914073917f258e07d46338d068797420c11c90a2863b129c1f9831d20de0e541e5850c886f00347c38437001a4a8c03586e1048a005c2e885d305d227f474d8897002e214405580a501522fb4576861b13ca4a4c1648f6f0526058c6d344378ba6091456a43f791de2872035c06b001a2adc0358417001a159427c839b1fe615e41e7880b05110fa623483e9087901ae1fb806b1fe600344059170810b001404241ada04e06b21fbc3f706ef0e3400640c7a50e031c065837687ef1044122902684530c1c4e941ad95aa481429791de80d7003420b838c801b01ac3e1800c80d701ac82f806b0dee00342b285a3073615f4114800d0b4e198c2b28579073601ac122825f03590fae6e78e27041234da114d057000a0ed20d6c72f1fe608a484e81ac84533fcc539872f035b1d940d6420f832e147a035c00d00d61f0a048c20f040a344a035c00d00d60b9c2d3406b845202ac0358017048a08a400685a70cc6199432e8c371512267c40d868304be15fc8c491fb063a25ec04892ad135a0fa458a431d81be449a035c245045200342b286a70d5a169c1cd8579132e1ea40d1806b23f61c7c4e48e7482ab19942d3406b95c20c742e88565048a0294054900d22fe06740cf90e102aa2c5403592ad0bca1aea1f4c88f08dd0f8e002896e870f35ec2238d748453105c17682ab1d4105ce42191a6801b00347f9817283af08a410e8d1682e700340b98fe30d9e4324465824520c20b840fe8ac282e70bb420b8017001a0c6c0b981d707d610fc1f441d7801a0b9c1c382ed082e075c629438782e6003408482ed082e0b847508f5f1e46380482c88bd18c105ce00686f9066e064c0b9824520190bb67c08f82842b2b543704173801a005c0b986af209e2ba414c862b12d905ce00682e1042a10fc0b98bdf08d905ce170904f082e0b2c08482ed11b22b0c49681fd154216140b942ed956248c482c88cd13da23fc4df895b099248fa10ac00d05c217442e980170df20cdc0cb8195209e105c18d821505da23641fb83e306e2283c36f8387248e2d221fbc92d07de3e6c56143e397022b0a176cea11ebe35b4472822913d508563e49086829b04640a64203886a25ca0ecc96904d2258a0ccc269146905ce18d81fd03f6162400d88110a89025604a897f155612e45574095812a2b1c25e8982812b12d42678986810708a410e8d0e801b0034561403d8526214a006c245001a1b8404181eb03b2066423e803d11960fac963829503fe10fc7d380610b2e02540e480ab09ce05ca04ac9ef23f60ee404a813e82e7104428e40959a4a3702041c083015600348fd8199119607f40ff8d070f7a27bc21f8bb9027d))) (q (q (ReplayFast.packedGroup 6 0x342a147d2f3151d005600a828f17cd1776055899881df0f5c3b4405b800a159c357877b25b616dc077805a87670ecc7a483bd1ec9176e2268daa8b9b0e0c95543fb87f62b2a17dc23905f6067c17b459b800a010c39145558f564b8224ed06b0dc22dc21b2c36513dd11c6238884d129911c642f894e88a3176c456442b885622e43ae444b809a00cc2aa8577071e166a1a2c58109390a06140866e8137169c04d42f1868a232417888ea868b06641348344888b0ddc22884451ed91086136883e880f06d4046439d8f8a23e42278f7280f30e24027807886cb30f44fc435983121f9c6b990d8868b26ec5108103a3761fa440c86ef227218d43438102867f153457d84070d6d03c67a983bf01e23cba0e9c0f70ec903c62e680f1034e369a078c5cd22f23ddc0788f6908aa425a078ce0b1ea60d64225839d0bd203c401a81d3067e1f8c1a287430ae61efc3818421008e11c41b2837b1e7d17367a983c11edd16ee86f80e50b75171e27584e30c01016607280588ae31a641db40f781ee15c439745bb823620721acc8fb06b11416187904c83bb077438944a5897214121d9c3c50765099626184a4825304a44db41df83be09922abc99f0d71150e0ee8b4680ef15ac03b45418c3e1ac2281c1cd09b249f2258c6fb0cde17cc53c44a5837a19d2215c1b1036606d445743c395261bb458540ffa206162c88c409da2fa123c2a0809d08763f8407f43538856218219ac3d717a5016e2b292990b3e28344654059a59e207402c805b02f508060d282c504010c6e1e485cc8233177408c430f817e03aa063c0c7223105360a6876e85ef433c41142d58c421bd449042bf8a8a1604109427b88a612c20f4c21b03d1087e10f8afc849715dc13d87451f2a158c102872084571b8412281ac8447155c11191b082331a042e3410f8a063dc2015c02b05360464015822b054a1aac302821506c2017468284e309d618043c8833502c20bdc4a188210dc63f3416a810f069a0f141df854509d6138c30088211f9a1b8c18d83611422092c15f841b120e285416e89de857f3d3440a809d057e05ea087c36125823f1c3a4877d09c6017434981611e5e3be46ca8f2b04420c3c0788a11064a043c20d826f14290bde2528d8f1d9a3ba4960827101e23f12115cdd70232138c275802b00ba08543c8833506c21b8c3008864823302ac82f8417042a02ac02e8791066a0d8482f803b0a8a24ac16d887706a500ae02e82150f220cd41b0801720be046408a817d0d7243148f786d3052e02ac05381ab02ee05c4396802b03de000443987071256208420983c311d2179210ac03b002e174c2e880a706c2017400680ad066a02ac82f82ed082e091410a8b13045618844108ede8457005c2e985d1014e0d8402e800d015a0cd4055905f05da105c1228215162608ac3c982a5053a208408d82f710ee16ea10ac2150a86355495482ab1cc5150e37a8b010f250d8665585430ade18ac1b04713963a4802384c6010545150e92a9096880b24448dd435387861d8a12fc00506a5017682f8f930156150c2e9800d048a0cd4202841705da15e412f880b18220172383c017018a0fc405182468a87150c31085a68dbb3a042948ea71b0e3a5401b91408b9f1b343ea4543848e1ae40be871524aa02ac7c9905f16be413c349841705da173c472884086a71aac35283530a850d860568360840742fc101466782fa1ae2320c5690af115c607a89a28a8b00ec0294515887e4054497450f8c36268a282c149206513c68bc901d0ffd12fe0f5825284df06ec31982dd04dd125e0938dd881b306e403886f105ba4bc406c40eb807603aa18fc1bd0a1e04f218dc31b063e2082249c7850e11070e0e18a91037624fa0e1c1c317c911f6315893088cf3ca478f83c11e490ece1e4894880bb169c2e985a30afa1bd402e86a30cd505a62bf81688687113c1a1431789b2109c3a9851f0daa488a17bc4bf0a090ae61b8848285233fcc174428785222e6c1d9428593da23fc4f889bf00531bbc014427393c631dc50b409b8156026a0f1c2bd0e25026e0f1827301be039c04d82e1066e029400b82a30ae2091c07e87a9162a1b745b180010f32190424b409b814a02a40f18273002e186c4d180a9002e029430d82e901ce037c15182471a0e489414382850572026c428881b08ce027c17b80c9081a13a42788515106a4a8c45a42f78cce124c50542738a960ba40548017054615c4683828708f9078e2a282a3002e033405480df01ce02947dc824701fa14bc2a7853104f20bdc58a9225062e0004174885106462e345c5870703c61d1c3af82728a8b0a8c05f92eb014a152c12382e90152039c84b8d07050a0adc15c81730db6440c33288690dae10342a280c6917b2e1450848b5a3f63614565407980f2404c4dc4521839a1482455c4e50d71183e02e82bd0c1d173e7408e951d52361c75385290b5a173a451c1cd0182102c075489f9eb20efc7a1489b87823c822b6c56d00192266543898b15ae1afc56f4135a346384a033c06702691ea60ed80fd048e1ea40328b148e0f382c6c18df50e0e3452251d121123900be01784a28b37466c2cd43b58b4e30a429b856507361f0c59c83b482f305e46f5489596be091a43fc6850dee1aca1b7c36f06f5170e43f8de88b5f3adc083413f9c9e30044ac40838106) (ReplayFast.packedGroup 6 0x245a071c8371082092407143a185ce14aa12ec0010f8d057e08482a4828b163c32b412d825a2c5207eca3101c7282c1ee8323055a038c0a286c5048a29fc0248157017e02ac0e686f709d22d143b0815f162a03f414d82a30c5218840dac54305d1051653f803b01560514211815b8b4e1f6a0a2d205081a4acc56540e387ba282c05582ad01c60c8c4a682d91149038e19180e3028a2bba071c1cd0156038c81a90a9084d051601d80ab02b605144d2415ba12e228c0e680ab048a3ea454b8acb0656160a0a2c0bf039a02a4052826104ba1b3c21690570956051457c81f502b61e520a2c1b5064624f41d0814502d635cc3c18813165110b605f82610d9e0734055842789ea147a195c0bf240a06b436d891f04720cac8cf4423a04e091416a43dd9536152c51843dba18a163419f43779fd62d6a04ec44506ee36ac2218da2800b001404e4059800a016204dc00501350a060028280867f001419f40f7800a03da0a6c00502990f56002850e86df00141b743cb800a183a1dac00507690f0e0028bac812700140494393800a29b21bec00507b50d0e00286608677001440a417b800a05ea181c0050605037600280dc82bf00140af432b800a127a17bc00518b50bd60028b6481fb001407e42e5800a3102147c0050b790a2e0028c2c84ef001439f425b800a1992127c0051345089600287fc842300142764001800a0002106c005051507be00284d483c700141be41d7800a0cea0e9c00503dd066e002819a8387444c21390ba834700140b88ba302ee00020b6c00504b610ba0b2cd911cee39bc6e083431cf5056626581b712cd04fe22785da80a306ec02841358d0a1d42083c00503a503a60d8921081b7030407540918c320206314854c80ab0f5409a83f300aa0204868809080ab0154055900910f1020606d822f026a0fcc01d808100aa041c295823f1229024654980e90c9a250c0408b05012246a206dc135010201541ea9027082602ac4ba80da826b01541ea81070bfa00ec1ea81071896015429590d120120204117823f12562452083c09100760154074864d128626444fc40db81d219344a180910076020402a83d5204e26444a1813e812300ec02a83d50122041c43c80db21c20f2a083c08100aa41fc17683d500aa17f411790d1201214ac048803b0102089448a40dba0fe02ac7614091810201541ea840d082e409c83f80ab04723b0a040c0550cda03a432685a718ba250c7764055800a03a432683d5002e27e40488879017e00ec17480ab01b62ab40e680a9014a169c30d865700aa07dc0fa81591d86020206dc09107aa21e405f80ab01d2193417489f9002e059415a81f703ea0bdc76180db0103001401d8b1501ce0204683879b0da1036e04883d510f202fc01d80ab01d219341748165056a0bdc76181f505762c144cc82cb002e43840528b1501b6409c1f6823d1282093c577811d0859036e1ea80e90c9a024443c82e902ca07d400b8b15017e00ec05582b505ee3b0c582899913f20b2c08386c51f5205b449981351856093c57784ab01b62bfa0b6cd4904363772083c09110f20f5405f810704c2091c2b692da820f001404883d510f200ec0558ec301d2193438081a316160ba40b281f5002e2c5405290e103862c144fc848703c619cc3298107022e2bba083c005047a07dc15a82bb0422041c68385430d2212443cd856f03ae05b20b2c0e90c9a27e42d38656812327e41ea854b05c2294401d8ff302ca07ac88188d9082602420b2c0e911aa2504582806f17a103a607488790d122c22074c3d50a9600142ee803b07aa0594584858f002e0f0c0558999161602a405282e509560bd455681cd11461bec1da8ab3041a27644918a8b036201d413b80e925d6298213bc00507e61cd439887a70fa60e4c546863d15ea246c241841907ba0a3a106c017061606d421185a90e6235cc3b9878304ee0cac57c820c8b5306d418583d501d205ac537814904720c044fa4423800a06d418583d5017e005c4a082d923d61e143c4872b0e6e125c0b58af7028a2aa217ac2e509560294054816516160f5405f80ab13320f0c58481c3160a2a4c17a842320c2420411785a914dd0b960b2803b01560b940d1899916162a4c18589f91bc2086c6a644238bc6074217ac1b50616005c855878d0fca1fc410687730f162be413b42e596062c2213bc30b06560b2c10684230dfa09d48908a6e83473cec58241658bba0b942f0805d034625dc49181b113b200ec58483d50d8a055c3108a7f045e09143a88ec314c219cc53e8641028e0bd403a87771aa634346a3873723c205920d1c5dd05ca178402e8b0907aa068c4ae827720c242cc11782451d86272c0a3866f09561d44339873c8cdf0b941ea827720c22c2412291f284ef012417241a385ca01244a082d90bba178402e803b07aa42cc7618991000a0b9458485dd07aa005c36d85810bc2418411e8695156601744cc90b314de051c761822f12820b640da81a3169619cc17a87750ee61cac3c0849720822bdc5828495172e09da2f0d0c905cb21e48278b090bba0f54295866305ca178411a925a85cb0b94338888725f517764fc84a780761f6a00fc01f00fd0f561ea88d517f227e21eac5dd0cde129c864894113f21a2483f8fe305c21b9c58581b1161229441ea8b048cdf3fcc25345e588de)) (q (ReplayFast.packedGroup 6 0xac02b81870d4a1aac27584e306c2003405180ab002e413c3d580ad02fa05d409f80810a5e14e429d880b105e02245e7861b052a19142d74081830e0d84006817502fa02b412387ab00ae1a9400b904f034e186c0bd81c3047a020406141c3a09e02ac40580a2834f0b9430140818bee02020c3c0a300ae02ac82786190c520a64392813f0db2202a09fc361001a015c12380a30156413c40586290c4218640da40a380ae413c10a802b027e091c67a8b5f23de1a0c42a82250c520a5460c81b5014504fe01580570532015c3108215048e029c635802b06c2015c827813f0c3218a4315829524a6121c17482bd0a8609e485b8539163607fc355801d10924c0a09fc0ab20be105c349905f01560d8402e82150cae14a409f8d65132504fe5b486dc80af015c015410f85da3a82050c5fb17cd023e81383ac80af0d84055810f2016417c82780ab00ae043c275846f09c604fc0508057021e13ac23782a30b8e1a4c0b0808f15de142467a8246827f36b402a80a703aa0fb44949184821f11bc35c405781420d8402b80a10546171c4b940a18cce003408d8c5e811f371c6c384f71d51016e4678d3080af1f141ce813f1b49009e1ee810e803305ec44340058ace16742a64003811e061c41e800319ce08641df8c9f2302091a001c01919b6001402d80028033061c41e81c30431001600c8c87107a02840d3806d0006023c0028c4f1782014c661821f172a0a5c61d87592326009a002cbc1000617d40d3808f00660284036805303ce338466d838f08ae001402b8ce70ad62ec43268759217a1d0c2b98f9f03e20e9c5fb41e7811e069c670838f16f6070e1de83c9193e0cd467340a1811e20f40d3800319c22f040e18cc30142079a0e1c0030386079e14c8b9483870e3c1a584dd087e113c0028057001a339a0c3c019190d023e0018c710ade023a050c4492626209a047cfb918e1015e4d088030409006600c827700ae000c6708b95084e1e945e0874d0532023c627401984ee015c0e18cc3107a33841c0842700321e7c21f844f0f5a001410e83a719ce09145fb40578006015c2fa80a10017005c596800b0a7215f446581870d462c6a005cb2d0ace1234005854c8143028467340578142070c66881c30006159c122857917e22eec5ec8057182d028601d81e7107a0c5c63882710ab602841e48ab2814310fc13881c300060d9c05083570f1e3e442118b6b08ae2dd21b3c00308ca117c664431783ce31c45b78271043a156c2118f910f1e20341e481c31986001666d8005193d09de0f38c7084e3079c638838316dd087628084ff0ab60efc10285271f3e0da43c791da83cf000c2b781c306b6116c66141c38006454c63881c3087e1124220883d172a336c0be81068387070c20f802700062e5414b8c3a83871f043ce8423034f00ec5b74059862e1b3402c41878ad61aa42ea4169802e09da02cc6cb0385009e2f780f3084900661c080270b31002e2db8ba68007002c02193110016010c1ae81a7107a002c0018ced09fa13ec02c8455043a2e546738cdb02d21a5c64f81e716de039400c81871781079e41e800b0026321c2ba800319ce14045a983891f221fec5b98c1a830f05840c387e280b3002c7c9805919c2079c6764059834e11ac41e805916dd069e41e800b0b7609c421f81a716dd09c684b800a834f08740058ced09fa13fc1388cc30bd2069c1b68c86843b002c7c98ce0834f002c41e800319da004c0d3926d087e327c66d8ce702d30f043ee400b801631c410e8cdb18360f2402a400b98e220f4676841d16de00cc0058b95076e05a43f6827b19861e3c2478f911f7a108c1eb8c8682d30e0c1c78c8702d23382005cb6f0066000c673883d19da10b41c1838f190e33842bf85a51986111c1b38c9f06520f5c073800a885b000c673883d19da1fb46618459000a327c5e083bf1a4102860198037169d002e050800a82d30f5c0b480a1081a145c000441d80b220f21dbc00319da339c5ca8c9f006e114c1b3c205100647fa138c45d24d908760018ce68433015460d41e18cd6005c59c4027804e0d9a0c3c74b0fc2135a001cced048a000c5208be11742061c0728b5700621f643a18f911f3e0e9c6068335181632ac2118c06830f000c5d08ced148209145f08cab085a105c6038c2304e215943a18f9f074e30348c485c922e5000e12284fb000632ac006818710ba215c48c886304e208643a18f9f074e213c5e99027142e3fcc4054187882e10447f990271015058e37d8b908007091427d800302c632ac206800d204e41fc8374163800603940b180550156091428084fd030e1b042058cab001a42c4500895f060217244e68113140d058e00182450a0213f427d8163162e13ec122800302c610342e487c282c73e4c006907f01ca058a001c24509f6217442b8003112200ec2b288a7043600c40f087431f3e0e9c42785b917a6311c0b1d027114641ba001c85719da1fdc122885d015202ac10e85470e861d2c3a48f9f0f7e1f843fc83a7109e16e42f284fd09f610fc20e884b22fa21bc34d84d7076e15840b1864f10da000c1498862885b32ac5d08c0700721f643a18f911f3e0e9c60683351816109e1c083668847140427f804f07060da2102c3bf262d015e28084ff040a015a1eec81111363cc2087c10f1e590b3675282d9059a) (ReplayFast.packedGroup 6 0x3ec297853915a60a140a681e3034605dc0b8801707061c7a0a6c1a501ea0b8c0a6806704221c7a142c01703a72d8400b8177076e4ada07dc0ab02ee05c444480fb10160f0c32b84b481f70a64018918d02ee05c400b82b30f2a46d413140318f7600c407d8889002e05c40bb8ba30346074c10892b306420b8401485a710a224ac142432182ee05c40208031002e2e8c108829305d2186c35e83e7203100c605582991112005c0be80410062006c04c83a306b900c608a8889002e05f40b881771746074c10882ed1a2238047858d6d1eba3d8c1908f5700620e7a1aec09905da0d7494d43b783c6068a1c3c3871ab50ece813840c813b24bc62f809c875b0b5c60943ab8022165a10bc21708950a0631d8280874f00a42fc42418d1a0902172c61f05c9061e01c8186802b008c00a41198ba204621cec029010d080e21f820284bf159c12f438f8fea0e32167c017179d05761f98b8e820b04141d3898b09922aca082c10502ba1a0c1ce850b09560b3c5c392fc859f0ffc02a838f128205741ce8105075629441678493071e0ffc082839d02ba0eac52889410a161cac7df83f887570ffc34183ab21da2bda1d5c3ff00aa25045c28bd5161105761d3815d07fe3cea0aec3a71316057449b43a781560e3a1cec38f01564a9426483ff13150e3e28582ec820b0e3c1ce83ff020a2bfa1cec39d155e04162598104873b12bc56b438f871e131c1ff8ade871f142c7fd41a1a04e068488143899d36191c321861c836f1bcc47e810d098a06dc1c0438384222e8a1c0c7e90fce1cac6b9813d06fb06240b34359898a381c1ac850c8217042c8b643799b7224d21bbc909118201c44f74251a15e0c2c86a825086db0544141882c86d71bfc7f143698c7a2d521b3d2c5251e3a6c323861c86c3105c7504357901e15a45cc835e86ab0ddc3a3434b9d86269a19bc41506a90ca62df8bda857710ac071843713a6258c26889f685534b145a4428b857609643ca427b8b6a42c2120c24105f9092e2c0849b02da47ea115c6630b4d088e31f92d105060b049469083068a3ff210cc03b10420b2c665891303db11cc7fe8c05081a3e1c3a086fb03ad04ae0958676830b260437a86210daa15f41f041838c7e27ea088ca1713c63a4c8d14105801a2662075c6ed075628ca068c02920fd03061f980eb01820d92014c0d1005243243448ff315b22cec170854b161e285c52b85ed1469036e37488170d3d03460148ff312a100a601486890a16072c170854b01a224d44a98909122e060c48740d187e6036c49940298d12142c0e580d105c22b7401483f301b60742014c029149903460de90c90d121aec068810505c202ac4cd903b0fd21cac52c8fbf1435041608283ff0d120b84014803b0b4e1f6c4e1410585c2152c4fc8a51145a01d40f640d1a1922c2c86486890d760b2c1ff8105213201d40688029143d0416864812501a30b8452d406d8dc23e6c1f7404d9f5217141be401380d22db2007c0071ad2005c35686af0ba2174c007828b112e2082005c03b0fad001e003803b1a85001e10c800700263bb42d3800b23ba3b5a005cdd701a23b34733800b1dde044476f856300da08fc1c185cd019a0132005c0131dda041400588310c260612082c06d066e3bc40688ecd1bae01b411f87590e961e5c3d0827b089a4ba46c785a51dd503460098f931dd901360098eed077e0f2476d8eeb01320f4c194830d1b1e2e9c8128ef080270134777858f00da001c0098edf1bee375c0188b5d0e961e5c7ef80d08027001c009838f01a33ee47664013809a3bbc0098e2d0b1e01b46eb805316ba1d2c3cb834b1d9a44cc4d08ed705523b6a026cdd7002638b411582231dad004e009835704963bba009c0130722013473380d1020a375a009cedb0aee3b7c0098e6704963bbc2a88b7310021d3438c8dd68497375c733824b19563b32009c389071e3b5c0098ecc86af0d5c10b806d066e0d2c2f54357877e0d2c76643379a860d2c19b8ecc8697001c7dc4337800e0e0c1c78ed723ba3bb219acfad0b02001c2d14261819e09820c6cb2508062bba01bc039031900d601b8035235d016626c8058865710e43d19174862f0c742cf42e58dea24c215ec6f10dda2cfa156c1ab0566098a143c8e114321334504412f80aa2622095c12f015f04ac58a4043808602bc65587aa83fb41ac7e681fd0c0216cc30a8b96810302043da427785c214aa138c28709e5087e0939220843b1a943558b1a8433015473341ed85be18d4468812503da483a10ac6f10bcd0816744868b1cfd07fe1229060827f340c80d8d74826340dc0e6840b0af61b3c05582350262210c195851e8263037c205928b015604c40e686cf0076169c29b840f108604b4124813f020e0cdc92d824725d610fc71d820503fe0a241dc843083ff07fc02a4205906a160c4f741ff8ef2222c2c18d511a4a1b9209fc1cd027e03f417a865a827f10fc1f1897282631b5c367813e825b4adc098812c83e311a41b583e883cf07d425040c9841a0a8a02fc06900be03220e1cd8308a6383a00cc37900c604c400c41a7938a091a0c3c0311a0105ee1d9846682eb4bac40540c98192103209fc567063a168a067c249055a2c72001c0030e71030e001915a8147000c0674089800643ca040c0030e1d015e00186c8805718643148b30801b)))) (q (q (q (ReplayFast.packedGroup 6 0x10d46ba40a3943a00344b1805f1416042c06c89e31212043400188c105960b8c4e181250222202c06580bb0146274a088ca1d02161884006896300be282c2e48a1309720b2c088868508de1d42088c0d913c6242402f8a0b143a00344b1810d000623040dc89d31d262b9c816410b81b22874484800300be282c4f1800d12c60b6c50d86f1021a042c1bb85e68217042c484800300be282c06c89e3143a00344b182db143606dc50b880b01760f3454184e90972284a085c0d901f70b6c00340d9943a1be41d08a1b06660b2c50e800d12c6017c5058ff3142e1314484810d063e049417089c28197055c405405f80be000c495808706ee105c6b6405f850a000c02f83770195017e27384e500bd032e01d80ca80bf017c4b140cb839e278c06589630392417c50e811b220208a46a640cb839e000c699880b13c6017c6a680bb82c2000c46081570841017e7f980bb1426136450e8ff30176017c50940bb800623044fc89e3143a0c2c0b081490352455439887730fa628f450180cb0bc6409c840822f1289017e00189f91fe6278c18588c100be274c81a880b1ced017e37681b30225000e00189e300be019e7f98a1680bf017c50e86eb121202ac4b181b10006278c83f862d143601fc3f482e10562270a02fc0032192278a001c0671416017c3d8805f01f6285c4fc80d90006017c34180bb0156019c50583230c561ae4382824505b60c04088405f8156258c033890903760c8c50e805f142e132c5d4921f0fce473c6b9813d1426048c4e986a10692292c19c8559021504f618586ed2261017e01d80ab12c6019c505890900be228c50d89f913de280c5278b830f1228443bf8059050d03ee055896300ce282c19180fb00be286c16d89ef034605dc3d88059143a284c2608fcc81f702ac4b18a1701f628741858a7681f7285c05d80ab00ce282c07d8285137903ee1918e930d0a1c1416d89f901b209ca05dc0ab12c6019c5058323095603ec09e8a17017609ca09ec4e509b2287435f8a1281f702ac4b1806714160c8c01d80fb00be228c27284d905b627e45018a1d142647ac8f38a3c81f712ac0338a0b142e03ec26f89f90007284c0f180ab12c61bcc484902900ce282c315829f13a6055c4dd81490fd21db43f881bb03a60c944858109054609d414189c30006093415740fb864602ac4b18a17095640a43f8878b143a47ac05dc13d05b5019e055890901f6285c02f8a1b0de20c8c16d896300ce043437b89f901b200fc4e980490d0a2c6c1c480ba81f70c8c48486f302ce0b2c8e780ab12c640c447e89d30fd21f9491787cf0fa603ec5084167850a24240dd90290156258c086838081f7242409386f3064640c407d904b13a6284c09191ce81eb0c1c89f405f82ce1bec02f80f482cf285c09e8007142e04f402f8167141503d650580f5142e04f400381678de6242417180ab138649ac4b1413d86460b2c8e7863f1302088c50e40f594160c8c09e88db039a415c90489ef007627e450181ed069a407400391cf03fa14949218a1080bf017c31689e280bf189c4f7832300be285c37d813d01ea058c2399209130a473c7c981d70015017e02f822319962874207818480bf142c00b82cb02ce02ac50889630c7a10a490f8a1d108a01241b48c2913f20fe438b846f1f262c548c2805f147d088e19182b3000e0c948e782230156274c4b1814714490ace1428323000e26f48e783070446274a0d1c2e90b4e068a00fc6e90362007a0b3c285121204f450b8127059640a43f4872b0eda29ec08482cb05c6189c4e182a30c6e42b209ec03b059624240dd88a3059227e45018a11027a0acc505413d93de242409389f901b2280c1b280ab12c6043409e87270e520d8c6b9818b02cd0b2601d88a3140627e437d89ef0596242446d8a430566282c27880ab020e49944b142b38df6451441482b312c62d3450e42b38df64514414850312c62874143ca3d14250a1606c89f8842306ec3e8808c83c7142c1fc41d392120c8c8d0878d14360b2c44e91ce8353033440589e313f21bb406c831083371b7c881401b8c721524299853b0cd2066c1cd81a88023004400d81f513f505ee750817b00a9068e66580c482fb15941a9414395ba0b74543400f94aa003c2e7408b8cf6022a017c4d30e9d009616e8125004a0b44028912f005e22b2094c2d70591045625d8eac81e743fc5e480f30251036608a800d02fa068c0a180d9099a10dc48688c3212e27cc043834d03a503660a1811503460a1c0be84ab120a277445f91431436078c4f5840101b1078e0a181a301c5050e0d18143050d074e0388d2c82ff05fc33641a3943a131c50b8a1d0976045408d8347142505fe0e38153006205fa0bec0ab022905c60848346822b258c08a84d31439045608a8171142d05de48488bd13c505c64b184cf1416258c25e8a130c5617220a6c2dd000d0456264896281f71294361821e81eb18fc31382e3228d031641080bb85d2001a033c90913c6258c9418a1c806302ac03380a7002e05f40bb80410062073c28f82e90d9a0a4c0d589468063105c0184067806205f48a184168063046c0188ff70062005c0e980fb053200ec018817d017603d41718f9300ce3c9c2078515159502ee0bb81710f2a222400b8041022a0acc06280bb10160cda07dc2990062010400b817102ee) (ReplayFast.packedGroup 6 0xfe209803e808f011c2b286b9048e14c4038827904b21eac2e7925b0a6601740258fad16960a8c02080f70fd62c8412d84df0125012e308911500e5011e03d85650d7212ac92d806700e215a4298854f0b02017412387ab007609e4124829d05460b2c08485a50fd603348648aad0696011c34184df0c0603f44b28651070e05e40f2821b0096286c03e831f12c1011e3f580cd03b62d7c27783730a520bbc08e804703d207442e1407b8aca173c03885330a622d2c30882470f5609e40fa80739a0e01044e340718aca160434285310c06169a036c63f201d019e320803b1e4e2e04402853f026630a42d386b922fa1a7202bc94d00ae028c00180711fe62a6a02bc0a3000601c454d88df00de01cc0368b2900ce2c9c02b89a5164a034c30283ac80e701b45948067164e000c02b89a50146237c4508a53129a01c454d82e105fe29c418481470cf601cc58f83a504ea0bcc3bb870b00fe19b45924073828e0c5416f806f0dd206cc319812720ee312403d89af01021c9c2ca85910b26181c05980b70ee6030c19e85b1029d01b60338003014625340388a9b00da294c06580a3000601c454d8b27020602e2036c2e100d9019e5778acb00ae26940438b250992028c46f84030006019c0d980730f720352043c003014625340388cc71535015e4a680571536028c038800280af02e40068b29010e1bac8048ff7129a2c9c8dc80570fd102e67f98b2480af028c46f81b905c202e2027c21120ee013c02b40878146021c46f40d3929a2c9c59285ab00fe29c43f482ff0e56294c3b882d7200203a2065d0710146063446f40a381462ca40698a9b0dda25340dd80cb159603f40718003065e01d43c287810e5620643b98497163e0364593888f0bda0504116865514a604840c481eb0c62239c1f38a7104ea03d206ccaef1596028c59480cb01a62a6c07180d9164a0734001894d03761bb419787850e56125c58f87810eb603f437d88db092a2c4482b825703fa294a06cc3ff0e21034e0658029000d032e16580cb20fe2a6a065c0bb1299028e4a690c91536028c05dc2d90005028e56590c915362bbc0518b2507fe038c56040b98562294a051d0c9153600344d2894d03761bdc13e90db0816290c07e840b162202e42ec8aef063209244a684ab09b62c8c0a483970cfa03845388125024e294c24e8b1e80e3237c13682d915de01c44d280a3164a100c38880ba814701c44d288df00de0b6413681bf20be2ca4376832f0f121c743bf80a31622032c0c580b51462034c1f980d481a7417c59481c90f6e14741f68b2309560e5483440cb85b2237c1368071134a417c59486ed00de034a05dc00d1651028e13681bf00de0fec7ed407185b2237c13681bf00e2028c38d8787215e0c9c2038b29060a2c9c538862110fe029e23780068147237c037826d01aa021e565840115dd01c603782d904da2c9437980d3031e414a036c0710006253416c806d06ce29c2038c52b153501b6036800d09f2396a036c32301c5015e3768313248a453413786330aa63f942ba86070ff63e547c887f30a5a1fbc2eb805680cf1a240714065833e064c634810105450186030807500e622ca030c8bf00e22412002c0050cbe126a02fc1fb00c201b201fc8d902f500f655a831b0409000e043890900be282c01e896300ce01944e180031436182431a803f05ae284c142867901b5000e484806513860494033803d12c63fdc4f191cf010e242400186ed06ee424a032c067010e017c5058065142e130c05189e323460b2c16d805f1416021c0328a1700ce00f44b180031fee18fc4f1911b10160044044c0ad014e1282032c067007a258c0438003118224240dc801724fe278c376806513a619ec14280bb05960b6c31f91470c0a185c312869f104a20ac3b9878b1f86202c06790650112052c50982ad068d02ee043867b24fe278c3768003118224240dc805f1416204c3c188070d3e07043028a1b05c6289a032d27f13c6019c01e8963010e000c46089090372017c505836d0246202c50984b701d601943048e5b05c6286a033c03d12c6021c484805f1416000c460806713c61bb418389d301760db409182831376202c509853d016a12dc11780cb00ca122c3c287810f9e1d6c12a82530d8e07ac10f8b711421019693086d505060db416582db05820b1403283450961032e00188c1016a021c484805f1416285c1328c770fca0b2c3ad84bf058102ee48489c3024a019c8e7808713c60c1c4e986ed007a258c02f8003118227bc887911d0e4e202c135876b0f960bec8538239223e03cc34781a5035a1b542428a1080cf00f44b180870006230448481b900be282c7fb8a1b0146270c16b8b7d00cd028e01e895712c500fe0438003118224240dc805f14162c3416b8b7d02120d1c50b403d810e242402f8a0b007a0c2c18489e313a60bfc4e192810d12286a01ec05f1416242400188c1007a3fcc50b813b13dd00f6484805f141604346c88161010e000c4f1803f13a6028c12881491426048c01e91cf1cb5028e405804125fe0bea01fc0871212017c50589e32506286c37681610f921ef4268810d007e473c02084a0810f03644f18a1d001a258c484805f1416021c50b9031036e274c1658367239d021e50e810b0c42017c50580030b92284c05181631422106c00d8377010e)) (q (ReplayFast.packedGroup 6 0x17a002c073003602fc00080ab002e011c05280a900aa0ffc03291030bc603fc81383ed2232031c028806903fe2c84117823d03aa2bd450280d103de235c55681af25fa26c453a8305028e01dc98a83c7000a05ac0338731225a2cf203bcf9302b90196039801b000201940e840738006011c01d801b00aa0ffc1fa807920de228c8448a98808f011c039807723f601e601483a70a8901de0238001007625ec05480a500362ab40e89103204e0fb488c80c7125a08f438b886b0c9210cc2404073808e006c1fc804701a247ec0008065839a0c3a026c1d10035011e0238a87009327bc34485a7094d011e19182aa805b00ec016804704362162023c8091ab500b60e18dea80370004700801b0002028c001401b800200ec6b6400b92e6002623680e28003002402480010c42011c0058017018a174403b400b8156002c02388f50012000430c86210c5618a402483f300360b2c1748247005a01348378bed18ca0d64071404d8002006c1238009052a188402382e90c52012430c802d183208ac03980e522e2182c0974047a192002200dc0091ad2000431080fa8003006c23780ab01ca037c0738001008e2d1404d40478152002400d800100fa01248648017014a0f540328bef0c3611bc35c804d0b9e02ac00584df04b648543708a3e8003006c23782470012039c06f804d0b9e005c02480ab00e6002c37a82d50ea2333c172832905ea28fc33f804700022c52026c009003611bc35c809921920c343a8809901ce11bc00b82470152186c026401b8186002400d818500f102165518b3b05ba254203cc60d001101462f190828013000c02880ab07e601e42a58009154e249c4be90ab0fd21f943b68773010a0564532823905f645fc13a828303d60abc52240858a96005c16582cd05b618fc00880af0ece1bf413a912114c9002604f805100f2152c52380ab001623d41f980090a221e343f287730109027e03c854b0156002c44591c5210502162a5801705960b3416d82d90c7e004447b8955015e1d9c37e82750945002602880ab010a01e42a580ab0016002481a888b23560142042c2d911e501e603c80e5047d01e603c82e3059618b402880ab07e6027c0428aa7136a28e458584c904ce31da042c08517562fb43888998810b2914042923680f303442d380510d7602ac07283f305b6027c05980b7154a1ecc0428405218e351403c86050212026a05bcbab13662fb428340b3954e2cfc51c82670a0d027e47b89551756249a028c0d100a101e623787c31a8901460058b3d154602ac4d8830b12a223d400182d923d61e043b980511a6a002c4a880ab13622b6403a807908de4bac53a814f045e0eca03cc0e51a750146055800b13622cf44a8800305b247ac3c087730f0a1cac35f8b3715b201e403a8497165e014452b812305c60e945e58a7480f3002c4a8800315b201d416c80ab136206c40728b3b0b4e1ebc07682151a8a18140848078810b2704543407da1920ba2039cf9300e501e6237809a8017002c039c0e500bb1f6c001402d8a861b6a005c00b08de0734098822b02aa30a420785a70a3e2f5c32e802d00e6093a016cf93026200b4055805500160dac5a091fb18ca2fb402e843f020e499202ecf9301ca102c1b581cd001611bc09881550b4e2f5c32e802d00ba2d048fd91b30302005c1658335025a08ac2af864d1852224c207805501be038c3d882f50a06196c348843d05260bac04280790ef2000a03cc34f077e2bcc1a08f4e805b002c23782cb01be073420580e5019a00b4098822b02aa30a429b85a71f26224c32e80ab014a02a403e855f00ba0a2403c824f15f20cd45a085a11c420f7c4ff8dcd10f6370a03cc02d0b4e0734005846f026205545eb865d0456147c2078c2900e71264123804785f2027c34886db008e0e6202ec25d240a0f3c059402d805a03943ed402d81ca017443889ee801702e400581cd0b4e0ed493e400b86d60394061800b0b1e203c0168017014a02a403c80731f0e47ec48981e7025501ce03c802d01560dac00b80c30016163c40786fb01be073407287cd23f63ff48e184730be60a04840906100e60e4c11e82a080f3002c2c7805d88164814019c657000500b6061800b0b1e203c326836b08160394066802d1a5239740198217240a3862019c0e508160dac061800b0b1e00b472f8e6b0aa234a432680cd1cba00cc2a28078805b00b443885f3122500b63a086fb1ffa075a005c0c306d6102c07280b7001600b47348eb901e22afc1ab8754805b002c06180b7081603947c9802d00ba0a24072840b018600b429b81310df60dac48982a7130a08c4095405d81ca39ac730930d1cba0efc559400b818602dc06f836b0816015405580cb02623e4c01680d3001647ec84083cf20c215e4125804707723b02016c02d00ba058a069c0a9014a030c06981830c7e47a42bc40d386d60b3400140cb80aa03c47ba40b78df60dac20580e507a602642e083b1075e02dc14782a70a6230a4281863d06b603bc06591fb04321f32065c27f122639a2061c5a70173151400140b788160f4c61240b3813e091a051c21b1d41024e32c861702da08041304087808217ea040c105158101fe31786ab0d4a0dba03ec43f023e216203dc1871f8d01ce313810680e3365c3eb8137027d00d601a8d8080bb159c8ee404b9f52) (ReplayFast.packedGroup 6 0x2d6000859a8167005c19f40b180020bc2057c01704bd02ae00b88328153005c16140a580020bb2051c00125c1026e00083f6812b005c2c44093802e2672045c00111dd021600088ec81030004843407d8002211a03cc00110b501de00b8b4880eb0004458406d8002202a034c01713cd016e000888680b3005c598405780021cba028c001116d013e00088c4809b00044754049800222ea022c001119100fe00088c6805f0004208401b8002104a002c03f000302ac01d801b0fb6169c00d802f00760b8c0028f93000220141464001807600047938044800b00bc00d82e3000a000432b880500a2013200dc00507f2006a002c00121b600042918004808b00840174005805e008400080450092013c46d802f059600142c281bb057a0cbc3c2872b1116000c1748075092e0a0c28983e703d608b451b85951589013e00d80450092240c1fa803b11462a62024c03b00022e3a022c00111b6169a017c02f008a0d5c03c402f805e006c83f804525fa0124027814d1281013e83f802f008a01dc0034049803646645844045805200be01781cd0076000428282bf039a030400d402f976a000a012c0250b02024a012c06d0689005642c805a801f012456f8021005219b45438935008a003c02b8017008e2acc266802f00b2181430b8625009e022c535815121d2153459c8003004a2934160801503f22dfa012c93500520094022404f926a0084014866d009d016649a8021005219b4543804915be1bb402286fb008e058c568812700b228ec489405982be1142024c93500520114010800f00ae011c82f898b021a0124543862102c62b4409385c915ae02540a4823701761142014c029126a013c56c804500b20e8456f4059926a003c02b80591316043426281bd04ca1f9c6b98a4b14d60bfc52682d3000501660228ff7126a013e05d8a86808b00a456e893505be000a014c021000d0096092905f15be013c49a402180420164007893500522b740128adf0042417c4c5846f09d22b5c0a48057097204340d882cb008e023402287888053009456f802120be262c23784e915ae05240078057097224d40868cc70c420b8c39d8a87000629343428139060a29aa010c02515be11bc165804700520b9c310802080532b64165804700522a1c0408e3e80530e740ad8002804b24d4165800f00ae011c0128ad9037a489c26187e91c7e1cac01482e705c2234c56e8003149a01bc468402580d200945434069801e015c55984cd126a0b2c02381bb0dda0cbc3c287810f061d6c403802f039201a456e8519056207045688a4d14d60a0c099815116e214f40f981eb045e0a2c0588253145501a649a802f05960b8c0018a4d024a013e0dd80470dda0cbc3c2872b10ce0004469806f0281009649a800f00ae331c01482e115ba234c0018a4d0dd218240dc806f0251008635c84ab1c7d003e051898b004229ac0128adf0612003a012c0250a5601f2012c0a3131601f4034804f15b211bc17382e112d62b7449a8a4d003e2b7a010c0a3131601f4034804f15b20bfc526808515be00841738add003e24d2010c07d21a228ac17f8a4d00d2021456f83310632009456b80a31316013c56c807d0396234c49a80b5024a0082042c62b0959003e0128ad70146262c0a4804f237a2b6404d8c2b010a2b7430f800e8147013c02380ab013d01f6023804f00fa027e176836080fb2a1c03e8935004a02ac0178adf1316013c8de8ad90de601a402389d114d64034122896a80d301a456f809b126a027c54380ab005d027e04d8029126a00ec21f804706fe08fc2318b668137013c023810f009e105a034c04f00d20266000841680d3013c03488d309d6262c2558ad90c56003a034c04f15b2011c6b08ea0801f003c8648a86801f011c19189bd18ee0c14165891314d6003c947404f81322b7c272809915be1bdc559851b009e3fcc543802515ae01a44c584bd15ba011c04c8adf2552101c3c4871d0e6e05241f9800111a64554182910701ae29ac0c990cd145502667f98a8700d2262c0128ad7008e1afa034c04720be2b7c273802515ae0454559404f804a2b5c02391451316013c2728adf0d7e01667f98a86809f45140e78935150e013c0178ade809f187c37d8025009e11bc455404f8c3e31348a48b911f2618e41f44025802e009426c805915be1a0c37b804f0a8249f430f909d08de064c2398a43050205f2027c04f004a016456f86f72552029c23e4059804a016456884d900d2451404c817f150d026649a8add0dd2049c02382dd02e21142034c935009e00bc543404fa39a00960128ad91ac20334034402591a600040688a87004a2b7c290804e804b234c49a801b004a07140a984e117b9013e00d8ad9008e137c34190c9150e1c1495381051c7d00be023898b004a06ec376869306462af419687890036234c0178ab2804b06ec37680470d260c8c55e832d0f121cdc385898b009e015c0128ba915b1013e2689232804b262c02386bf06461a4c44c83f303761bb455e832d0f021dcc3c288190eda1f3c395878b10fa220421f805909b22b442048add028606440278a5d00de1064012914b04664484535408595b2262c5128ade80fb00ec00090e080f3001401d800102dd01de00d83ff010901ce471844708a6366a034c04706c1019e238800680cb14d40234051a232))) (q (q (ReplayFast.packedGroup 6 0x440c02e881f007a01a40624029804e006400086f720be1ae435b86810c52005c0198057020e0a6c81c81f7005100ce35c86290dee1adc86291ef004e417c11d867f00ae020414d90390a8643ba013c46f00421ae200ac22b009e0a2400a401b8b2a000a00cc62b11560064000802f09ca1bdc2e4855714aa2a2428f81f1032a0ae200cc5d308de0d7a002c06d00890006000804b08de010416d80a6800311ec272800115de417c4cc804b0956250403a852316122a4c086805505ba0234378878908a21cdc1be4001a0be000400c80430009006637b86b30d020f9438b40058dee0004359867f08f613941f2905f00ae10ec06680c7003200ec791800505de01cc030401985460a9481c82b50076009c0014001800211ea002cf231b26363444f400180321abc00284e508c200040529184800b003c02f801b006a188435586a500723c4c602853500d6417c00c86af00b60dec00280c7007619b443b8875104203c4019403580361a94355805f180a188401c853500d6417c00c86af07160e4402d837b000a031c01d8007006a1f7c3868d570442013200dcc050d261abc00c86210035017e8bc862100321abc34980a5003500e62b3831680373c8c7a28e011ec2461401c85ad1f2e169c1c740198d561a9435786290c32006418e81a68033017c8bc800d00320194750401980361a94355806b00320ea400b405f80be029202ecb5f011d006e5af86af048d003602f801b07ae003402e86af0086091c05b85c5015e034a02fc6af09b6225202ec3d92586136c00d4051a602014c50d404f8012169a019ca671d85009e177802704122212018c031006501362a883551f09011601d85a706fe0114734400180aa0002025c6210dea013c614804d009e02f4025800d0c421bd435c847f026a0b8c06380570191013e310860d108a11bc2e7404b8012013c306846f0095013e00486210dea30a4025804d88de15940f0404b8e660002024c43f013901161bc8908808319b400e403f801201f201ec80504e100a60ef80a8803300641ba401f803a11bc336401d803a007a012c0991ac5007e01485a700760264655838c803b002400040118f56021a005c01d00da3fcc0048475010a0094008822b08de002c17082470f56090c41d809b000609a4026804900a2007c02240379a0e403a012c06d0012071c23a801108de091c5f1830300760a3400140118016004413480028023000c004808500a20b7c003400b800601b47f9800b0332013a005c06d1fe600240428003007e243c037800b016228841f983fd091228bc02f81448017000c036800b007600fc001890f00de352c03682e105fe4024511830903b1002e13b808a80130024344806c801300440048031006e0094344802300220b8c1519175001500de344801108de02fa012c689002211bc05f801104560024006802308de0b8c01d8299111a185c313829501a202b412380cf100a08f411280dd04c617fc0d287250d4e17c41a84009807a0094344801108de4bac01d82e3004619341238d4b001208f41158bb31bbe3c4c951883880130a8c872917500110096008846f25d60b8c01e86890046222c37a862104161d442e7925b115219fc1518025040600dc81c403d802211bc019c04101210096402857f2206018c13140239f26007601d805c802300cc31f80250c2e18940678011004600f400e82a70d1201e4306803b21521d5c044888a8067007402588050065012e00e803b01a22e64012403d803a3ff2012c473003b0074012804101f200f4480839b048d00f600e8025052e08ec11c80870756103c3084025803a1a24012823d04720a94313816d1766038c1958047203a00ec03c857f00e10096344803b1f2606b404f401d853600f43448041053a159c30b8025019e0b3c2e582fb0aba0304117803b003900f6310829c803b042400e811704f6030a01bcc4301c5009e1e883c5077638c2011c0411642008c050402188de00dc82f80b70c5630141158021006e11bc274889508de00dc315905f005e30141158005053218a430c862100b6009c7c38047007a1bdc1f88939032e147c35283cb10a2182c4f44027a0be0f5c03f90c3039e009c5778ec3040d00f6015802e806f00ec3158c0504560264010c38d004100160068004806b00dc0c38034800b11bc12380050c56301431086190c5208ac04b80a303ba00f435286ab043a05a4324823d0b8a0a44277804b1fd2064c254847901a5012e0368000807b025c002862b180a0a5431086190c5208ac237803d0d9642dc341804b1fe606d4441406986e224e2025d0c5012e0bdc314861903ba18ac60280b30096150c0d0403d88de0a5431086190c520a641158ff50d6e1bdc025803d00d206d460c4069814a02640bd403d8cae05cc881806d007a3b0c0b240058c56301414a86190c5208ac23790170d0a2d6442982fd104609040ce80ab16be005c04a86e100d2177c23b821d000902ce2ce821d017602cc1b891530009034e7c3802881a33e1c023409f813e3c9c02340cd910a170a065c22b0fb5027e017902700d90006000809e802b000400a40c780020e12048c001129501860008060809700040254017802e0242062c0170551030e00082ba8087000402140c1802e0ab200cc001003102fe00081748177005c1ed402b802e00aa05bc0010aa9) (ReplayFast.packedGroup 4 0x15c41f5401190b200ec8b8803b1a4a020c001400f801e003601d800d00060a940d58212801f002c00782970022169c01d80508023003c14b804b08e61f0c007805b0021003e152800d8076000c02982bf0ace168a002c01b007d0006000800f0032031a000c0050042003c000800d000a11bc28b86f720be0a8c43f925b00ae02d415b820c801b001423786f720be003493f82a3003e1aca006c00d0032038c00b401f80ae40e200bc019001e136c002800d08de173c37b8aef0676182a006c00f09b600640064005800a0a92006c70912e5001682f80430c52003c3528001001a188433686f720be00bc18b802b043a005c3248169104204640024017800e016c01d836f1f0e4aa2007c6f7001e1adc34090c3004e4932007c6f70052188c00780330d461b54000802f002e01dc1b88035003200a437b85d3000200bc00b80590686007c237804b0092019a01ac01700ee162c23786f725c60b1a019c5d3000200bc00b80590dee083c1f8400f802e01dc00c9079004e012c37b86b5007201ac00740178ba21bdc29d80170aad00a6000802f0ba61a0c2e4802907b24a4402c40298dee012c2e486830072006483c85d30ba2009c58d80930b3a05a43258587001f002c746800e804f000401384e90b92066c01740278002009c01485d1005e)) (q (ReplayFast.packedGroup 3 0x169c00540018002011c00485a7000a000c1138ff30cae00ec00382e1100a0092004c009000300046e4400b9c160006005801d00021f0c005846f0171002e001800b007608fa005c003001600ec01880cb0545002e01180110016000c0068295052611bc975917508da003c0058003001a0a54149802d007611bc2af807b0e921fe402780150026005a008c00f0016000c00682e30b4d003e0058003001a0a54149803b0cae00447e480d0801b00ec02982130b02003411a87ab048e003c0b6849a801f0204152400b801e11bc01d82950526157c03d87490ff2002c42c8011006e005e2378eb1007639d42d380030c9a) (ReplayFast.packedGroup 0 0x10012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27422 : (runProg 6 (evenMask 217) (s27422,get4 s27422 0) p27422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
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
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h44 h56 h70 h76 h82 h84 h86 h88 h90 h94 h100 h102 h108 h120
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z967 u84 84),(R Z5287 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2043,(R Z6356 u88 88),Z2043,Z2043⟩,⟨(R u113 Z2958 113),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4579 u56 56) u100 100) u120 120),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1260 u26 26),(R Z5710 u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2238 u108 108),Z6578,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3152 127),(R Z7524 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4928 u76 76) u84 84) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1497 u94 94),(R Z5809 u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6738,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3316 u120 120),(R (R (R Z7700 u44 44) u94 94) u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5149 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1821,Z6110,Z1821,Z1821⟩,⟨(R u113 Z2624 113),(R Z7043 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,(R (R Z5440 u56 56) u120 120),Z985,Z985⟩,⟨Z2107,(R Z6390 u88 88),Z2107,Z2107⟩,⟨(R u90 Z3004 90),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4661 u56 56) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5740 u56 56) u120 120),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2342,(R (R Z6612 u44 44) u108 108),Z2342,Z2342⟩,⟨Z3201,(R (R (R Z7547 u44 44) u88 88) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z512,(R (R Z5002 u76 76) u100 100),Z512,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5843,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2504,Z6772,Z2504,Z2504⟩,⟨Z3417,(R (R Z7743 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5169 u56 56) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1893,(R (R Z6179 u82 82) u88 88),Z1893,Z1893⟩,⟨(R (R Z2695 u84 84) u120 120),Z7157,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3647⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4090 u76 76),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u86 Z1058 86),(R Z5599 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2141,Z6444,Z2141,Z2141⟩,⟨(R u127 Z3056 127),Z7381,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4781 u56 56) u84 84) u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1388,(R Z5766 u100 100),Z1388,Z1388⟩,⟨Z2359,(R (R Z6654 u44 44) u108 108),Z2359,Z2359⟩,⟨(R u63 Z3235 63),(R Z7633 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R (R Z5026 u56 56) u76 76) u102 102) u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5886 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),Z6822,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,(R (R Z7789 u44 44) u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5238 u84 84) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1932,(R (R (R Z6215 u44 44) u82 82) u108 108),Z1932,Z1932⟩,⟨(R u113 Z2743 113),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4498,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1179 u88 88),(R Z5654 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2179,Z6535,Z2179,Z2179⟩,⟨Z3110,(R Z7504 u88 88),Z3110,Z3110⟩⟩,⟨⟨Z386,Z4889,Z386,Z386⟩,⟨(R u90 Z1421 90),(R Z5789 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2381,(R (R Z6679 u44 44) u108 108),Z2381,Z2381⟩,⟨(R u127 Z3260 127),Z7669,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,(R Z5069 u84 84),Z671,Z671⟩,⟨(R Z1763 u102 102),Z5991,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2550 49),Z6849,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3553,(R (R Z7825 u44 44) u108 108),Z3553,Z3553⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5264 u84 84),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2015,(R Z6295 u88 88),Z2015,Z2015⟩,⟨(R u127 Z2850 127),(R (R Z7244 u82 82) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z973,(R Z5294 u84 84),Z973,Z973⟩,⟨(R Z2055 u56 56),(R Z6366 u88 88),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2977,(R (R (R Z7278 u44 44) u82 82) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4594 u102 102),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u90 Z1267 90),(R Z5716 u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2300,(R (R Z6584 u44 44) u108 108),Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R Z7529 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z459,(R (R (R (R Z4934 u56 56) u76 76) u84 84) u120 120),Z459,Z459⟩,⟨Z1510,(R (R (R Z5814 u56 56) u102 102) u120 120),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6750 u82 82) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3322,(R Z7710 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z731 15),(R Z5153 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1828,Z6134,Z1828,Z1828⟩,⟨(R u113 Z2635 113),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,(R (R Z5464 u100 100) u102 102),Z989,Z989⟩,⟨Z2113,(R Z6408 u94 94),Z2113,Z2113⟩,⟨(R u90 Z3009 90),(R Z7321 u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u86 (R u70 Z285 70) 86),Z4714,(R u86 (R u70 Z285 70) 86),(R u86 (R u70 Z285 70) 86)⟩,⟨Z1343,(R (R Z5753 u100 100) u102 102),Z1343,Z1343⟩,⟨Z2347,Z6624,Z2347,Z2347⟩,⟨Z3214,(R Z7551 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z531 15),(R Z5010 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1628,(R (R Z5851 u56 56) u120 120),Z1628,Z1628⟩,⟨(R u49 Z2515 49),(R Z6794 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3433,Z7752,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5180 u56 56) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,(R Z6186 u82 82),Z1911,Z1911⟩,⟨(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R Z7165 u44 44) u108 108),(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R (R Z2699 u84 84) u100 100) u120 120)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4174,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1129,(R (R Z5608 u100 100) u102 102),Z1129,Z1129⟩,⟨Z2145,Z6470,Z2145,Z2145⟩,⟨(R u127 Z3063 127),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4835 u56 56) u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1393,(R Z5770 u100 100),Z1393,Z1393⟩,⟨Z2363,Z6659,Z2363,Z2363⟩,⟨(R u63 Z3247 63),Z7643,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5032 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5935 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2538 113),(R Z6832 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3493,Z7801,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5248 u84 84) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1941,(R Z6220 u82 82),Z1941,Z1941⟩,⟨Z2753,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z2753,Z2753⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4516 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1188,(R Z5665 u100 100),Z1188,Z1188⟩,⟨(R Z2183 u108 108),Z6544,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3119,(R Z7509 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z397,Z4896,Z397,Z397⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5796 u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2390,(R (R Z6684 u44 44) u108 108),Z2390,Z2390⟩,⟨(R u63 Z3265 63),(R (R Z7673 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z694,(R (R Z5099 u56 56) u120 120),Z694,Z694⟩,⟨Z1787,Z6006,Z1787,Z1787⟩,⟨(R u113 Z2570 113),Z6860,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3561,(R (R Z7834 u44 44) u108 108),Z3561,Z3561⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5268 u84 84) u100 100) u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2024,Z6314,Z2024,Z2024⟩,⟨(R u49 Z2920 49),(R Z7250 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3849,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z977,(R (R (R Z5300 u56 56) u84 84) u120 120),Z977,Z977⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z6374 u88 88),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R Z2991 u26 26),(R Z7287 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4610 u56 56) u102 102) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1287,(R Z5721 u102 102),Z1287,Z1287⟩,⟨Z2327,Z6598,Z2327,Z2327⟩,⟨Z3175,(R Z7535 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z483 u26 26),(R Z4980 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1553,(R (R Z5820 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2478,(R Z6756 u82 82),Z2478,Z2478⟩,⟨Z3328,(R (R (R Z7723 u44 44) u94 94) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z741 15),(R Z5158 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1837,Z6147,Z1837,Z1837⟩,⟨Z2656,(R (R (R Z7123 u44 44) u94 94) u108 108),Z2656,Z2656⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1044 u22 22),(R (R Z5491 u56 56) u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2121,Z6420,Z2121,Z2121⟩,⟨Z3018,Z7354,Z3018,Z3018⟩⟩,⟨⟨Z300,(R (R Z4742 u76 76) u102 102),Z300,Z300⟩,⟨Z1364,(R (R Z5757 u100 100) u102 102),Z1364,Z1364⟩,⟨Z2351,(R (R Z6634 u44 44) u108 108),Z2351,Z2351⟩,⟨Z3224,(R (R (R Z7559 u44 44) u88 88) u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5015 u76 76) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5860 u56 56) u120 120),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2526 113),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3451,(R (R Z7761 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5187 u56 56) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1920 u102 102),(R Z6202 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2713 49),(R Z7178 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4244 u56 56) u84 84) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1142,(R (R (R Z5622 u56 56) u102 102) u120 120),Z1142,Z1142⟩,⟨Z2155,(R (R Z6476 u44 44) u108 108),Z2155,Z2155⟩,⟨(R Z3094 u44 44),(R Z7437 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z372,(R Z4863 u100 100),Z372,Z372⟩,⟨Z1401,(R (R (R Z5776 u56 56) u100 100) u120 120),Z1401,Z1401⟩,⟨Z2367,Z6667,Z2367,Z2367⟩,⟨(R u127 Z3251 127),Z7649,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5051 u56 56) u76 76) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1733,(R Z5962 u82 82),Z1733,Z1733⟩,⟨(R u49 Z2542 49),(R Z6837 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3503,(R (R Z7808 u44 44) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R Z810 u76 76),(R Z5254 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1978,(R Z6228 u82 82),Z1978,Z1978⟩,⟨(R u86 Z2788 86),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3722⟩⟩,⟨⟨⟨Z159,(R (R Z4544 u56 56) u120 120),Z159,Z159⟩,⟨(R (R Z1205 u22 22) u56 56),(R (R Z5690 u56 56) u120 120),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2189,(R (R Z6551 u44 44) u108 108),Z2189,Z2189⟩,⟨(R Z3123 u108 108),(R (R Z7513 u88 88) u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4910 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1465,(R Z5801 u102 102),Z1465,Z1465⟩,⟨Z2397,Z6694,Z2397,Z2397⟩,⟨(R u63 Z3271 63),(R (R Z7681 u44 44) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u70 Z702 70),Z5131,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1808,(R (R Z6012 u44 44) u108 108),Z1808,Z1808⟩,⟨(R Z2593 u82 82),Z6866,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3579,(R (R Z7844 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨Z940,(R (R Z5275 u84 84) u100 100),Z940,Z940⟩,⟨Z2029,Z6327,Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R Z7255 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z981,(R Z5309 u84 84),Z981,Z981⟩,⟨Z2083,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2083,Z2083⟩,⟨(R u90 Z2998 90),(R Z7308 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4636,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u90 Z1330 90),(R (R Z5729 u56 56) u120 120),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2331,Z6607,Z2331,Z2331⟩,⟨Z3195,(R Z7542 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u90 Z502 90),(R Z4989 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5832 u56 56) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2496,(R Z6761 u82 82),Z2496,Z2496⟩,⟨Z3357,Z7734,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5162 u56 56) u102 102) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1874,Z6158,Z1874,Z1874⟩,⟨(R Z2670 u56 56),Z7145,(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4024,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1051 86),(R (R Z5507 u56 56) u120 120),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2133,(R (R Z6430 u44 44) u108 108),Z2133,Z2133⟩,⟨(R u127 Z3045 127),Z7374,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4757,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,(R Z5761 u100 100),Z1371,Z1371⟩,⟨Z2355,Z6642,Z2355,Z2355⟩,⟨(R Z3228 u94 94),(R Z7564 u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z586,(R (R Z5021 u76 76) u102 102),Z586,Z586⟩,⟨(R Z1657 u88 88),(R (R Z5866 u56 56) u120 120),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2530 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,Z7768,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z763 15),(R Z5211 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1926,(R Z6210 u82 82),Z1926,Z1926⟩,⟨(R u113 Z2732 113),(R Z7185 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4360 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,(R (R Z5650 u56 56) u120 120),Z1167,Z1167⟩,⟨Z2169,(R Z6507 u94 94),Z2169,Z2169⟩,⟨Z3099,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3099,Z3099⟩⟩,⟨⟨Z378,Z4879,Z378,Z378⟩,⟨Z1411,(R (R (R Z5783 u56 56) u100 100) u120 120),Z1411,Z1411⟩,⟨Z2375,(R (R Z6674 u44 44) u108 108),Z2375,Z2375⟩,⟨(R u127 Z3255 127),Z7657,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5062 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1737,Z5978,Z1737,Z1737⟩,⟨(R u49 Z2546 49),Z6841,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3521,Z7821,Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5259 u84 84) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2006,Z6271,Z2006,Z2006⟩,⟨(R u63 Z2826 63),(R Z7235 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3739⟩⟩,⟨⟨⟨Z164,(R Z4574 u100 100),Z164,Z164⟩,⟨Z1254,(R (R Z5705 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2229,Z6559,Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R (R Z7519 u88 88) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4920 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1493,(R Z5805 u102 102),Z1493,Z1493⟩,⟨Z2401,Z6703,Z2401,Z2401⟩,⟨(R u127 Z3294 127),(R (R (R Z7692 u44 44) u94 94) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z710,Z5141,Z710,Z710⟩,⟨(R Z1814 u100 100),Z6019,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2610 49),(R (R Z6876 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3596⟩,⟨⟨Z963,(R (R (R (R Z5282 u56 56) u84 84) u102 102) u120 120),Z963,Z963⟩,⟨Z2035,(R (R Z6332 u44 44) u108 108),Z2035,Z2035⟩,⟨(R u113 Z2952 113),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,(R (R (R Z5289 u56 56) u84 84) u120 120),Z969,Z969⟩,⟨Z2045,(R (R Z6359 u88 88) u94 94),Z2045,Z2045⟩,⟨Z2961,(R Z7274 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z4580 u56 56) u100 100) u120 120),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u90 Z1262 90),(R Z5711 u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2240 u108 108),Z6580,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3153 127),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4929 u76 76) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1499,(R Z5810 u102 102),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6743 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,(R Z7705 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z727 15),(R Z5150 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1822,(R Z6114 u88 88),Z1822,Z1822⟩,⟨(R u113 Z2632 113),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,(R (R Z5451 u56 56) u120 120),Z986,Z986⟩,⟨Z2108,(R Z6391 u88 88),Z2108,Z2108⟩,⟨Z3005,(R Z7316 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z239 65),Z4694,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R Z5747 u56 56) u120 120),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2343,Z6615,Z2343,Z2343⟩,⟨Z3208,(R Z7548 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z5003 u76 76) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1606,(R (R Z5844 u56 56) u120 120),Z1606,Z1606⟩,⟨(R Z2505 u108 108),(R (R Z6774 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3418,(R (R Z7749 u44 44) u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z750 79),Z5174,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1894,(R (R Z6180 u82 82) u88 88),Z1894,Z1894⟩,⟨(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R Z7158 u44 44) u108 108),(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z2696 u84 84) u100 100) u120 120)⟩,Z3649⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4150 u100 100),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1075,Z5601,Z1075,Z1075⟩,⟨Z2142,Z6454,Z2142,Z2142⟩,⟨(R u127 Z3057 127),(R (R Z7389 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4783 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1389,(R Z5767 u100 100),Z1389,Z1389⟩,⟨Z2360,(R (R Z6655 u44 44) u108 108),Z2360,Z2360⟩,⟨(R u63 Z3237 63),(R Z7635 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5027 u76 76) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5898 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2535 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,Z7797,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5244 u56 56) u84 84) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1935,(R (R (R Z6216 u44 44) u82 82) u108 108),Z1935,Z1935⟩,⟨(R u113 Z2744 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4502 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1180 u88 88),Z5656,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2180,Z6538,Z2180,Z2180⟩,⟨Z3112,(R Z7505 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u70 Z390 70),(R (R Z4891 u56 56) u120 120),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u90 Z1424 90),(R Z5790 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2384,(R (R Z6680 u44 44) u108 108),Z2384,Z2384⟩,⟨(R u127 Z3261 127),Z7670,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z690,(R (R (R Z5070 u56 56) u84 84) u120 120),Z690,Z690⟩,⟨Z1770,Z5994,Z1770,Z1770⟩,⟨(R u49 Z2551 49),(R (R Z6851 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3557,(R (R Z7826 u44 44) u108 108),Z3557,Z3557⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R (R Z5265 u56 56) u84 84) u120 120),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2016,Z6300,Z2016,Z2016⟩,⟨(R u127 Z2852 127),(R (R Z7245 u82 82) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3842,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z974,(R (R (R Z5295 u56 56) u84 84) u120 120),Z974,Z974⟩,⟨Z2065,(R Z6367 u88 88),Z2065,Z2065⟩,⟨(R Z2988 u26 26),(R (R (R Z7284 u44 44) u82 82) u108 108),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z194,(R Z4596 u102 102),Z194,Z194⟩,⟨(R u90 Z1268 90),(R Z5717 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2318,Z6586,Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R Z7530 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z470,(R (R Z4935 u76 76) u84 84),Z470,Z470⟩,⟨Z1516,(R (R (R Z5815 u56 56) u102 102) u120 120),Z1516,Z1516⟩,⟨Z2454,(R Z6752 u82 82),Z2454,Z2454⟩,⟨Z3324,(R (R (R Z7713 u44 44) u94 94) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5154 u56 56) u100 100) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1830,Z6138,Z1830,Z1830⟩,⟨(R u113 Z2636 113),(R Z7091 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z990,(R (R (R Z5470 u56 56) u100 100) u120 120),Z990,Z990⟩,⟨Z2115,Z6410,Z2115,Z2115⟩,⟨(R u90 Z3010 90),Z7336,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u86 (R u70 Z287 70) 86),(R (R Z4722 u56 56) u120 120),(R u86 (R u70 Z287 70) 86),(R u86 (R u70 Z287 70) 86)⟩,⟨Z1355,(R (R Z5754 u100 100) u102 102),Z1355,Z1355⟩,⟨Z2348,Z6626,Z2348,Z2348⟩,⟨Z3215,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5012 u76 76) u100 100) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1629,Z5853,Z1629,Z1629⟩,⟨(R u49 Z2518 49),(R (R Z6795 u88 88) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3434,(R (R Z7754 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z755 79),Z5183,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1912,(R Z6194 u82 82),Z1912,Z1912⟩,⟨Z2700,(R (R Z7166 u44 44) u108 108),Z2700,Z2700⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4178 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1130,(R Z5610 u100 100),Z1130,Z1130⟩,⟨Z2146,(R (R Z6473 u44 44) u108 108),Z2146,Z2146⟩,⟨Z3068,(R Z7407 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4856 u56 56) u120 120),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1394,(R (R (R Z5771 u56 56) u100 100) u120 120),Z1394,Z1394⟩,⟨Z2364,Z6660,Z2364,Z2364⟩,⟨(R u127 Z3248 127),Z7645,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5033 u56 56) u76 76) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,Z5943,Z1712,Z1712⟩,⟨(R u113 Z2539 113),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3495,Z7802,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5249 u84 84) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1948 u6 6),(R Z6222 u82 82),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R (R Z2775 u22 22) u56 56),(R (R Z7212 u82 82) u88 88),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,Z3716⟩⟩,⟨⟨⟨Z139,Z4522,Z139,Z139⟩,⟨Z1190,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1190,Z1190⟩,⟨(R Z2185 u108 108),Z6546,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3120 u108 108),(R Z7510 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4898 u56 56) u120 120),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1447,(R Z5797 u102 102),Z1447,Z1447⟩,⟨Z2393,(R (R Z6686 u44 44) u108 108),Z2393,Z2393⟩,⟨(R u63 Z3267 63),(R (R Z7678 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z695 u6 6),Z5115,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1788,Z6007,Z1788,Z1788⟩,⟨(R u113 Z2572 113),Z6861,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3572,(R (R Z7835 u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨Z917,(R (R Z5270 u84 84) u100 100),Z917,Z917⟩,⟨Z2025,Z6322,Z2025,Z2025⟩,⟨(R u49 Z2921 49),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z978,(R (R (R Z5304 u56 56) u84 84) u120 120),Z978,Z978⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z6375 u88 88),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z2992,(R Z7288 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z4611 u56 56) u102 102) u120 120),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u90 Z1317 90),(R (R (R Z5722 u56 56) u102 102) u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2328,Z6603,Z2328,Z2328⟩,⟨Z3177,(R Z7536 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4981 u76 76) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5825 u56 56) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2479 u44 44),(R Z6757 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3331,(R (R (R Z7724 u44 44) u94 94) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z742 79),(R Z5159 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1843 u44 44),(R (R Z6150 u44 44) u108 108),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2662,Z7130,Z2662,Z2662⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1045 u22 22),(R (R Z5496 u56 56) u120 120),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2122,Z6422,Z2122,Z2122⟩,⟨(R u63 Z3024 63),(R (R Z7357 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4744 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1366,(R (R (R (R Z5758 u56 56) u100 100) u102 102) u120 120),Z1366,Z1366⟩,⟨Z2352,(R (R Z6635 u44 44) u108 108),Z2352,Z2352⟩,⟨(R Z3225 u94 94),(R (R (R Z7560 u44 44) u88 88) u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5017 u76 76) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5861 u56 56) u120 120),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2527 113),(R Z6802 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,(R (R Z7762 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5190 u56 56) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1922 u102 102),(R Z6203 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2719 49),(R Z7180 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4330 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1150,(R (R Z5635 u56 56) u120 120),Z1150,Z1150⟩,⟨Z2156,Z6482,Z2156,Z2156⟩,⟨(R Z3095 u44 44),(R (R Z7448 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z374 u6 6),(R (R (R Z4865 u56 56) u100 100) u120 120),(R Z374 u6 6),(R Z374 u6 6)⟩,⟨Z1402,(R Z5778 u100 100),Z1402,Z1402⟩,⟨Z2368,Z6668,Z2368,Z2368⟩,⟨(R u127 Z3252 127),Z7650,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5054 u56 56) u76 76) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1734,Z5970,Z1734,Z1734⟩,⟨(R u49 Z2543 49),(R Z6838 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3505,(R (R Z7809 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5255 u56 56) u84 84) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2001,(R Z6230 u82 82),Z2001,Z2001⟩,⟨(R u86 Z2797 86),(R (R Z7227 u82 82) u94 94),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3733⟩⟩,⟨⟨⟨Z160,(R (R Z4556 u100 100) u102 102),Z160,Z160⟩,⟨(R (R Z1208 u22 22) u56 56),Z5692,(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨(R Z2211 u44 44),(R (R Z6552 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3124,(R (R Z7515 u88 88) u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4912 u76 76) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1470,(R Z5802 u102 102),Z1470,Z1470⟩,⟨(R Z2398 u102 102),Z6695,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3274 63),Z7683,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z704,(R (R Z5135 u56 56) u120 120),Z704,Z704⟩,⟨Z1809,Z6014,Z1809,Z1809⟩,⟨Z2594,Z6867,Z2594,Z2594⟩,⟨Z3589,(R (R Z7845 u44 44) u108 108),Z3589,Z3589⟩⟩,⟨⟨Z941,(R (R Z5276 u84 84) u100 100),Z941,Z941⟩,⟨Z2030,Z6328,Z2030,Z2030⟩,⟨(R u113 Z2943 113),(R Z7256 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z982,(R (R (R Z5310 u56 56) u84 84) u120 120),Z982,Z982⟩,⟨Z2084,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2084,Z2084⟩,⟨(R u90 Z3001 90),(R (R Z7309 u88 88) u94 94),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4638 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R Z5735 u56 56) u120 120),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2338,Z6608,Z2338,Z2338⟩,⟨Z3196,(R Z7543 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4992 u76 76) u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5835 u56 56) u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2501 u108 108),Z6767,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3395,(R (R Z7736 u44 44) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z746 79),(R Z5163 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1879,Z6162,Z1879,Z1879⟩,⟨Z2671,Z7152,Z2671,Z2671⟩,Z3642⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4034,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u86 Z1052 86),(R Z5589 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2134,(R (R Z6431 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u127 Z3049 127),Z7375,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4765 u56 56) u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1375,(R Z5763 u100 100),Z1375,Z1375⟩,⟨Z2356,Z6643,Z2356,Z2356⟩,⟨(R Z3229 u94 94),(R (R Z7573 u44 44) u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z5023 u76 76) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5869 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6818 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R (R Z7777 u44 44) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5219 u56 56) u84 84) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1927,(R Z6211 u82 82),Z1927,Z1927⟩,⟨(R u113 Z2733 113),(R Z7186 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4454,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1168,(R (R Z5651 u56 56) u120 120),Z1168,Z1168⟩,⟨Z2170,(R Z6512 u94 94),Z2170,Z2170⟩,⟨Z3101,(R (R Z7501 u88 88) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R Z379 u6 6),Z4883,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1412,(R Z5785 u100 100),Z1412,Z1412⟩,⟨Z2377,(R (R Z6675 u44 44) u108 108),Z2377,Z2377⟩,⟨(R u127 Z3256 127),(R (R Z7662 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5063 u84 84) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5982,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2547 49),(R (R Z6843 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3536,Z7822,Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5260 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2007,Z6272,Z2007,Z2007⟩,⟨(R u127 Z2846 127),(R (R Z7240 u82 82) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3741⟩⟩,⟨⟨⟨Z165,(R Z4576 u100 100),Z165,Z165⟩,⟨(R Z1256 u26 26),(R (R Z5706 u56 56) u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2230,Z6562,Z2230,Z2230⟩,⟨(R u63 Z3128 63),(R (R Z7520 u88 88) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4924 u76 76) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1494 u94 94),(R Z5806 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6706,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7693 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u70 Z712 70),Z5144,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R Z1815 u100 100),Z6022,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2621 113),(R (R Z6877 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3601⟩,⟨⟨(R Z964 u84 84),(R (R Z5283 u84 84) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2037,Z6346,Z2037,Z2037⟩,⟨(R u113 Z2953 113),(R Z7268 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,(R Z5290 u84 84),Z971,Z971⟩,⟨Z2048,(R Z6362 u88 88),Z2048,Z2048⟩,⟨Z2965,(R Z7275 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4586 u100 100),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u90 Z1264 90),(R Z5713 u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2241,(R (R Z6582 u44 44) u108 108),Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R Z7527 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4930 u76 76) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1503,(R (R (R Z5811 u56 56) u102 102) u120 120),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6745,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R (R (R Z7707 u44 44) u94 94) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z728 15),(R Z5151 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1824,Z6130,Z1824,Z1824⟩,⟨(R u113 Z2633 113),(R Z7085 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z987,Z5453,Z987,Z987⟩,⟨Z2109,(R Z6395 u88 88),Z2109,Z2109⟩,⟨(R u90 Z3006 90),(R Z7317 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u86 (R u70 Z276 70) 86),Z4696,(R u86 (R u70 Z276 70) 86),(R u86 (R u70 Z276 70) 86)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R Z5750 u56 56) u120 120),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2344,Z6622,Z2344,Z2344⟩,⟨Z3209,(R Z7549 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z518 15),(R Z5008 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1617,(R (R Z5847 u56 56) u120 120),Z1617,Z1617⟩,⟨(R u49 Z2511 49),Z6776,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3420,Z7750,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5175 u56 56) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1896,(R Z6182 u82 82),Z1896,Z1896⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z7163 u44 44) u108 108),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4152 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 (R u70 Z1112 70) 86),(R (R Z5605 u56 56) u120 120),(R u86 (R u70 Z1112 70) 86),(R u86 (R u70 Z1112 70) 86)⟩,⟨Z2143,Z6466,Z2143,Z2143⟩,⟨(R u127 Z3061 127),Z7395,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4809,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1390,(R Z5768 u100 100),Z1390,Z1390⟩,⟨Z2361,(R (R Z6656 u44 44) u108 108),Z2361,Z2361⟩,⟨(R u63 Z3239 63),(R (R (R Z7638 u44 44) u94 94) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z618,(R (R Z5028 u76 76) u102 102),Z618,Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5899 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2536 113),Z6826,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,(R (R Z7798 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z786 79),(R Z5245 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1936,(R Z6218 u82 82),Z1936,Z1936⟩,⟨(R u113 Z2745 113),(R (R Z7207 u82 82) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4511,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,(R (R Z5660 u56 56) u120 120),Z1181,Z1181⟩,⟨Z2181,Z6539,Z2181,Z2181⟩,⟨Z3115,(R Z7506 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u70 Z392 70),Z4894,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1427,(R (R (R Z5793 u56 56) u102 102) u120 120),Z1427,Z1427⟩,⟨Z2386,(R (R Z6682 u44 44) u108 108),Z2386,Z2386⟩,⟨(R u127 Z3263 127),Z7671,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z692 u6 6),(R Z5072 u84 84),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1785,Z5998,Z1785,Z1785⟩,⟨(R u113 Z2568 113),Z6853,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3559,Z7828,Z3559,Z3559⟩⟩,⟨⟨(R Z887 u22 22),(R Z5266 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2019,Z6310,Z2019,Z2019⟩,⟨(R Z2855 u120 120),(R (R Z7246 u82 82) u94 94),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3847,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z975,(R Z5296 u84 84),Z975,Z975⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z6371 u88 88),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R Z2989 u26 26),(R (R (R Z7285 u44 44) u82 82) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4606 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1271 90),(R Z5719 u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2319,Z6590,Z2319,Z2319⟩,⟨(R u127 Z3165 127),(R Z7532 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z472,(R (R Z4936 u76 76) u84 84),Z472,Z472⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5816 u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2476 u44 44),(R (R Z6753 u82 82) u94 94),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3326,(R Z7715 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z734 15),(R Z5156 u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1831,Z6139,Z1831,Z1831⟩,⟨Z2645,(R Z7094 u88 88),Z2645,Z2645⟩,Z3620⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z995,(R (R (R Z5478 u56 56) u102 102) u120 120),Z995,Z995⟩,⟨Z2116,Z6414,Z2116,Z2116⟩,⟨(R u90 Z3011 90),(R (R Z7338 u44 44) u108 108),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u86 (R u70 Z290 70) 86),(R Z4733 u76 76),(R u86 (R u70 Z290 70) 86),(R u86 (R u70 Z290 70) 86)⟩,⟨Z1356,(R (R Z5755 u100 100) u102 102),Z1356,Z1356⟩,⟨Z2349,Z6628,Z2349,Z2349⟩,⟨Z3217,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5013 u76 76) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1630,(R (R Z5854 u56 56) u120 120),Z1630,Z1630⟩,⟨(R u49 Z2524 49),(R Z6796 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3437,(R (R Z7759 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5184 u56 56) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1918 u102 102),(R Z6196 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2706 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4216 u84 84) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1135,(R (R (R Z5614 u56 56) u100 100) u120 120),Z1135,Z1135⟩,⟨Z2153,(R (R Z6474 u44 44) u108 108),Z2153,Z2153⟩,⟨Z3071,(R Z7412 u94 94),Z3071,Z3071⟩⟩,⟨⟨Z353,(R (R Z4859 u100 100) u102 102),Z353,Z353⟩,⟨Z1399,(R Z5773 u100 100),Z1399,Z1399⟩,⟨Z2365,Z6662,Z2365,Z2365⟩,⟨(R u127 Z3249 127),(R (R Z7647 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5039 u56 56) u76 76) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1723,Z5947,Z1723,Z1723⟩,⟨(R u113 Z2540 113),(R Z6835 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3496,(R (R Z7803 u44 44) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z793 79),(R Z5250 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1950 u6 6),(R Z6226 u82 82),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R (R Z2776 u22 22) u56 56),(R (R Z7213 u82 82) u88 88),(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩,Z3718⟩⟩,⟨⟨⟨Z141,Z4538,Z141,Z141⟩,⟨Z1199,(R Z5671 u100 100),Z1199,Z1199⟩,⟨(R Z2186 u108 108),Z6547,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3121 u108 108),(R Z7511 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z406,(R (R Z4901 u56 56) u120 120),Z406,Z406⟩,⟨Z1452,(R Z5798 u102 102),Z1452,Z1452⟩,⟨(R Z2395 u102 102),(R (R Z6687 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3268 63),(R (R Z7679 u44 44) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z5124 u56 56) u120 120),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1789,(R (R Z6010 u44 44) u108 108),Z1789,Z1789⟩,⟨(R u113 Z2573 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3575,(R (R Z7836 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z922,(R (R Z5273 u84 84) u100 100),Z922,Z922⟩,⟨Z2027,Z6323,Z2027,Z2027⟩,⟨(R u49 Z2930 49),(R Z7253 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,(R Z5305 u84 84),Z979,Z979⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6378 u88 88),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z2994,(R Z7290 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4622,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u90 Z1318 90),(R Z5723 u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2329,Z6604,Z2329,Z2329⟩,⟨Z3188,(R Z7539 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4982 u76 76) u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5827,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2494,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2494,Z2494⟩,⟨Z3341,(R (R (R Z7726 u44 44) u94 94) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z743 79),(R Z5160 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,(R (R Z6151 u44 44) u108 108),Z1871,Z1871⟩,⟨Z2667,(R (R Z7132 u44 44) u108 108),Z2667,Z2667⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4010 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1046 u22 22),(R (R Z5503 u56 56) u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2130,Z6423,Z2130,Z2130⟩,⟨(R u63 Z3025 63),Z7359,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4746 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1369,(R (R Z5759 u100 100) u102 102),Z1369,Z1369⟩,⟨Z2353,(R (R Z6636 u44 44) u108 108),Z2353,Z2353⟩,⟨(R Z3226 u94 94),(R Z7562 u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R (R Z5018 u56 56) u76 76) u100 100) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1655 u94 94),Z5862,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2528 113),(R Z6803 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3454,Z7763,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5191 u56 56) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,(R Z6204 u82 82),Z1923,Z1923⟩,⟨(R u113 Z2727 113),(R Z7181 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4354,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1153,Z5636,Z1153,Z1153⟩,⟨Z2167,(R Z6494 u94 94),Z2167,Z2167⟩,⟨(R Z3096 u44 44),(R (R Z7480 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z376 u6 6),(R (R (R Z4873 u56 56) u102 102) u120 120),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1403,(R Z5779 u100 100),Z1403,Z1403⟩,⟨Z2369,Z6670,Z2369,Z2369⟩,⟨(R u127 Z3253 127),Z7653,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5055 u56 56) u76 76) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1735,(R Z5974 u88 88),Z1735,Z1735⟩,⟨(R u49 Z2544 49),Z6839,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3510,(R (R Z7810 u44 44) u108 108),Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5257 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2002,(R Z6232 u82 82),Z2002,Z2002⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7231 u82 82),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3735⟩⟩,⟨⟨⟨Z161,(R Z4560 u100 100),Z161,Z161⟩,⟨Z1235,(R (R Z5702 u56 56) u120 120),Z1235,Z1235⟩,⟨(R Z2212 u44 44),Z6555,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3125 63),(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4917 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,(R Z5803 u102 102),Z1471,Z1471⟩,⟨(R Z2399 u102 102),Z6698,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3291 127),(R Z7689 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u70 Z706 70),(R Z5138 u100 100),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1812 u100 100),Z6015,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2597 49),(R (R Z6869 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3593,(R (R Z7846 u44 44) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z960,(R (R Z5280 u84 84) u102 102),Z960,Z960⟩,⟨Z2031,(R (R Z6330 u44 44) u108 108),Z2031,Z2031⟩,⟨(R u113 Z2946 113),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,(R (R (R Z5311 u56 56) u84 84) u120 120),Z983,Z983⟩,⟨Z2104,(R (R (R Z6384 u44 44) u88 88) u108 108),Z2104,Z2104⟩,⟨Z3002,(R Z7310 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z233 65),Z4646,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z5736,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2339,(R (R Z6610 u44 44) u108 108),Z2339,Z2339⟩,⟨Z3197,(R Z7544 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u90 Z505 90),(R (R (R Z4999 u56 56) u76 76) u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5836 u56 56) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2502 u108 108),Z6769,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3397,Z7738,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z747 79),(R Z5164 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1880,(R Z6174 u82 82),Z1880,Z1880⟩,⟨(R Z2673 u56 56),(R (R Z7153 u44 44) u108 108),(R Z2673 u56 56),(R Z2673 u56 56)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4038 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1053 86),(R (R Z5595 u56 56) u120 120),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2135,(R (R Z6432 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u127 Z3050 127),(R (R Z7378 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4774 u84 84) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1376,(R Z5764 u100 100),Z1376,Z1376⟩,⟨Z2357,Z6648,Z2357,Z2357⟩,⟨(R u63 Z3232 63),(R (R Z7592 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5024 u76 76) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5870 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2532 113),Z6819,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3463,Z7779,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z765 15),(R Z5236 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1929,(R Z6212 u82 82),Z1929,Z1929⟩,⟨(R u113 Z2738 113),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4458 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1176 u88 88),Z5652,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2171,(R (R (R Z6514 u44 44) u94 94) u108 108),Z2171,Z2171⟩,⟨Z3106,(R Z7502 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u70 Z380 70),Z4884,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1413,(R (R (R Z5786 u56 56) u100 100) u120 120),Z1413,Z1413⟩,⟨Z2378,(R (R Z6676 u44 44) u108 108),Z2378,Z2378⟩,⟨(R u127 Z3257 127),Z7667,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5064 u84 84) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5986 u94 94),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2548 49),Z6845,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3546,(R (R Z7823 u44 44) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5261 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2009,(R (R Z6274 u44 44) u108 108),Z2009,Z2009⟩,⟨(R u127 Z2847 127),(R (R Z7241 u82 82) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3742⟩⟩,⟨⟨⟨Z167,(R (R (R Z4577 u56 56) u100 100) u120 120),Z167,Z167⟩,⟨(R Z1257 u26 26),(R (R Z5708 u100 100) u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2236 u108 108),Z6563,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3140 63),(R Z7522 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4926 u76 76) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1495 u94 94),(R Z5807 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6710,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3297 127),(R Z7694 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z5145 u56 56) u120 120),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1817,Z6026,Z1817,Z1817⟩,⟨(R u113 Z2622 113),Z6878,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3602⟩,⟨⟨(R Z965 u84 84),(R (R Z5284 u84 84) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2039,(R Z6350 u88 88),Z2039,Z2039⟩,⟨(R u113 Z2955 113),(R Z7269 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z972,(R Z5291 u84 84),Z972,Z972⟩,⟨(R Z2051 u56 56),(R Z6363 u88 88),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2966,(R Z7276 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4592 u102 102),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u90 Z1265 90),(R (R (R Z5714 u56 56) u100 100) u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2295,(R (R Z6583 u44 44) u108 108),Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R Z7528 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z455,(R (R Z4932 u76 76) u84 84),Z455,Z455⟩,⟨Z1504,(R Z5813 u102 102),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6748 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,(R Z7708 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z730 15),(R Z5152 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1825,Z6131,Z1825,Z1825⟩,⟨(R u113 Z2634 113),(R Z7088 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z988,(R (R Z5461 u56 56) u120 120),Z988,Z988⟩,⟨Z2110,(R Z6398 u88 88),Z2110,Z2110⟩,⟨(R u90 Z3007 90),(R Z7319 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u86 (R u70 Z281 70) 86),(R (R Z4710 u56 56) u120 120),(R u86 (R u70 Z281 70) 86),(R u86 (R u70 Z281 70) 86)⟩,⟨Z1341,(R (R Z5751 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2345,Z6623,Z2345,Z2345⟩,⟨Z3211,(R Z7550 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5009 u56 56) u76 76) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1627,(R (R Z5850 u56 56) u120 120),Z1627,Z1627⟩,⟨(R u49 Z2514 49),(R (R Z6788 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3432,Z7751,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z752 79),Z5177,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1897,(R Z6184 u82 82),Z1897,Z1897⟩,⟨(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R Z7164 u44 44) u108 108),(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R (R Z2698 u84 84) u100 100) u120 120)⟩,Z3654⟩⟩,⟨⟨⟨Z88,Z4158,Z88,Z88⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),Z5606,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2144,Z6467,Z2144,Z2144⟩,⟨(R u127 Z3062 127),(R (R Z7400 u88 88) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4810 u56 56) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1392,(R Z5769 u100 100),Z1392,Z1392⟩,⟨Z2362,Z6658,Z2362,Z2362⟩,⟨(R u63 Z3241 63),(R Z7641 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5030 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5915,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),(R Z6829 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,Z7799,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z787 79),(R Z5247 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1938,(R Z6219 u82 82),Z1938,Z1938⟩,⟨Z2750,(R (R Z7208 u82 82) u88 88),Z2750,Z2750⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4514 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1187,Z5662,Z1187,Z1187⟩,⟨Z2182,Z6543,Z2182,Z2182⟩,⟨(R Z3118 u108 108),(R (R (R Z7507 u44 44) u88 88) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u70 Z394 70),(R (R Z4895 u56 56) u120 120),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u90 Z1433 90),(R Z5795 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2387,(R (R Z6683 u44 44) u108 108),Z2387,Z2387⟩,⟨Z3264,Z7672,Z3264,Z3264⟩⟩,⟨⟨(R Z693 u6 6),Z5090,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1786,Z6003,Z1786,Z1786⟩,⟨(R u113 Z2569 113),Z6856,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3560,(R (R Z7833 u44 44) u108 108),Z3560,Z3560⟩⟩,⟨⟨(R Z888 u26 26),(R Z5267 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2022,Z6311,Z2022,Z2022⟩,⟨Z2912,(R Z7249 u82 82),Z2912,Z2912⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3848,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z976,(R Z5297 u84 84),Z976,Z976⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6372 u88 88),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2990 u26 26),(R (R (R Z7286 u44 44) u82 82) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4608 u102 102),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1273,(R Z5720 u102 102),Z1273,Z1273⟩,⟨Z2326,Z6591,Z2326,Z2326⟩,⟨(R u127 Z3166 127),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R Z4963 u56 56) u76 76) u120 120),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5817,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2477 u44 44),(R Z6754 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3327,(R (R (R Z7718 u44 44) u94 94) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z735 15),(R Z5157 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1834,Z6143,Z1834,Z1834⟩,⟨Z2647,(R (R Z7113 u44 44) u108 108),Z2647,Z2647⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5485 u56 56) u120 120),Z1023,Z1023⟩,⟨Z2119,Z6416,Z2119,Z2119⟩,⟨Z3012,Z7340,Z3012,Z3012⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),(R Z4740 u76 76),(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨Z1362,(R (R Z5756 u100 100) u102 102),Z1362,Z1362⟩,⟨Z2350,Z6631,Z2350,Z2350⟩,⟨Z3220,(R (R (R Z7558 u44 44) u88 88) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5014 u76 76) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1631,(R (R Z5857 u56 56) u120 120),Z1631,Z1631⟩,⟨(R u113 Z2525 113),(R Z6799 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3439,(R (R Z7760 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨Z758,Z5186,Z758,Z758⟩,⟨(R Z1919 u102 102),(R Z6198 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2707 49),(R Z7176 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4242 u56 56) u84 84) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1141,(R Z5620 u102 102),Z1141,Z1141⟩,⟨Z2154,(R (R Z6475 u44 44) u108 108),Z2154,Z2154⟩,⟨Z3086,(R (R Z7429 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨Z359,(R Z4861 u100 100),Z359,Z359⟩,⟨Z1400,(R Z5774 u100 100),Z1400,Z1400⟩,⟨Z2366,Z6666,Z2366,Z2366⟩,⟨(R u127 Z3250 127),Z7648,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5040 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1725,Z5959,Z1725,Z1725⟩,⟨Z2541,(R Z6836 u94 94),Z2541,Z2541⟩,⟨Z3498,Z7807,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z794 79),(R Z5251 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1977,(R Z6227 u82 82),Z1977,Z1977⟩,⟨(R Z2778 u22 22),(R (R Z7214 u82 82) u88 88),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3719⟩⟩,⟨⟨⟨Z158,(R (R Z4542 u56 56) u120 120),Z158,Z158⟩,⟨(R Z1203 u22 22),(R (R (R Z5677 u56 56) u102 102) u120 120),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2188 u108 108),(R (R Z6550 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3122 u108 108),(R (R Z7512 u88 88) u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4902 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1464,(R (R (R Z5799 u56 56) u102 102) u120 120),Z1464,Z1464⟩,⟨(R Z2396 u102 102),(R (R Z6688 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3270 63),(R (R Z7680 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z697 u6 6),(R Z5128 u100 100),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1791,(R (R Z6011 u44 44) u108 108),Z1791,Z1791⟩,⟨(R u113 Z2575 113),Z6865,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3578,(R (R Z7843 u44 44) u108 108),Z3578,Z3578⟩⟩,⟨⟨Z926,(R (R (R (R Z5274 u56 56) u84 84) u100 100) u120 120),Z926,Z926⟩,⟨Z2028,Z6326,Z2028,Z2028⟩,⟨(R u49 Z2932 49),(R Z7254 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,(R (R (R Z5307 u56 56) u84 84) u120 120),Z980,Z980⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z6379 u88 88),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u90 Z2995 90),(R Z7292 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4626,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u90 Z1324 90),Z5726,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2330,Z6606,Z2330,Z2330⟩,⟨Z3194,(R (R (R Z7541 u44 44) u88 88) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u90 Z495 90),(R (R (R Z4988 u56 56) u76 76) u120 120),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5829 u56 56) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2495,(R Z6760 u82 82),Z2495,Z2495⟩,⟨Z3352,(R Z7728 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z744 79),(R Z5161 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1873,(R (R Z6152 u44 44) u108 108),Z1873,Z1873⟩,⟨(R Z2669 u56 56),(R (R Z7140 u44 44) u108 108),(R Z2669 u56 56),(R Z2669 u56 56)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4022,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1048 u22 22),(R (R Z5506 u56 56) u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2131,Z6424,Z2131,Z2131⟩,⟨(R u63 Z3037 63),Z7360,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1370,(R (R Z5760 u100 100) u102 102),Z1370,Z1370⟩,⟨Z2354,Z6639,Z2354,Z2354⟩,⟨(R Z3227 u94 94),(R Z7563 u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z579,(R (R Z5020 u76 76) u100 100),Z579,Z579⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5863 u56 56) u120 120),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2529 113),(R Z6805 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,Z7766,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z762 15),Z5192,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1925,(R Z6207 u82 82),Z1925,Z1925⟩,⟨(R u113 Z2731 113),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4358 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1154,(R (R Z5647 u56 56) u120 120),Z1154,Z1154⟩,⟨Z2168,(R Z6498 u94 94),Z2168,Z2168⟩,⟨(R Z3097 u44 44),(R (R Z7490 u88 88) u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z377 u6 6),Z4876,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1404,(R (R (R Z5780 u56 56) u100 100) u120 120),Z1404,Z1404⟩,⟨Z2371,Z6672,Z2371,Z2371⟩,⟨(R u127 Z3254 127),(R (R Z7655 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5061 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1736,(R Z5975 u88 88),Z1736,Z1736⟩,⟨(R u49 Z2545 49),Z6840,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3517,(R (R Z7818 u44 44) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5258 u84 84) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2004,Z6255,Z2004,Z2004⟩,⟨(R u63 Z2820 63),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3737⟩⟩,⟨⟨⟨Z162,(R Z4564 u100 100),Z162,Z162⟩,⟨Z1251,Z5704,Z1251,Z1251⟩,⟨(R Z2214 u44 44),Z6558,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3126 63),(R (R Z7518 u88 88) u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4918 u56 56) u76 76) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1490,(R (R (R Z5804 u56 56) u102 102) u120 120),Z1490,Z1490⟩,⟨(R Z2400 u102 102),Z6700,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3293 127),(R Z7690 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u70 Z708 70),(R Z5139 u102 102),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1813 u100 100),Z6018,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2598 49),(R (R Z6875 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3595,(R (R Z7847 u44 44) u108 108),Z3595,Z3595⟩⟩,⟨⟨Z961,(R (R Z5281 u84 84) u102 102),Z961,Z961⟩,⟨Z2032,(R (R Z6331 u44 44) u108 108),Z2032,Z2032⟩,⟨(R u113 Z2947 113),(R Z7265 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,(R Z5312 u84 84),Z984,Z984⟩,⟨Z2105,(R Z6386 u88 88),Z2105,Z2105⟩,⟨Z3003,(R Z7313 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z237 65),Z4658,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5737,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2340,(R (R Z6611 u44 44) u108 108),Z2340,Z2340⟩,⟨Z3200,(R Z7546 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R Z507 u76 76),(R Z5001 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5840 u56 56) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2503 u108 108),Z6771,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3412,Z7741,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z748 79),Z5166,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1892,(R (R Z6178 u82 82) u88 88),Z1892,Z1892⟩,⟨(R (R Z2694 u100 100) u120 120),Z7156,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4084 u76 76) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1057 86),(R Z5598 u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2136,Z6438,Z2136,Z2136⟩,⟨(R u127 Z3051 127),Z7380,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4777 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1383,(R (R (R Z5765 u56 56) u100 100) u120 120),Z1383,Z1383⟩,⟨Z2358,Z6650,Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R (R Z7600 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z5025 u76 76) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5872 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2533 113),Z6820,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,(R (R Z7788 u44 44) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5237 u84 84) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1930,(R (R (R Z6214 u44 44) u82 82) u108 108),Z1930,Z1930⟩,⟨(R u113 Z2739 113),(R (R Z7203 u82 82) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4476 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1177 u88 88),(R Z5653 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2172,Z6534,Z2172,Z2172⟩,⟨Z3108,(R Z7503 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u70 Z383 70),(R (R Z4886 u56 56) u120 120),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1414,(R (R (R Z5787 u56 56) u100 100) u120 120),Z1414,Z1414⟩,⟨Z2380,(R (R Z6678 u44 44) u108 108),Z2380,Z2380⟩,⟨(R u127 Z3259 127),(R (R Z7668 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z669,(R Z5065 u84 84),Z669,Z669⟩,⟨(R (R Z1761 u100 100) u102 102),Z5990,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2549 49),Z6846,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3547,(R (R Z7824 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5263 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2010,(R (R Z6276 u44 44) u108 108),Z2010,Z2010⟩,⟨(R u127 Z2849 127),(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3745⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4578 u56 56) u100 100) u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1259 u26 26),(R Z5709 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2237 u108 108),Z6566,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3151 127),(R Z7523 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4927 u76 76) u84 84) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1496 u94 94),(R (R (R Z5808 u56 56) u102 102) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6731 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3300 127),(R Z7695 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5148 u100 100) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1819,(R Z6103 u82 82),Z1819,Z1819⟩,⟨(R u113 Z2623 113),Z6881,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3613⟩,⟨⟨(R Z966 u84 84),(R Z5286 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2041,(R Z6354 u88 88),Z2041,Z2041⟩,⟨(R u113 Z2956 113),(R Z7270 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27422 ok27422)
