import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s37978 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17249018081) (lf 9002956938666584981512) (lf 90117)) (node (lf 2214797329) (lf 954876381639639118) (lf 127556905664586) (lf 2214797329)) (node (lf 1026937276495052932) (lf 7084387486198430908456) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925283) (lf 1044940126038065160) (lf 1925283) (lf 1925283))) (node (node (lf 79791760605864921497911300) (lf 3277107) (lf 129752305074196) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 8264961079325340647440) (lf 57727649128457) (lf 57727649128457)) (node (lf 7315496973) (lf 1135002771931103278) (lf 7315496973) (lf 7315496973)) (node (lf 16846250187) (lf 127550328922148) (lf 16846250187) (lf 16846250187))) (node (node (lf 88520417976457) (lf 3309923) (lf 801731997163995174) (lf 88520417976457)) (node (lf 11289920815357227327522) (lf 864791188308672536) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327672045651) (lf 105558217130048) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641205973) (lf 120952655151164) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12550643867) (lf 85767007526940) (lf 1062977062656868400) (lf 12550643867)) (node (lf 1531963) (lf 6863008536317934354460) (lf 1531963) (lf 1531963)) (node (lf 51133398229021) (lf 1008922871206674508) (lf 51133398229021) (lf 51133398229021)) (node (lf 2072701) (lf 1062970471157170268) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335435) (lf 3260681) (lf 76969840869388) (lf 1335435)) (node (lf 417827) (lf 702640708586242064) (lf 417827) (lf 417827)) (node (lf 1035945575865442498) (lf 1008898681950765096) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906709733) (lf 945860934504169484) (lf 15906709733) (lf 15906709733))) (node (node (lf 5033287691) (lf 3350935) (lf 101158828245028) (lf 5033287691)) (node (lf 10994736874783047434250) (lf 954842291477479440) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092016033906830) (lf 8265006136212335362102) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 891817740988891178) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 3252619) (lf 990885382684278826) (lf 12013707411)) (node (lf 12349489300) (lf 981890277923356696) (lf 12349489300) (lf 12349489300)) (node (lf 134704470319253) (lf 7896134310629814681664) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130791) (lf 1098986074036666436) (lf 16712130791) (lf 16712130791))) (node (node (lf 85835946946058649289785356) (lf 95668450951214) (lf 8560181064089500958776) (lf 85835946946058649289785356)) (node (lf 35738222026781) (lf 9298023790048298139676) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766869) (lf 9150548944137946316878) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719085) (lf 8559955857719852957704) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9463472261) (lf 3522841) (lf 81367081975828) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 6862891436130552741904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829174317131) (lf 9150539916047970631720) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911015) (lf 891817739512496148) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797112474035109892) (lf 3162443) (lf 107756703416356) (lf 9887797112474035109892)) (node (lf 1933452) (lf 9150512881256066826256) (lf 1933452) (lf 1933452)) (node (lf 630801) (lf 8265105215404137693238) (lf 630801) (lf 630801)) (node (lf 7852679251) (lf 120959097602096) (lf 7852679251) (lf 7852679251))) (node (node (lf 117108525670547) (lf 3383707) (lf 1098979471933243440) (lf 117108525670547)) (node (lf 101717107859607) (lf 136347495530520) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 117653516157000) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164280) (lf 13556768842) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 990879889489084556) (lf 1135009369000796218) (lf 1098986069003108412) (lf 990879889489084556)) (node (lf 1564847) (lf 7896134290838605381660) (lf 1564847) (lf 1564847)) (node (lf 778327) (lf 9150593986731289870426) (lf 778327) (lf 778327)) (node (lf 974943) (lf 8560054936911655288840) (lf 974943) (lf 974943)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 7748515297854340235284) (lf 13355786375)) (node (lf 22542605918217) (lf 6715398548333900709904) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 7822284274044454305838) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108541542568) (lf 122607492284452) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11745239183) (lf 3539287) (lf 1062960569982205988) (lf 11745239183)) (node (lf 1071961176664260750) (lf 1134992876326060056) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020456222074355730) (lf 1135009369000837178) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 1062954527366152242) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642887) (lf 927848735286345744) (lf 13288128560) (lf 14429642887)) (node (lf 35737953443865) (lf 6420223628153316507676) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003407855819) (lf 1008923970718318664) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 1062964968028889170) (lf 2056315) (lf 2056315))) (node (node (lf 1564833) (lf 116561319460936) (lf 9002956971651933814852) (lf 1564833)) (node (lf 614467) (lf 6862972514117985091624) (lf 614467) (lf 614467)) (node (lf 942181) (lf 105012487651336) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 9127297032) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 155659) (lf 3162371) (lf 134149546344456) (lf 155659)) (node (lf 6509830161) (lf 1008919579315667022) (lf 127557442535506) (lf 6509830161)) (node (lf 56630151028807) (lf 8264979106917989695528) (lf 56630151028807) (lf 56630151028807)) (node (lf 8929278100447367282850) (lf 1098983321566609416) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92918464454789) (lf 3424567) (lf 8707908119275567382548) (lf 92918464454789)) (node (lf 128105521160359) (lf 837748700360425488) (lf 128105521160359) (lf 128105521160359)) (node (lf 59929625468941) (lf 9150539919346505515054) (lf 59929625468941) (lf 59929625468941)) (node (lf 7315742797) (lf 134153237332004) (lf 7315742797) (lf 7315742797))) (node (node (lf 87970662170764) (lf 3178861) (lf 107763280150566) (lf 87970662170764)) (node (lf 12282388627) (lf 981884780365135896) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158293) (lf 981890277923422272) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549861) (lf 909834889686761540) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627467) (lf 954870333855924252) (lf 120958225186866) (lf 12550627467)) (node (lf 94902964506261946789871642) (lf 7084387479601361141788) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555767837) (lf 1008923970718318668) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366077) (lf 1062977062656868447) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 990868890009862156) (lf 7158066364012550996100)) (node (lf 1315073083908046852) (lf 837748699420622864) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8486466157489704943750) (lf 954855485617045544) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 14966423564) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 3473729) (lf 111055640854564) (lf 11476770955)) (node (lf 15772016811) (lf 1134986279256653840) (lf 15772016811) (lf 15772016811)) (node (lf 5302231057) (lf 981884780365283382) (lf 5302231057) (lf 5302231057)) (node (lf 16040911023) (lf 1062942977796333610) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 3449251) (lf 97860561813552) (lf 12013756563)) (node (lf 16376070292) (lf 113254932742168) (lf 16376070292) (lf 16376070292)) (node (lf 134704470204565) (lf 8265096213702441074752) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 13289119814) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663780156267462668) (lf 981880387217866798) (lf 115461069619256) (lf 85837127663780156267462668)) (node (lf 1423172670715281436) (lf 963856087936204828) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 123709890928797) (lf 9298140911126400680014) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609606975724) (lf 74770012209160) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 13221601413) (lf 3490077) (lf 882786895388868628) (lf 13221601413)) (node (lf 100616656707719) (lf 7600761199080276983824) (lf 100616656707719) (lf 100616656707719)) (node (lf 99740291233317385855918146) (lf 9150593959243499175976) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9076870068535266164902) (lf 12819005460) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10537246859) (lf 3342667) (lf 127550328635428) (lf 10537246859)) (node (lf 26941189316623) (lf 8043744265628499492880) (lf 26941189316623) (lf 26941189316623)) (node (lf 794641) (lf 864793387868880954) (lf 794641) (lf 794641)) (node (lf 16577896691) (lf 134153237332016) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295474325) (lf 3539327) (lf 491568) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 1008919572671741976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 138546787221576) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775554745) (lf 1044946171204460618) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 270359) (lf 105564055633984) (lf 14093533244) (lf 270359)) (node (lf 96718788228421268288241712) (lf 8043735265026314502172) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1827031) (lf 12818571312) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 9127198728) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355901063) (lf 3162411) (lf 8707745989688981749780) (lf 13355901063)) (node (lf 57727649128487) (lf 783705505100316688) (lf 57727649128487) (lf 57727649128487)) (node (lf 5167996941) (lf 9298023799943902789678) (lf 5167996941) (lf 5167996941)) (node (lf 1925227) (lf 108864469516324) (lf 1925227) (lf 1925227))) (node (node (lf 11745222791) (lf 3490139) (lf 15838576676) (lf 11745222791)) (node (lf 3288719401) (lf 864783491727163416) (lf 3288719401) (lf 3288719401)) (node (lf 120410819158163) (lf 1008908577555447866) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724918087124272316500) (lf 12348547128) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 31337759285257) (lf 95668450738200) (lf 990902974870536240) (lf 31337759285257)) (node (lf 11511308769138242404392) (lf 756690504137375772) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 9224371956933029675162) (lf 1135026961187029064) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 14764728412) (lf 8389615675) (lf 8389615675))) (node (node (lf 1564827) (lf 123156241842248) (lf 134153572876356) (lf 1564827)) (node (lf 1663171) (lf 7822203205952626606120) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 882810539452432392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056893) (lf 1098953083654209544) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 747674506507878412) (lf 1204357)) (node (lf 15100813469) (lf 1008922871206674499) (lf 8707908153360427843666) (lf 15100813469)) (node (lf 56629748359175) (lf 7600923341861002149928) (lf 56629748359175) (lf 56629748359175)) (node (lf 7047258181) (lf 860280996711710732) (lf 7047258181) (lf 7047258181))) (node (node (lf 92368171745412) (lf 3359035) (lf 11140382756) (lf 92368171745412)) (node (lf 127555698237606) (lf 7822284257551779889168) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405532717255) (lf 7084387493895012302902) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484331) (lf 1004413778718703654) (lf 16980484331) (lf 16980484331))) (node (node (lf 3422724115) (lf 3441009) (lf 8560199068592405823526) (lf 3422724115)) (node (lf 16308920467) (lf 102259682131992) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 927847081589702720) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 13154902084) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 92369916067880) (lf 1044936275599523896) (lf 1286173)) (node (lf 102816351084699) (lf 8264979100320919928860) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718556749) (lf 1117012562409111628) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852675792889672658419772) (lf 7231754255613330292744) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483101701) (lf 3178773) (lf 7453367388276404027404) (lf 2483101701)) (node (lf 1315106069256880132) (lf 954842291477086224) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7047028807) (lf 1116985074618302504) (lf 7047028807) (lf 7047028807)) (node (lf 7047274567) (lf 1062972117002059788) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624369291) (lf 3178821) (lf 127550328537124) (lf 13624369291)) (node (lf 102816082649227) (lf 981863889644388368) (lf 102816082649227) (lf 102816082649227)) (node (lf 794703) (lf 963870381587398710) (lf 794703) (lf 794703)) (node (lf 7449976881) (lf 107764957872176) (lf 7449976881) (lf 7449976881))) (node (node (lf 1220629) (lf 3219847) (lf 882806686598234160) (lf 1220629)) (node (lf 30239992635415) (lf 123151745351704) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098995421161226388) (lf 8265105220901695832128) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9150697582724241866934) (lf 1044943978019749958) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121506572230797) (lf 107214598111286) (lf 134152767569976) (lf 121506572230797)) (node (lf 1564735) (lf 1134992876326420508) (lf 1564735) (lf 1564735)) (node (lf 1008927827197329564) (lf 9298167936022699835476) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1153060609204256988) (lf 9127100424) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1543577607) (lf 3440927) (lf 101165002326036) (lf 1543577607)) (node (lf 6715398561535624495238) (lf 6862945479326081286160) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233317385788735498) (lf 819750794793762862) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121032745) (lf 1044940126843371540) (lf 8121032745) (lf 8121032745))) (node (node (lf 10537246853) (lf 3162451) (lf 13153894436) (lf 10537246853)) (node (lf 91277957943850287122169870) (lf 8265123208911926280208) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 63227757764691) (lf 8265006138411358617658) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880275) (lf 891817741525762098) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910023) (lf 783715955024183312) (lf 891820483057057840) (lf 1677910023)) (node (lf 9076653868811560468630) (lf 1117009263874179096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 1117005965339246664) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238713) (lf 1099000918181838922) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 778267) (lf 927848738507571264) (lf 15838576700) (lf 778267)) (node (lf 106115624272032) (lf 8043744272225569259548) (lf 106115624272032) (lf 106115624272032)) (node (lf 141302345474209) (lf 127556167467103) (lf 141302345474209) (lf 141302345474209)) (node (lf 2056439) (lf 8560090965708674318344) (lf 2056439) (lf 2056439)))) (node (node (node (lf 40133852209159) (lf 3326251) (lf 111060607123476) (lf 40133852209159)) (node (lf 31339370061861) (lf 9150368766067990708240) (lf 31339370061861) (lf 31339370061861)) (node (lf 59929625469003) (lf 1008901980485648430) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255266859) (lf 122609103093796) (lf 8255266859) (lf 8255266859))) (node (node (lf 26939175854093) (lf 3375457) (lf 1099008059235991588) (lf 26939175854093)) (node (lf 4362477609) (lf 954855485616750616) (lf 4362477609) (lf 4362477609)) (node (lf 133605092909203) (lf 9150539925943575281722) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320661) (lf 990896933730746424) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10330428896601853558792) (lf 113260637044760) (lf 990907372917112880) (lf 10330428896601853558792)) (node (lf 106115288719529) (lf 9150341751067296202780) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555817045) (lf 954876376337989708) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599003) (lf 15571083368) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564815) (lf 138549404860488) (lf 9003056050843736145988) (lf 1564815)) (node (lf 97926681115943860034904130) (lf 6863008542915004121128) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876163) (lf 909801897895477256) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 8560172030501967134728) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 909804095509135372) (lf 1204359)) (node (lf 1008911880453062800) (lf 1008923977362178134) (lf 129757942218856) (lf 1008911880453062800)) (node (lf 98531217785703672605851654) (lf 9298023796645367906344) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 882810539720867852) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 3506491) (lf 93461709930532) (lf 1006739467)) (node (lf 127555698237576) (lf 9150449830861283524624) (lf 127555698237576) (lf 127555698237576)) (node (lf 1071978770998051014) (lf 864791188845625398) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 909419) (lf 105014769352746) (lf 909419) (lf 909419))) (node (node (lf 5570256915) (lf 3178869) (lf 129753513033766) (lf 5570256915)) (node (lf 12416606357) (lf 1135009369000722456) (lf 12416606357) (lf 12416606357)) (node (lf 134705007206611) (lf 1008911876090331200) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986896951) (lf 1044942878508122180) (lf 7986896951) (lf 7986896951))) (node (node (lf 33537050976269) (lf 819750800632234030) (lf 107764488110136) (lf 33537050976269)) (node (lf 1126004372998078634) (lf 7822284264148849655836) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 105181121531399715726983244) (lf 1135043453861691468) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 114852675792886373586534460) (lf 7231790284410349322248) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4630618117) (lf 3375385) (lf 120955675049996) (lf 4630618117)) (node (lf 56628540153895) (lf 1134986279256260624) (lf 56628540153895) (lf 56628540153895)) (node (lf 4899512329) (lf 8265069178910537269288) (lf 4899512329) (lf 4899512329)) (node (lf 16577798375) (lf 105013292957716) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143965709) (lf 3293509) (lf 11945787428) (lf 42333143965709)) (node (lf 1933482) (lf 7822347307946563190800) (lf 1933482) (lf 1933482)) (node (lf 630857) (lf 1135007169977614390) (lf 630857) (lf 630857)) (node (lf 892977) (lf 115461539381296) (lf 892977) (lf 892977))) (node (node (lf 10182981044251920580612) (lf 3441021) (lf 12348489776) (lf 10182981044251920580612)) (node (lf 93696104730989123407855638) (lf 116553870311448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12617996332616565440534) (lf 9298167925027583557696) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528306077753) (lf 1098987173548294214) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506572181645) (lf 1008906383028650038) (lf 13153894460) (lf 121506572181645)) (node (lf 516143) (lf 981870486714155036) (lf 516143) (lf 516143)) (node (lf 1135030266232471708) (lf 9298140915524447191126) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1007735) (lf 8117315064743311228936) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4765048839) (lf 3195173) (lf 9932603412) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 7822176171160722800656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 837765193303277614) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136904835915945) (lf 105014769303588) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5301739535) (lf 3391829) (lf 1098986069003108388) (lf 5301739535)) (node (lf 131403384971431) (lf 85767007469592) (lf 131403384971431) (lf 131403384971431)) (node (lf 63227623530515) (lf 927843783054786618) (lf 63227623530515) (lf 63227623530515)) (node (lf 16309182643) (lf 11946156082) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 107212047974416) (lf 990899676335603760) (lf 5838921751)) (node (lf 66524816023607) (lf 1117012562409111576) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139091) (lf 1008922871206674504) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315284664) (lf 990907379560972370) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86441664369572614215221262) (lf 5100863555) (lf 108864805060676) (lf 86441664369572614215221262)) (node (lf 1153027620231119008) (lf 9150593952646429409308) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1153045214564941984) (lf 666607518017028104) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023663) (lf 101164197019656) (lf 2023663) (lf 2023663)))) (node (node (node (lf 40134926016521) (lf 3244337) (lf 8117513229723985657876) (lf 40134926016521)) (node (lf 57728185999397) (lf 819734301850910736) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315497029) (lf 963865983540887598) (lf 7315497029) (lf 7315497029)) (node (lf 15906726091) (lf 778276) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140957193) (lf 3514795) (lf 11140464678) (lf 1140957193)) (node (lf 1466419) (lf 864786790262095896) (lf 1466419) (lf 1466419)) (node (lf 8929206032956583854226) (lf 9150566947541339553850) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662549) (lf 107764957872188) (lf 16443662549) (lf 16443662549))) (node (node (lf 6107144219) (lf 783715955829489692) (lf 15838576688) (lf 6107144219)) (node (lf 16711688377) (lf 783712101901647900) (lf 16711688377) (lf 16711688377)) (node (lf 51133398294605) (lf 1117005965339246668) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846250203) (lf 16376127604) (lf 16846250203) (lf 16846250203))) (node (node (lf 2214830105) (lf 116561319460940) (lf 127556637229126) (lf 2214830105)) (node (lf 97926681115943859833552900) (lf 7600878305864728363048) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 9127583752) (lf 1892547) (lf 1892547)) (node (lf 8657838145) (lf 8560181037701221892104) (lf 8657838145) (lf 8657838145)))))) (node (node (node (node (node (lf 155653) (lf 17249018049) (lf 120955406614536) (lf 155653)) (node (lf 4362346521) (lf 963883580894396494) (lf 129755928952906) (lf 4362346521)) (node (lf 1026937276495052932) (lf 837761894499958824) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990851) (lf 1044909887320743944) (lf 1990851) (lf 1990851))) (node (node (lf 79791760605869319544422404) (lf 3309875) (lf 134150351650836) (lf 79791760605869319544422404)) (node (lf 57728185999369) (lf 9150404794865009737744) (lf 57728185999369) (lf 57728185999369)) (node (lf 59929625468997) (lf 7822347324439237607470) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250155) (lf 129755190755364) (lf 16846250155) (lf 16846250155))) (node (node (lf 720655664502898824) (lf 3342691) (lf 101166210285606) (lf 720655664502898824)) (node (lf 11289920813158002606098) (lf 100060390408216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51132995624981) (lf 927847081589669952) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114405) (lf 127556167467068) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698127515) (lf 89620667269148) (lf 101167015591986) (lf 14698127515)) (node (lf 33539064487979) (lf 819740899189112860) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 1117009263874179148) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558125) (lf 1062970465587028060) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1597579) (lf 3293449) (lf 882782497342357516) (lf 1597579)) (node (lf 1368227) (lf 756683904919994384) (lf 1368227) (lf 1368227)) (node (lf 963883583311200390) (lf 1116985074618269736) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443580645) (lf 1004418175020449804) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033517067) (lf 3375425) (lf 4026925092) (lf 5033517067)) (node (lf 10994736881380117200906) (lf 981863889644355600) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302231113) (lf 9150449851752004452406) (lf 5302231113) (lf 5302231113)) (node (lf 16040943823) (lf 1004418177033715754) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161191059) (lf 3375481) (lf 801734196187250730) (lf 14161191059)) (node (lf 16376070322) (lf 1008911876090232856) (lf 16376070322) (lf 16376070322)) (node (lf 134705007206597) (lf 8043708263219759530048) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130775) (lf 909835989198389318) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127537679366701088780) (lf 107214061240366) (lf 111063023042616) (lf 85837127537679366701088780)) (node (lf 68723839311931) (lf 85767007830044) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733455517) (lf 9298122896727891165262) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719069) (lf 9002677715489687502856) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10000343173) (lf 3375389) (lf 882786895388770324) (lf 10000343173)) (node (lf 100617059377319) (lf 7084252365015470014480) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829979623499) (lf 9298113868637915480104) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781959) (lf 909832138022010900) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797112474236461060) (lf 3195211) (lf 111055640952868) (lf 9887797112474236461060)) (node (lf 1433647) (lf 9298086833846011674640) (lf 1433647) (lf 1433647)) (node (lf 794697) (lf 9150566945342316298294) (lf 794697) (lf 794697)) (node (lf 7852679219) (lf 120952655151152) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295408787) (lf 3408255) (lf 107756703416368) (lf 14295408787)) (node (lf 135802102669479) (lf 138546787221528) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 119852807848008) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259417144) (lf 14966931530) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 990878240020267148) (lf 105564055601216) (lf 13288128572) (lf 990878240020267148)) (node (lf 1581121) (lf 8043708243428550230044) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 9298167939321234718810) (lf 778319) (lf 778319)) (node (lf 909407) (lf 828737101985349640) (lf 909407) (lf 909407)))) (node (node (node (lf 11208351879) (lf 3162407) (lf 107762072190996) (lf 11208351879)) (node (lf 57727112241189) (lf 6862972500923845558288) (lf 57727112241189) (lf 57727112241189)) (node (lf 5167996997) (lf 7896071250339426730030) (lf 5167996997) (lf 5167996997)) (node (lf 1117020816129425576) (lf 105015708942372) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13892722831) (lf 3359067) (lf 14093533220) (lf 13892722831)) (node (lf 1071961176664227982) (lf 783718697226534936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410953392339) (lf 954865381221695546) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528306045013) (lf 1062972119552196658) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14429905047) (lf 954852740864573456) (lf 990900775847247920) (lf 14429905047)) (node (lf 66524816023593) (lf 6715371533333206204444) (lf 66524816023593) (lf 66524816023593)) (node (lf 120410684874907) (lf 1135024762163740744) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615731) (lf 1062972121699680338) (lf 8389615731) (lf 8389615731))) (node (node (lf 1826977) (lf 117660831105096) (lf 120959433146436) (lf 1826977)) (node (lf 680003) (lf 7084333443002902364200) (lf 680003) (lf 680003)) (node (lf 876647) (lf 860285394489851912) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 990866690986704904) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 8560280116893024223240) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 1135020366734786638) (lf 129756465823826) (lf 6510092321)) (node (lf 43435608825863) (lf 9297996775047603634216) (lf 43435608825863) (lf 43435608825863)) (node (lf 1876069) (lf 860268902083624972) (lf 1876069) (lf 1876069))) (node (node (lf 756683911430455428) (lf 3506487) (lf 91262686642212) (lf 756683911430455428)) (node (lf 128104447402121) (lf 837748700628860944) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 9150566940944269787182) (lf 1695823) (lf 1695823)) (node (lf 68726792478797) (lf 1004396186532397094) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 87970662170760) (lf 3244397) (lf 8560172046994641551398) (lf 87970662170760)) (node (lf 16308953267) (lf 1008906378532012056) (lf 16308953267) (lf 16308953267)) (node (lf 64327672045637) (lf 1008911876090298432) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549845) (lf 909834883244310596) (lf 16980549845) (lf 16980549845))) (node (node (lf 14698111115) (lf 1008895937198424092) (lf 127555295051826) (lf 14698111115)) (node (lf 94905178124558541550665770) (lf 837755297430192156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057741) (lf 1117010363385823308) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329235005) (lf 1099005865245966440) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1089541) (lf 3260685) (lf 101164465455116) (lf 1089541)) (node (lf 1315106069458231330) (lf 864770297587499024) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 4899528773) (lf 963862685006004264) (lf 4899528773) (lf 4899528773)) (node (lf 16443547845) (lf 1044940126306500620) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3506497) (lf 115454224236580) (lf 13624254603)) (node (lf 12550758539) (lf 927820693310636048) (lf 12550758539) (lf 12550758539)) (node (lf 6510207049) (lf 1008906378532159542) (lf 6510207049) (lf 6510207049)) (node (lf 16040714415) (lf 105015306240048) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 3506553) (lf 882803388063301680) (lf 14161240211)) (node (lf 1499191) (lf 116553870278680) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 9150539929242110165056) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781975) (lf 13288333382) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736230924) (lf 1008901984982138926) (lf 120958627840056) (lf 85837127663781805736230924)) (node (lf 1423205656265465914) (lf 981870486714122268) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 139103322218653) (lf 9150593980134220103758) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975708) (lf 828737101985251336) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 9932505108) (lf 13221666949)) (node (lf 127005875314855) (lf 7895909104260166680592) (lf 127005875314855) (lf 127005875314855)) (node (lf 99739700883462732043010058) (lf 9298167911833444024360) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 9932890132) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720901) (lf 3178833) (lf 129749620326436) (lf 86321394720901)) (node (lf 25841409253391) (lf 8265105194513416765456) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396644405983100600336) (lf 864793388137316410) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 16846332147) (lf 105015306321970) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295408773) (lf 734172510832263184) (lf 120952453562416) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 1117005965339246616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 954876376337989704) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775456441) (lf 1062960575552520266) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 778273) (lf 105558217089088) (lf 1062964968028782652) (lf 778273)) (node (lf 96718788228421268288241696) (lf 8265096193911231774748) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827023) (lf 107764958093380) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 1044909887320358920) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13356032135) (lf 3195179) (lf 9002893894868871446548) (lf 13356032135)) (node (lf 31338833174537) (lf 7822203192758487072784) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458688581) (lf 95662612480046) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742795) (lf 108858027065380) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706439) (lf 3539291) (lf 16375513124) (lf 13892706439)) (node (lf 35737416622097) (lf 92363808899096) (lf 35737416622097) (lf 35737416622097)) (node (lf 133604958691475) (lf 1116994970222952506) (lf 133604958691475) (lf 133604958691475)) (node (lf 13724936101522781798484) (lf 12819300408) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 84626873552489231146975240) (lf 10939334680) (lf 1044946171204288560) (lf 84626873552489231146975240)) (node (lf 12953526455) (lf 756690504405811228) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029609626) (lf 1117015860944044104) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 14967079004) (lf 8255135803) (lf 8255135803))) (node (node (lf 1826971) (lf 123158389325896) (lf 8560280149878373056580) (lf 1826971)) (node (lf 1728707) (lf 8264925063722461151272) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 882780300131205128) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 7305793433487435923464) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 76969035464716) (lf 1335429)) (node (lf 12953329809) (lf 1008922877850550356) (lf 127558113624156) (lf 12953329809)) (node (lf 56630687883271) (lf 7822284270745919422504) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047258149) (lf 105012756086796) (lf 7047258149) (lf 7047258149))) (node (node (lf 92368641532038) (lf 3391803) (lf 990883183660941348) (lf 92368641532038)) (node (lf 127554691580040) (lf 7896071233846752313360) (lf 127554691580040) (lf 127554691580040)) (node (lf 113813078204559) (lf 837769591349788726) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484325) (lf 1004418176765280294) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570207763) (lf 3457393) (lf 8707773021182350671910) (lf 5570207763)) (node (lf 102816619585683) (lf 954865381221548056) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544308438262509879316) (lf 954868679756578880) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147495) (lf 13154115652) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944730714125) (lf 107213658587176) (lf 1062950674377441336) (lf 15944730714125)) (node (lf 138001260109995) (lf 9150422815860589019164) (lf 138001260109995) (lf 138001260109995)) (node (lf 51132995575837) (lf 1135026961187029068) (lf 51132995575837) (lf 51132995575837)) (node (lf 114852675792889672658288700) (lf 76974940848136) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 107761535320076) (lf 4630585349)) (node (lf 1368103) (lf 981863889643962384) (lf 1368103) (lf 1368103)) (node (lf 4899528713) (lf 1134999473396219944) (lf 4899528713) (lf 4899528713)) (node (lf 7047274535) (lf 1098983321835044876) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3195205) (lf 129749620228132) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 1008885487811264528) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510206993) (lf 981884780365316150) (lf 6510206993) (lf 6510206993)) (node (lf 893033) (lf 107758515421232) (lf 893033) (lf 893033))) (node (node (lf 15944596496403) (lf 3375485) (lf 891813885987192880) (lf 15944596496403)) (node (lf 65424633258023) (lf 136347495497752) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002017000365523092) (lf 9150566950839874437184) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2039929) (lf 1044943972181205062) (lf 2039929) (lf 2039929))) (node (node (lf 88521223348365) (lf 100066497495094) (lf 8707908139066776682552) (lf 88521223348365)) (node (lf 532543) (lf 927827290380402716) (lf 532543) (lf 532543)) (node (lf 9298167940976811344028) (lf 9298276022413756923988) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1056891) (lf 990866690986508296) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 8117396136133673811988) (lf 2617319431)) (node (lf 8486322024707362447522) (lf 7084306408210998558736) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129207314800843) (lf 8264961095818015064110) (lf 129207314800843) (lf 129207314800843)) (node (lf 7047028777) (lf 1044916484390510612) (lf 7047028777) (lf 7047028777))) (node (node (lf 702640716170477700) (lf 3195219) (lf 990899676335603748) (lf 702640716170477700)) (node (lf 91277957943850287122137102) (lf 783712100156669976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 47834460741651) (lf 9150449853951027707962) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880243) (lf 1004411580500721714) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 878297594512916496) (lf 909834881834975280) (lf 3691192343)) (node (lf 1515577) (lf 1135023662652096536) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 1135020364117164104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 14094426194) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 188431) (lf 1008911880586788928) (lf 16375513148) (lf 188431)) (node (lf 140750441922744) (lf 8265105201110486532124) (lf 140750441922744) (lf 140750441922744)) (node (lf 140752589668572) (lf 129755190755423) (lf 140752589668572) (lf 140752589668572)) (node (lf 2056431) (lf 828737102253850632) (lf 2056431) (lf 2056431)))) (node (node (node (lf 40133852209157) (lf 3359023) (lf 8117477200926966628372) (lf 40133852209157)) (node (lf 26940786647049) (lf 9297942718657935556624) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132458688525) (lf 1116988373153153070) (lf 51132458688525) (lf 51132458688525)) (node (lf 7181262891) (lf 115461539381284) (lf 7181262891) (lf 7181262891))) (node (node (lf 26939175854089) (lf 3408225) (lf 828753594659766310) (lf 26939175854089)) (node (lf 3288670225) (lf 1008898681950502936) (lf 3288670225) (lf 3288670225)) (node (lf 8929206034056162730178) (lf 9298113878533520130106) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114419) (lf 1044940129259290680) (lf 16712114419) (lf 16712114419))) (node (node (lf 10330428900450345598984) (lf 116553870237720) (lf 1098993765584617520) (lf 10330428900450345598984)) (node (lf 136902151184567) (lf 9297915703657241051164) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555817037) (lf 963883575726948428) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980598971) (lf 15839256684) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826959) (lf 138551552344136) (lf 9003074065242245660740) (lf 1826959)) (node (lf 97926090784102505085681668) (lf 7084369471799921393704) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876131) (lf 945860934235734024) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 8707745983091911983112) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 9395535884) (lf 1335431)) (node (lf 303139) (lf 1008926174237950042) (lf 134155988795496) (lf 303139)) (node (lf 98531217821735768159698950) (lf 92364077596712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 891817738975625228) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885787659) (lf 3522875) (lf 882798990016725028) (lf 2885787659)) (node (lf 1400875) (lf 9298023783451228373008) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 864791189114060854) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 909415) (lf 1004400584847409194) (lf 909415) (lf 909415))) (node (node (lf 5570453523) (lf 3277173) (lf 8707908129171172032550) (lf 5570453523)) (node (lf 16443187379) (lf 105557948629016) (lf 16443187379) (lf 16443187379)) (node (lf 121510330785941) (lf 1116998268757835840) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986798647) (lf 1044942872669577284) (lf 7986798647) (lf 7986798647))) (node (node (lf 51129237020685) (lf 837765199141748782) (lf 8560172056890246201400) (lf 51129237020685)) (node (lf 1126004372998078618) (lf 8043645193033766928412) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890978005) (lf 7896161339924160348238) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067245805) (lf 7305577260705321746440) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2483200005) (lf 3408153) (lf 127552744914956) (lf 2483200005)) (node (lf 30239724199943) (lf 6198808649475800924176) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259970569) (lf 9150512894450206359592) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 81370236190740) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887580933094851559428) (lf 3342661) (lf 101159096746020) (lf 9887580933094851559428)) (node (lf 15839084684) (lf 7896134284241535614992) (lf 15839084684) (lf 15839084684)) (node (lf 5167980561) (lf 8265096208204882935862) (lf 5167980561) (lf 5167980561)) (node (lf 860209) (lf 1564720) (lf 860209) (lf 860209))) (node (node (lf 10182981046450943836164) (lf 3506557) (lf 990893079265738800) (lf 10182981046450943836164)) (node (lf 93696104730989123407757334) (lf 117653516156952) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104422856248672278) (lf 9298276011418640646208) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515496) (lf 945866978798223434) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 720662262378037388) (lf 107214866546746) (lf 990899676335603772) (lf 720662262378037388)) (node (lf 1581247) (lf 1008892084881031196) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 9150593984532266614870) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 8560036922513145774088) (lf 1007727) (lf 1007727)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 990873288056471572) (lf 9597689991)) (node (lf 1384489) (lf 8264898028930557345808) (lf 1384489) (lf 1384489)) (node (lf 981897982089117834) (lf 9297996778346138517550) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835899561) (lf 12818186276) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5301985295) (lf 3359063) (lf 13288128548) (lf 5301985295)) (node (lf 131403384971407) (lf 954848888546885656) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020456222141603906) (lf 954865381221662778) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 14966734898) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 89619861962768) (lf 1044942872669356080) (lf 12282159251)) (node (lf 31339772715033) (lf 1117015860944044056) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733439131) (lf 1117009263874179144) (lf 121510733439131) (lf 121510733439131)) (node (lf 1121531563521933496) (lf 1044950575089516626) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1319067) (lf 13086851144) (lf 111063828348996) (lf 1319067)) (node (lf 1597507) (lf 9298167905236374257692) (lf 1597507) (lf 1597507)) (node (lf 140752589668512) (lf 105012487553032) (lf 140752589668512) (lf 140752589668512)) (node (lf 2023647) (lf 8560117987306438590472) (lf 2023647) (lf 2023647)))) (node (node (node (lf 40134926082057) (lf 3309873) (lf 9002956945263654748180) (lf 40134926082057)) (node (lf 57727112224777) (lf 819734302119346192) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167947789) (lf 981880382318805038) (lf 5167947789) (lf 5167947789)) (node (lf 15906726059) (lf 1826852) (lf 15906726059) (lf 15906726059))) (node (node (lf 3288473613) (lf 3539297) (lf 990883183661023270) (lf 3288473613)) (node (lf 63225610002451) (lf 95662343831576) (lf 63225610002451) (lf 63225610002451)) (node (lf 8929206034056095482002) (lf 9150593969139103825978) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 108864469516348) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6107389979) (lf 864780749122306076) (lf 16375513136) (lf 6107389979)) (node (lf 16711622825) (lf 783712102170083356) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605909) (lf 1135020364117164108) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 16375513183) (lf 16846250171) (lf 16846250171))) (node (node (lf 2214830097) (lf 123156241842252) (lf 129755660517446) (lf 2214830097)) (node (lf 125358554259650) (lf 8264961092519480180776) (lf 125358554259650) (lf 125358554259650)) (node (lf 1892515) (lf 14966390792) (lf 1892515) (lf 1892515)) (node (lf 17249050873) (lf 111059801817096) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 90119) (lf 17248821441) (lf 127552476479496) (lf 90119)) (node (lf 6509830169) (lf 963883583041880142) (lf 8707908148962381332554) (lf 6509830169)) (node (lf 1630279) (lf 837761894768394280) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 1062954524547579912) (lf 1990819) (lf 1990819))) (node (node (lf 79791760605869320014209028) (lf 3326259) (lf 8707854076080038838292) (lf 79791760605869320014209028)) (node (lf 89464347826477860678582280) (lf 9297978747454954586128) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 51132458639373) (lf 8265069182209072152622) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772246187) (lf 129749620613156) (lf 15772246187) (lf 15772246187))) (node (node (lf 720655664502898824) (lf 3211625) (lf 8560118003799113007142) (lf 720655664502898824)) (node (lf 11289920815357025861650) (lf 100060658843672) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327135158341) (lf 954868679756546112) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114389) (lf 891820491177246788) (lf 16712114389) (lf 16712114389))) (node (node (lf 12550627475) (lf 85767007789084) (lf 882803388063383602) (lf 12550627475)) (node (lf 32439015923739) (lf 7822239228152575868956) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555767885) (lf 1135023662652096588) (lf 53332555767885) (lf 53332555767885)) (node (lf 70926889558077) (lf 1098999268176199772) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1335443) (lf 3326217) (lf 909804095509233676) (lf 1335443)) (node (lf 1400995) (lf 783705503086870544) (lf 1400995) (lf 1400995)) (node (lf 1035941177349128326) (lf 1134999473396187176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638241477) (lf 12818939916) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 3408193) (lf 107756703318052) (lf 9597722763)) (node (lf 12550791339) (lf 1008885487811231760) (lf 12550791339) (lf 12550791339)) (node (lf 6510207053) (lf 100060658991158) (lf 6510207053) (lf 6510207053)) (node (lf 16040943791) (lf 12819185706) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 3408249) (lf 101166478721066) (lf 12013723795)) (node (lf 134152768077972) (lf 1116998268757737496) (lf 134152768077972) (lf 134152768077972)) (node (lf 121510330671253) (lf 8265069192104676802624) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 945864786217418822) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736280084) (lf 95668450983982) (lf 8560199078488010473528) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 927827290380369948) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766813) (lf 8265123242996786741326) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653533) (lf 747672307484622856) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221568645) (lf 3391773) (lf 9932406804) (lf 13221568645)) (node (lf 96218610196615) (lf 702640711539064848) (lf 96218610196615) (lf 96218610196615)) (node (lf 50032947060747) (lf 8265105207707556298792) (lf 50032947060747) (lf 50032947060747)) (node (lf 16577781927) (lf 909808494965243924) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720907) (lf 3260747) (lf 491556) (lf 86321394720907)) (node (lf 26941189349415) (lf 7896161305839299887120) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510157841) (lf 9150593966940080570422) (lf 6510157841) (lf 6510157841)) (node (lf 8255332403) (lf 127556167467056) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537312389) (lf 3441023) (lf 108856349261872) (lf 10537312389)) (node (lf 100617327796375) (lf 963883575726948376) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951430) (lf 123151745384520) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710125199416) (lf 990902975072010314) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 990879889489035404) (lf 107215269199936) (lf 1044943972181000252) (lf 990879889489035404)) (node (lf 35738222010417) (lf 8265069172313467502620) (lf 35738222010417) (lf 35738222010417)) (node (lf 1843423) (lf 9298276025712291807322) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 74770817613832) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355835527) (lf 3211559) (lf 8117450179329202356244) (lf 13355835527)) (node (lf 31339370061863) (lf 7084333429808762830864) (lf 31339370061863) (lf 31339370061863)) (node (lf 6241755211) (lf 8265006131814288850990) (lf 6241755211) (lf 6241755211)) (node (lf 136355080093864) (lf 12818284580) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 11745222795) (lf 3391835) (lf 14764703780) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 819747494782369816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605092925651) (lf 963872580610654266) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936103172250681444) (lf 882810542673657912) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 963870385950048390) (lf 954870333050617872) (lf 1044943972181000240) (lf 963870385950048390)) (node (lf 66524816023577) (lf 6862945485923151052828) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675210) (lf 1008926169741606984) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615723) (lf 1098993770618060882) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269911) (lf 119857706909768) (lf 127556503011396) (lf 1269911)) (node (lf 1614019) (lf 783718698971414568) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 860288693024784392) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 1044909887320457224) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 8707908112678497615880) (lf 1106053)) (node (lf 10805813393) (lf 981901280086278228) (lf 134154512400466) (lf 10805813393)) (node (lf 56630687899719) (lf 864783492264230952) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315726437) (lf 105012755988492) (lf 7315726437) (lf 7315726437))) (node (node (lf 79174032212100) (lf 3522871) (lf 882796790993436708) (lf 79174032212100)) (node (lf 128105521160329) (lf 864770298124697616) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302214727) (lf 9150593962542034059310) (lf 5302214727) (lf 5302214727)) (node (lf 8389501005) (lf 1004400584578973734) (lf 8389501005) (lf 8389501005))) (node (node (lf 87970662154376) (lf 3285391) (lf 8707745999584586399782) (lf 87970662154376)) (node (lf 12550824083) (lf 1116992771199516696) (lf 12550824083) (lf 12550824083)) (node (lf 51132995510293) (lf 1116998268757803072) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443547861) (lf 945863686705791044) (lf 16443547861) (lf 16443547861))) (node (node (lf 14698373275) (lf 1008913529384468508) (lf 882806686598266936) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 837755297698627612) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555702301) (lf 1135024762163740748) (lf 53332555702301) (lf 53332555702301)) (node (lf 68726792364093) (lf 1099008064269221996) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 872488965) (lf 3293453) (lf 882782497342455820) (lf 872488965)) (node (lf 10773348921001831055364) (lf 79169669234704) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729259987013) (lf 981877083783921704) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099008067021611204) (lf 1044912086343999500) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 11476787339) (lf 3522881) (lf 393252) (lf 11476787339)) (node (lf 15772115115) (lf 954842291477512208) (lf 15772115115) (lf 15772115115)) (node (lf 647241) (lf 1116992771199664182) (lf 647241) (lf 647241)) (node (lf 1076488969238724782) (lf 105015708942384) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14161436819) (lf 3539321) (lf 11945787440) (lf 14161436819)) (node (lf 31339772796967) (lf 117653516124184) (lf 31339772796967) (lf 31339772796967)) (node (lf 990909030104334484) (lf 9298113881832055013440) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781943) (lf 14966898758) (lf 16577781943) (lf 16577781943))) (node (node (lf 86322065875085) (lf 1116988376039227438) (lf 127555697705016) (lf 86322065875085)) (node (lf 1423205656064114716) (lf 1008892084880998428) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 139103053717661) (lf 9298122900026426048596) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609606910172) (lf 74770817515528) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 882786900221427845) (lf 3359007) (lf 990873288056373268) (lf 882786900221427845)) (node (lf 100617059360903) (lf 6420223621556246741008) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291179273090748661770) (lf 7084369475098456277038) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032805) (lf 14966489108) (lf 8121032805) (lf 8121032805))) (node (node (lf 9731940485) (lf 3211601) (lf 134148203708452) (lf 9731940485)) (node (lf 61026049810471) (lf 9150548910053085855760) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 7822284280641524072506) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 122607492366386) (lf 16443662547) (lf 16443662547))) (node (node (lf 954848892909928580) (lf 756694357259911184) (lf 127550328635440) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 963886874261880856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 981897974504865864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 1062960569982378058) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 221207) (lf 107215269232704) (lf 14764703804) (lf 221207)) (node (lf 96718788228421268288176160) (lf 9150539909450900865052) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1843297) (lf 108864469721158) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 1098953083654111240) (lf 2105567) (lf 2105567)))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 108861583835156) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 7895990169053459496976) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710789) (lf 954858784151896110) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 111063492804644) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892968591) (lf 3277149) (lf 1044956066809085988) (lf 13892968591)) (node (lf 4362477615) (lf 92364077334552) (lf 4362477615) (lf 4362477615)) (node (lf 133605361377491) (lf 1135009369000869946) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250566740) (lf 12348809272) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10330320810210796666888) (lf 13086818328) (lf 1062960569982206000) (lf 10330320810210796666888)) (node (lf 12416639145) (lf 7822176177757792567324) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956382669815962) (lf 1135030259721961544) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 15570821224) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237135) (lf 136350381572168) (lf 9003002007648207601732) (lf 1237135)) (node (lf 1613893) (lf 9150368779262130241576) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 891817738707189768) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 7748515291257270468616) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 76969840771084) (lf 1597573)) (node (lf 15100813457) (lf 1135023667417153620) (lf 129757136912476) (lf 15100813457)) (node (lf 98531217821735768226848834) (lf 8265006128515753967656) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852630117) (lf 860285394758287372) (lf 7852630117) (lf 7852630117))) (node (node (lf 92368641532036) (lf 3440955) (lf 1044926379994693668) (lf 92368641532036)) (node (lf 1044936279962468488) (lf 8043645186436697161744) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717199) (lf 7822257256844736544822) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554371817700) (lf 12819152934) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3422740499) (lf 3482023) (lf 120957419880486) (lf 3422740499)) (node (lf 133603213598867) (lf 1008908577555300376) (lf 133603213598867) (lf 133603213598867)) (node (lf 12544308438262509764628) (lf 963875879145537600) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121147479) (lf 14966882372) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888187405) (lf 92364077555752) (lf 7305793459875714990136) (lf 18143888187405)) (node (lf 138001260044443) (lf 864776895194464284) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718556701) (lf 1117015860944044108) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 9002641686692668473352) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409392645) (lf 3293461) (lf 108861046964236) (lf 1409392645)) (node (lf 30239724216359) (lf 1008885487810838544) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 7822347321140702724136) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 105013292859412) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 3227973) (lf 134148203610148) (lf 7453250302387237781643)) (node (lf 15906201741) (lf 1116971880478769168) (lf 15906201741) (lf 15906201741)) (node (lf 647185) (lf 1008906378532192310) (lf 647185) (lf 647185)) (node (lf 7315726385) (lf 108864469516336) (lf 7315726385) (lf 7315726385))) (node (node (lf 46731190542357) (lf 3391869) (lf 909828284765110320) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 138546787188760) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653250196) (lf 9298140903429819285568) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440393833) (lf 1062958376529264710) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 121506840682645) (lf 954870335600754742) (lf 891820483057057852) (lf 121506840682645)) (node (lf 516155) (lf 954848888547278876) (lf 516155) (lf 516155)) (node (lf 1135030266232520860) (lf 8265123247394833252438) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056887) (lf 1044909887320260616) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4764803079) (lf 3522847) (lf 8560117993903508357140) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 756683907067609104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410416439435) (lf 9150404811357684154414) (lf 120410416439435) (lf 120410416439435)) (node (lf 66527500509225) (lf 1062954525352886292) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1171471) (lf 3277139) (lf 1044942872669356068) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 864776894657298456) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 63228026200147) (lf 9298023806540972556346) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846315731) (lf 1004413779524010034) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838675991) (lf 878307490117713936) (lf 945863679390810160) (lf 5838675991)) (node (lf 35737953558569) (lf 981902372551442456) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357895706) (lf 963886874261880904) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284712) (lf 14093639762) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 778263) (lf 1116998271643877440) (lf 1044956066809086012) (lf 778263)) (node (lf 1153027620231119008) (lf 8265123215508996046876) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123709958095008) (lf 860264503768612872) (lf 123709958095008) (lf 123709958095008)) (node (lf 2056415) (lf 7231952413996934955016) (lf 2056415) (lf 2056415)))) (node (node (node (lf 22541666230281) (lf 3457327) (lf 8707773011286746021908) (lf 22541666230281)) (node (lf 57727649128485) (lf 6863008529720864587792) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551710733) (lf 1135002771931070510) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 115455096930340) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973577) (lf 3440993) (lf 91263492030502) (lf 1140973577)) (node (lf 4362477585) (lf 1116985074618007576) (lf 4362477585) (lf 4362477585)) (node (lf 8043744303020015894674) (lf 8043744288718243676218) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664576213) (lf 1062954527768805432) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10330428900450345582600) (lf 136350381572120) (lf 14764703792) (lf 10330428900450345582600)) (node (lf 136901614297257) (lf 6862972507520915324956) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057755) (lf 981897974504865868) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 15838576735) (lf 16846315739) (lf 16846315739))) (node (node (lf 8191210140627507527822) (lf 113262784528460) (lf 115462009143366) (lf 8191210140627507527822)) (node (lf 97926681079912863791333380) (lf 819747495990444072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 945830694914506760) (lf 1925351) (lf 1925351)) (node (lf 1056865) (lf 9002893888271801679880) (lf 1056865) (lf 1056865))))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 1044912086343516172) (lf 1597575)) (node (lf 319523) (lf 1008926176385433690) (lf 8707908158857985982556) (lf 319523)) (node (lf 127008023109831) (lf 927833887450136616) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852564517) (lf 909832137485139980) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033271307) (lf 3277117) (lf 11408850980) (lf 5033271307)) (node (lf 10994520702000933650442) (lf 79169938063376) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1071978770998050958) (lf 7822284278442500816950) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 909391) (lf 882810541734133802) (lf 909391) (lf 909391))) (node (node (lf 10134659219) (lf 3309941) (lf 93462515286058) (lf 10134659219)) (node (lf 16443138197) (lf 105558217064472) (lf 16443138197) (lf 16443138197)) (node (lf 134704470319301) (lf 1135012667535753280) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986667575) (lf 1062957277017636932) (lf 7986667575) (lf 7986667575))) (node (node (lf 51131384569877) (lf 864786796906020910) (lf 8707746009480191049784) (lf 51131384569877)) (node (lf 1126004372998013082) (lf 8265006121918684200988) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139103322218715) (lf 8043735292514105196622) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245789) (lf 7748299118475156291592) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 129751768203276) (lf 4630683653)) (node (lf 56628540203047) (lf 6420169578360718196752) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028745) (lf 8043735271623384268840) (lf 7047028745) (lf 7047028745)) (node (lf 15638257831) (lf 882810540257738772) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797105876965343236) (lf 3162439) (lf 12348489764) (lf 9887797105876965343236)) (node (lf 15839084684) (lf 8043708236831480463376) (lf 15839084684) (lf 15839084684)) (node (lf 794701) (lf 9150539923744552026166) (lf 794701) (lf 794701)) (node (lf 13577380159482921549872) (lf 778288) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 10182981046451145187332) (lf 3539325) (lf 1044936275599491120) (lf 10182981046451145187332)) (node (lf 101717107957927) (lf 119852807847960) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248573974) (lf 113254932774984) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 113643749955258445950943288) (lf 1004418179181199434) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8117288054694580748428) (lf 102265520750650) (lf 1044942872669356092) (lf 8117288054694580748428)) (node (lf 1564859) (lf 1116978477548535836) (lf 1564859) (lf 1564859)) (node (lf 794719) (lf 9298167937122211463254) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 765686706665242632) (lf 1007711) (lf 1007711)))) (node (node (node (lf 10134560903) (lf 3260709) (lf 7305793440084505690132) (lf 10134560903)) (node (lf 26940786663461) (lf 9150341744470226436112) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053955576127045770) (lf 864786790799114286) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136355080093924) (lf 6375735332) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9731956875) (lf 3408215) (lf 13556596772) (lf 9731956875)) (node (lf 855780147877691534) (lf 1008892084880637976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438002440724053245970) (lf 1008908577555415098) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 990896933328093234) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 79169938022416) (lf 1062957271447273520) (lf 14429642899)) (node (lf 66524279136297) (lf 1135030259721961496) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139083) (lf 1135023662652096584) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315186360) (lf 1044950569250971730) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1319063) (lf 113262784528456) (lf 115461874925636) (lf 1319063)) (node (lf 565315) (lf 9298275991627431346204) (lf 565315) (lf 565315)) (node (lf 843877) (lf 74773166325768) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 882780298319200264) (lf 2023615) (lf 2023615)))) (node (node (node (lf 79790579942186610048679940) (lf 3162419) (lf 120956211920916) (lf 79790579942186610048679940)) (node (lf 31339370061833) (lf 7822239221555506102288) (lf 31339370061833) (lf 31339370061833)) (node (lf 7315628109) (lf 1008901980485681198) (lf 7315628109) (lf 7315628109)) (node (lf 16040943819) (lf 120959097602084) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288473609) (lf 3162467) (lf 1044926379994775590) (lf 3288473609)) (node (lf 63225878437907) (lf 95662612267032) (lf 63225878437907) (lf 63225878437907)) (node (lf 1744981) (lf 9298167921729048674362) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 122609640030268) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537361555) (lf 89620667236380) (lf 1062970465587003440) (lf 10537361555)) (node (lf 136902151184553) (lf 8264925057125391384604) (lf 136902151184553) (lf 136902151184553)) (node (lf 51133398294557) (lf 963886874261880908) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 16376389748) (lf 16846119099) (lf 16846119099))) (node (node (lf 4362346525) (lf 123158389325900) (lf 115462277578826) (lf 4362346525)) (node (lf 116561454579844) (lf 9150404808059149271080) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990891) (lf 990896930509520904) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 8707773004689676255240) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 155655) (lf 1157563659344150720) (lf 129751499767816) (lf 155655)) (node (lf 4362346513) (lf 1008919577168183374) (lf 120960372670546) (lf 4362346513)) (node (lf 47834058006599) (lf 7822257249148155150376) (lf 47834058006599) (lf 47834058006599)) (node (lf 1597603) (lf 1062924286098661384) (lf 1597603) (lf 1597603))) (node (node (lf 92918464454791) (lf 3359031) (lf 9003001981259928535060) (lf 92918464454791)) (node (lf 101716168335497) (lf 7084387473004291375120) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551661581) (lf 8265096203806836424750) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 129757338239012) (lf 1941613) (lf 1941613))) (node (node (lf 79724123619464) (lf 3342697) (lf 7453367402570055188518) (lf 79724123619464)) (node (lf 12550856883) (lf 954863182198259736) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 963875879145504832) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461525) (lf 891820484734795844) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14698111123) (lf 927831143905607708) (lf 107764085456946) (lf 14698111123)) (node (lf 67623924949035) (lf 8264961085922410414108) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057749) (lf 981902372551442508) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366109) (lf 1062977068226936936) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597587) (lf 3178765) (lf 9395634188) (lf 1597587)) (node (lf 1466531) (lf 819734300642705424) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 927833887450169384) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 9396019212) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403029131) (lf 3440961) (lf 108856349163556) (lf 10403029131)) (node (lf 11745452171) (lf 1116971880478736400) (lf 11745452171) (lf 11745452171)) (node (lf 647245) (lf 954863182198407222) (lf 647245) (lf 647245)) (node (lf 16040911055) (lf 990896932791222314) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 3424633) (lf 107763548586026) (lf 14161207443)) (node (lf 16376021140) (lf 5100863512) (lf 16376021140) (lf 16376021140)) (node (lf 134705007206549) (lf 7896161332227578953792) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880279) (lf 1004418178912763974) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736280076) (lf 954858789453594670) (lf 8707773031077955321912) (lf 85837127663781805736280076)) (node (lf 68723839311901) (lf 954848888547246108) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218709) (lf 9150566958536455831630) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664527069) (lf 765686706262540296) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10000375941) (lf 3440925) (lf 81367887380500) (lf 10000375941)) (node (lf 127005338443943) (lf 702640711807500304) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829979607051) (lf 9150566937645734903848) (lf 58829979607051) (lf 58829979607051)) (node (lf 15503777959) (lf 945837291984273428) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731940491) (lf 3293515) (lf 120952453562404) (lf 9731940491)) (node (lf 26941189349391) (lf 8043735258429244735504) (lf 26941189349391) (lf 26941189349391)) (node (lf 598033) (lf 9298167919530025418806) (lf 598033) (lf 598033)) (node (lf 7718199347) (lf 129749620613168) (lf 7718199347) (lf 7718199347))) (node (node (lf 117108525670533) (lf 3506559) (lf 111055640952880) (lf 117108525670533)) (node (lf 135801968418983) (lf 981897974504865816) (lf 135801968418983) (lf 135801968418983)) (node (lf 999917328870719638) (lf 136347495530568) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554793) (lf 1044946177043005514) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270363) (lf 105558217064483) (lf 13556596796) (lf 270363)) (node (lf 70922862534705) (lf 7896161312436369653788) (lf 70922862534705) (lf 70922862534705)) (node (lf 1827035) (lf 9298276029010826690656) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 882780298319101960) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208417415) (lf 3424553) (lf 8560172037099036901396) (lf 11208417415)) (node (lf 26940786663433) (lf 783705504831881232) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315497035) (lf 9150449847353957941294) (lf 7315497035) (lf 7315497035)) (node (lf 136355080077480) (lf 107764957872164) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 13892706443) (lf 3440987) (lf 15570108452) (lf 13892706443)) (node (lf 35737416622121) (lf 837761893560287256) (lf 35737416622121) (lf 35737416622121)) (node (lf 118211795902611) (lf 981886979388571706) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936103172250681428) (lf 909832140437930040) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 31337759301641) (lf 1008895936393117712) (lf 13556596784) (lf 31337759301641)) (node (lf 66524279021593) (lf 7084306414808068325404) (lf 66524279021593) (lf 66524279021593)) (node (lf 8191345281055680184474) (lf 1117012562409111624) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 14765514844) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269903) (lf 119859854393416) (lf 129755526299716) (lf 1269903)) (node (lf 1630403) (lf 783718699239850024) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 74773166522376) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 1062924286098374664) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 666609713886167052) (lf 1138821)) (node (lf 12953329821) (lf 1008922875703066708) (lf 9003002015344788996178) (lf 12953329821)) (node (lf 47833655336967) (lf 864783492532666408) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852597349) (lf 76972189581324) (lf 7852597349) (lf 7852597349))) (node (node (lf 756683911430455428) (lf 3277113) (lf 909818389160312868) (lf 756683911430455428)) (node (lf 101166412513416) (lf 864770298393133072) (lf 101166412513416) (lf 101166412513416)) (node (lf 5302214671) (lf 9298167915131978907694) (lf 5302214671) (lf 5302214671)) (node (lf 13429788191944845590604) (lf 882796792805621798) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1204243) (lf 3375473) (lf 108862791794726) (lf 1204243)) (node (lf 16308986035) (lf 102259413696536) (lf 16308986035) (lf 16308986035)) (node (lf 64327672045589) (lf 1135012667535720512) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298276040563618513108) (lf 945863680263340100) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8043618171440365453450) (lf 783718705078321192) (lf 12348522552) (lf 8043618171440365453450)) (node (lf 94905178124558541550600218) (lf 7822257242551085383708) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057693) (lf 1008926169741606988) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419804) (lf 630578717038575624) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1409359877) (lf 3326221) (lf 9395732492) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 79169937670160) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 40136939708425) (lf 1008898681950797864) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 1062926485121916940) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3547567) (lf 120952453464100) (lf 11476885643)) (node (lf 15771984011) (lf 963849490866470928) (lf 15771984011) (lf 15771984011)) (node (lf 5302198289) (lf 954863182198439990) (lf 5302198289) (lf 5302198289)) (node (lf 909421) (lf 12818284592) (lf 909421) (lf 909421))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 101159096746032) (lf 7748434236364146507923)) (node (lf 65424767508531) (lf 119852807815192) (lf 65424767508531) (lf 65424767508531)) (node (lf 1098999269653364884) (lf 8043744292016778559552) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577650871) (lf 990900782491205702) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572230805) (lf 1135002774548742190) (lf 129754720993336) (lf 121506572230805)) (node (lf 1423205656265465884) (lf 1116978477548503068) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1135030266232520916) (lf 8265123246295321624660) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1139548161054703836) (lf 882780298319003656) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1105927) (lf 3408159) (lf 1098959680723877908) (lf 1105927)) (node (lf 127005875364007) (lf 6715371526736136437776) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233316286277107722) (lf 819750794525327406) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8121032777) (lf 990873288258060308) (lf 8121032777) (lf 8121032777))) (node (node (lf 10537279629) (lf 3244369) (lf 909834881834975268) (lf 10537279629)) (node (lf 91277957943850287122169894) (lf 9298122862643030704144) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 50033618231379) (lf 8043645209526441345082) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 882810542271004722) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 756683906732064784) (lf 129749620326448) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1008922871206674456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 1008919572671742024) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 1062972121162809418) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 221199) (lf 927847087293972544) (lf 15570108476) (lf 221199)) (node (lf 96718788228421268019740704) (lf 9298113862040845713436) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 12987084341976450695200) (lf 1564767) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 97865662087176) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1122313) (lf 3260715) (lf 8560181044298291658772) (lf 1122313)) (node (lf 57727112241161) (lf 8264925050528321617936) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 963865983540854830) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 111057050353700) (lf 7449960491) (lf 7449960491))) (node (node (lf 1187857) (lf 3318163) (lf 1062977062656868388) (lf 1187857)) (node (lf 3288719377) (lf 927833887449874456) (lf 3288719377) (lf 3288719377)) (node (lf 120410953375891) (lf 8265096210403906191418) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 14966784056) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330428900450345598996) (lf 5100822552) (lf 14093533232) (lf 10330428900450345598996)) (node (lf 16711622839) (lf 8264898035527627112476) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 1135043453861691464) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 15570108511) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564823) (lf 136352529055816) (lf 8707908145663846449220) (lf 1564823)) (node (lf 46734412161093) (lf 9297942731852075089960) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 909832137216704520) (lf 1990885) (lf 1990885)) (node (lf 1056889) (lf 107761266884616) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 882782497342259212) (lf 1138823)) (node (lf 15101075617) (lf 1008923975214694486) (lf 134155183489116) (lf 15101075617)) (node (lf 98530627489893313900199942) (lf 9150449844055423057960) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693637) (lf 1004400582834143244) (lf 7315693637) (lf 7315693637))) (node (node (lf 1138699) (lf 3473723) (lf 1062940778772611108) (lf 1138699)) (node (lf 1044936279962468488) (lf 8265006115321614434320) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532684431) (lf 8264979114614571089974) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 14966636582) (lf 1957999) (lf 1957999))) (node (node (lf 3422773267) (lf 3539313) (lf 127554489745446) (lf 3422773267)) (node (lf 8929061901273685835922) (lf 1116994970222805016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785989) (lf 981890277923455040) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147447) (lf 990899676537126980) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537319477261) (lf 1008898686447255592) (lf 7453367412465659838520) (lf 33537319477261)) (node (lf 855786745484361882) (lf 864776895462899740) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725718491165) (lf 1135030259721961548) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852565098911132447113276) (lf 666607514057605128) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483134469) (lf 3326229) (lf 111060070252556) (lf 2483134469)) (node (lf 30239321546759) (lf 1116971880478343184) (lf 30239321546759) (lf 30239321546759)) (node (lf 7047028805) (lf 7896134297435675148328) (lf 7047028805) (lf 7047028805)) (node (lf 16040927463) (lf 860280997248581652) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 3260741) (lf 97860561813540) (lf 1155085)) (node (lf 1392780) (lf 1134986279256686608) (lf 1392780) (lf 1392780)) (node (lf 6510190665) (lf 1116992771199696950) (lf 6510190665) (lf 6510190665)) (node (lf 1056877) (lf 111063492804656) (lf 1056877) (lf 1056877))) (node (node (lf 10182728842672787832836) (lf 3416479) (lf 945857082320945200) (lf 10182728842672787832836)) (node (lf 93696104730989123407855654) (lf 113254932774936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 9150593972437638709312) (lf 1761367) (lf 1761367)) (node (lf 70926621122665) (lf 1062958370959122502) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 121506840682637) (lf 963877534855512118) (lf 909834881834975292) (lf 121506840682637)) (node (lf 516151) (lf 963856087936237596) (lf 516151) (lf 516151)) (node (lf 1135028616763703452) (lf 9150566962934502342742) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056863) (lf 91268592222216) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2617368583) (lf 3178789) (lf 8707691946493453205524) (lf 2617368583)) (node (lf 8486322021408760414342) (lf 756683907336044560) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129206509461643) (lf 7084387489496965791790) (lf 129206509461643) (lf 129206509461643)) (node (lf 108807751456828358694338600) (lf 1062930883168428052) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3154255887) (lf 3342675) (lf 1062957271447273508) (lf 3154255887)) (node (lf 96218744414351) (lf 85766739034136) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033483997203) (lf 102259682246714) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315699) (lf 12819251250) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838659603) (lf 89619861930000) (lf 13153894448) (lf 5838659603)) (node (lf 35737953558553) (lf 1008923970718318616) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439179) (lf 981901273039798344) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812360888) (lf 14966997074) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 778255) (lf 10939367496) (lf 1062977062656868412) (lf 778255)) (node (lf 140750441922720) (lf 9298140883638609985564) (lf 140750441922720) (lf 140750441922720)) (node (lf 1153045214564941984) (lf 860268901815189512) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056383) (lf 7305739390291907379208) (lf 2056383) (lf 2056383)))) (node (node (node (lf 40133852274697) (lf 3211569) (lf 115458653700116) (lf 40133852274697)) (node (lf 31338833158153) (lf 7084369458605781860368) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241755205) (lf 954858784151928878) (lf 6241755205) (lf 6241755205)) (node (lf 16846266603) (lf 1564708) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175837705) (lf 3490145) (lf 882796790993518630) (lf 26939175837705)) (node (lf 11215908654132681310224) (lf 1134999473395925016) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8929188018558074372242) (lf 8265105217603160948794) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549875) (lf 1062950674377728056) (lf 16980549875) (lf 16980549875))) (node (node (lf 3959660571) (lf 136352529055768) (lf 15570108464) (lf 3959660571)) (node (lf 12953526441) (lf 7084333436405832597532) (lf 12953526441) (lf 12953526441)) (node (lf 53332555816989) (lf 1008919572671742028) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 15839518828) (lf 16846315707) (lf 16846315707))) (node (node (lf 1318945) (lf 116559171977292) (lf 120959567364166) (lf 1318945)) (node (lf 97926681115941660810297348) (lf 819747496258879528) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 12818907144) (lf 1990887) (lf 1990887)) (node (lf 1056833) (lf 108860778528776) (lf 1056833) (lf 1056833))))) (node (node (node (node (lf 1204363) (lf 3211529) (lf 8560036924712169029644) (lf 1204363)) (node (lf 352291) (lf 1117015863829921888) (lf 352291) (lf 352291)) (node (lf 118211393151111) (lf 954855485617012776) (lf 118211393151111) (lf 118211393151111)) (node (lf 6778560549) (lf 909804096918732812) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885804043) (lf 3326269) (lf 97859890708516) (lf 2885804043)) (node (lf 10994736881380318601250) (lf 927820693310603280) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1071978770998018190) (lf 8043645207327418089526) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 909359) (lf 882798991828877354) (lf 909359) (lf 909359))) (node (node (lf 10403094675) (lf 3342709) (lf 882798990016774186) (lf 10403094675)) (node (lf 16443187349) (lf 954868679756480536) (lf 16443187349) (lf 16443187349)) (node (lf 117112149942421) (lf 7822347334334842257472) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130803) (lf 1062957271447494724) (lf 16712130803) (lf 16712130803))) (node (node (lf 51131384569869) (lf 878307492130979886) (lf 108863999754296) (lf 51131384569869)) (node (lf 9224227823600260169882) (lf 9150449837458353291292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890977949) (lf 8265105228598277226574) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067180253) (lf 81372987424776) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630814725) (lf 3490073) (lf 134149814779916) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 6715317483540607893520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033081294923) (lf 8265096200508301541416) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911047) (lf 882786897200971796) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797112474236461066) (lf 3211591) (lf 1044936275599491108) (lf 9887797112474236461066)) (node (lf 15839084684) (lf 8265069165716397735952) (lf 15839084684) (lf 15839084684)) (node (lf 6510190609) (lf 9298113876334496874550) (lf 6510190609) (lf 6510190609)) (node (lf 1990771) (lf 1826864) (lf 1990771) (lf 1990771))) (node (node (lf 10537312403) (lf 3359103) (lf 1062950674377408560) (lf 10537312403)) (node (lf 135802102669491) (lf 123151745384472) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 116553870311496) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515448) (lf 13557555274) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 990879889489084564) (lf 1008908582051905594) (lf 1062957271447273532) (lf 990879889489084564)) (node (lf 1564855) (lf 1134992876326453276) (lf 1564855) (lf 1564855)) (node (lf 778331) (lf 9298276023513268551766) (lf 778331) (lf 778331)) (node (lf 974959) (lf 93467615510536) (lf 974959) (lf 974959)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 7453367392674450538516) (lf 11208302727)) (node (lf 31338833174565) (lf 9297915697060171284496) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173196812426) (lf 864786791067549742) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1117020816129425576) (lf 105015306240036) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9731956871) (lf 3424599) (lf 1044946171204288548) (lf 9731956871)) (node (lf 1071961176664260774) (lf 1116978477548142616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020455122562727954) (lf 1116994970222919738) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306159701) (lf 1044940128856637490) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282159239) (lf 927831143100301328) (lf 1098986069003108400) (lf 12282159239)) (node (lf 66524279136281) (lf 1135043453861691416) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733373595) (lf 981902372551442504) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410180968632) (lf 1062964973599031378) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1319055) (lf 116559171977288) (lf 8117513256112264724548) (lf 1319055)) (node (lf 581699) (lf 6715398561528040243240) (lf 581699) (lf 581699)) (node (lf 876645) (lf 860280996443275272) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 891787497708158984) (lf 1958111) (lf 1958111)))) (node (node (node (lf 79791760533807327459983364) (lf 3227955) (lf 127553281785876) (lf 79791760533807327459983364)) (node (lf 57728186064937) (lf 8043600150440423374864) (lf 57728186064937) (lf 57728186064937)) (node (lf 6241755149) (lf 1116988373153185838) (lf 6241755149) (lf 6241755149)) (node (lf 16040943787) (lf 127556167467044) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724190736521) (lf 3195235) (lf 1098969576328527910) (lf 79724190736521)) (node (lf 11289668611578869858322) (lf 1008901980485435416) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51132995625029) (lf 9298276008120105762874) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980582645) (lf 1564732) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537361547) (lf 107212853280796) (lf 1098999263142838320) (lf 10537361547)) (node (lf 1116998273120780456) (lf 9150368772665060474908) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725718605901) (lf 981901273039798348) (lf 68725718605901) (lf 68725718605901)) (node (lf 9298289549712696230074) (lf 1044956066809110620) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6509830173) (lf 136347495530563) (lf 120959835799626) (lf 6509830173)) (node (lf 125357547602052) (lf 9297978760649094119464) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925315) (lf 990866691188293640) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 115457848393736) (lf 17249050817) (lf 17249050817)))))))
set_option maxRecDepth 524288 in
private def p37978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46a482886c109be136c0038157023201fc23d902b008e06e406980ef217a09ec040407f8ade34fc2d185a10b362e8c6a48d4503fe1fac2e7928911ea03d440c807f107a05ba950d1830be217b422f529d8a22142c2829051235646a409192a0a52f182c2f885ed07ee142c28292b108bd460e03c8fd9256646c4305801f015640ac016929d23320f7421d92a5252e0fdc8c192a123554a9603c8fd9015640ac016860b1172205442f90bd04f6267a94ec0791fb202ac815802d012e182c31490bd235e09ec4cf885b101e20a4016848101f202f28c1c48508d64ad203cd29d235e01e4314919923064a948d180ab254f11ec81552a5a53a46bc03c862908c64662950c5f10bde13f428292a680f34a748d7860b256646c48c18629233201e494b88b9102a217c85e821b259a4af294bc3dd07e213f494b4909921224bc47e5183a56646c496185f30be24a848cc804500524a9436086c3235204b48c152a5a17a4a9482892a12332011431491af256646c430585f125a64aaa952d0bd256646c496185f30be24a848cc8045005204848c186c30c1618a48d792b904564a94969c4fd07f908ae10d822aa5734ae485e529f84364a7a950d2d3256646c42f885ed2542215c40588d125aa0104021902b20a211bc2428511234646ac943845ea5ab4a8442f8815117242f401f83dd25864acc8d8860b0be617c401492d120a2144421b83f6a5a3043c42f88151172215c40588d107ba4acc8d8860b0242048c8c191a90d86141426e83f70a6e4b42950d2a121794b4e85e803f07ba086c95991b10c164b4c021905125aa4a4a969d0bd007e086c96192b32362182c2f985f100524b4c96ac8b9102a217c95e52d387ba4a4c1fc90510a0a048c8d452d18be217ac21692cf884e467a419c8b7102220cc09d52cd8c5242f401f9198a5874b0c85e803f25974664962c629253a46ba961d2c3258a42f2964c3f50d1e22d4963c92112154b1602f9103043a182c131822ea58742f40278061233e215c405886300be440c10e863104c608fc9619125058a44e2961c061233e18c442b880b009e217c40a88b9117a0f7c305929d235e18a415a9199205610b420c83f5091611bc93391a2a5830a4404952bf8f121baa95dc19102994ace31391af256642f43159199254300fc30592ba90d34a8443452bda57208ba95dc99f257309d489c52b788da121c95ad1a3015640aa959c85f102a22e485e862b233200fc1ee860b256611e41fa52b38c56466431192aca56346ac2ab91a8a55700ec10d928d254b463c42e87891022246c37548c18e5e058c1a640799182468c95288b9102a217c45a880f105202ac81592b10c16025c03c80bc91834ac430588c11172205442f92aaa56300fc85e52ad886e46b2460c3dd0c1617ac04b8023002e4ab48d886270c4646bc8d690bd0cd610b48cf842509161134460880b10ae194c4cf52ad87ba182c1fc84fd0a0a46a495692af8856467a956c0230bde007c27c854f07ba182c2f58097002e1094245844b1182202c42b92aba17a4aa610d8230a54b0f7430585ef0046007c055902b00720fe427e92a5233e10b48d686232362142c28291ab254f46a42ab84f8a54b13f42f785eb0046007c00b842508aa13e421b91a9235a141431191b0a5472304950c92f116108b67ec80f7227101e6055902b007202cc892821f00f208b485e407981de005c007825b00f2023c7ec529f806e08c294ec6b522714a6e00b800f01194a6601c821f0c3e08b294bc3dd2526414400f800f07e20fd42858039235640ac94ac1b902994a4e30d803d0a220fe2948c6030bde100a947c509022604ea946c61d04614a2e39781630a914a260ff81d90b9e21344a088f0a50f153c2ab91a907c61b0408984dea50b04ec941c85d25032434419527f918224bc413527d8e8e1d343f1527b80920ffa93cc1550e2a49de0b992758e8649ce41f88f9125549c60ef81dd05c61f641a7526f876e054c38b833b0e8649b64438941124502563b88568812702540068092a4d717142ed526787d2499a934c66b08e21a3a933c68501661172932c77b0731498e30486ad0d961f8a08ec11f023a07d2930c6ab09390b861e082e0a44b172c35584a08f6306b40d980c903ea047491247af8f5e1f1c3d852258446034c01481ad0366489292fc5cb0939497649788c0a4b7202c45e452987ca14a292cc92f10d1230e45f88c291ab204446a52578c621062482c80d1209495631292529103204444048bf901a22fa432c93110c9494e1f283fe8a5318ac294840285bb0f0416e48c7902a231a435c865126221aa928c7ef0e7d21fe497886290db21fc490886ca49f05740b08028a49b057c0ad8028a497171c07180df005213a42b485670d0211721ebc3bb07ad49263b881830ad1491e0358256a48b22444a08932879b0ecc1e65243810e022401452418f9e1f2c15382e0a47f466427f91a8a47b05fc0c1845ea4771f3c3e69239835e06d40fa5237844600742fc8258a46b077c0f381c0933f086c116495392a62554177899ea4670bb417a8a62a46348c435c86b3229948c68a786bb23ad48be914922b245b35142648a9ca457130c2568d76957f12dc25d84a3157d48a625c84bd094e353a4a9c2ed05ea254a913c063244b019c0fa522385da0bd453852218092100a90fc20b0795) (ReplayFast.packedGroup 6 0xf4e1dd83d287a30eec1e8456d8b8e15b22b4c5c70ad1159e2e385668ad7171c2b5523d87d248f22eac5c50ba9174e2e285d28bb317142ec442987ce10a298fc3eb263d181e3039328a6df083c96e528b8b924a2a460c3bf1181495602492548a53012c294536d8216018c12a536b82de4da647a883d925220f29b3c2dd01d20384045484f909e0762433c92910cd22264948888a6cb018c0fa5363854a0e5a9b0c18103754d7e374935d87ee22e448e535b82222ff29acc20f07ad4d5e41a891c8c8b191431e8756a6ab18a4201442980d6191c2145353844e1dcc3b68316a6a303a4072802887ef0f741fb534f8bf2007412a534d8b7a1fe42e745d78b4e175a9a5d04d2296066481453478ff2162409a92e525564d1283bd0770a1214148315077a0ee14448ee5239a68e48e4575835717e948e61b09238a6931dc42d287aaa68f2c6c64c835b181913de1f584f6a68b07f41d0934382ee06928efc50923bd4d0606e81f4a67f1884331484b915e212a996c20b26594cf60bd876b099e154a99dc773073110060228400a673479483f850d24251cee2de87f10b9e1cec99bc8f5124f24a449352e58b7a07fc2c485ce95cb4b9499b8ae906b22b9299bc36506be2fca972c36706ba0d8c580520f8c7a197a8f6d08723da141c9074bfd87ba00f409c92e507ed13de36c84f6961b2ff4586533582fe03240dd5333a2be413c283917289ef04b427b5331a6622f642c28bbca66316242c98d94a65f2c941d08b16a65b16f43fc85cf1dd20f32995c3e90d0a1822994c5f9003a095a1cdc3bd073521c6336809b0bd20a8448188a110e12ff6994836106ae2ff2994cc1706b6328a586cb0d15ea0d545925327824613e2992d31d26414c8e0c4839ca643017c12b531f8b8e1724279531d8c8a19043f1531b854a0e62181c22106054c662838feea62f0bbc633531587d6048c27b53138ee60e6a988cd1b177a0e8467543d58ffe0f52987c3eb09ed48e658183551635208e47788228fb71f743ed9238a61b0d3c0af8090a617088c31e8252a613035c169439d877a0e72983c3bd0ee60e72982c18103814c0e10680cf02110b8e1e082e2a6030eec10783d0a5ff184432b52fd843e026c14e52fb85be4be635486a50c110fce1ee83f2a5ef087c04d82a2a5eb4bd48f2843523b14bd621d842f23f14bce21d861107ed4bc63e887c70eb94bbe3f48792a5db087c05182a2a5d7185c1fc4869890e185c33683dd043e026c01c82a310d20fe245cc8ef11714ba6089803b0a124a349418138906b23bc41a52e786ce1ba2972c8bb106f228441b52478c8e491a971c6210c7a4a9224ec5c501c6127240dc3bb100a206a970c69f07720bbc06b82d0a5bf038408452dd8ffe0f5a96dc7ed07954b6610983d68f63033c06487b100c600a296bc3dd08f2185c1fa52d5a4b2215a969d2a50ff61f8a968c2152539176e40285daa59f1d2c3a987e2a59b028c150487d854e0aa422f410d925e21f2083c10d03be041a965c2e905e229922edc5c5042e176a962c0e3020947ce962861d0c3247ca962d0d70c2a4362961c6090dde1a5295ec12d09f50ce61db833880ff01fc45949098766242295cc03307e94ade19e9246a56b02ac22d52b38b92493c014817d03e94ac64518873928221ca955c8f3108b24dc42252a58ede1db430452a184264a76070810a84ab088c12a529781561172923c223248d0f661dd83d8a513188c3a8865ea50f05e42aa52618b9603b493051838156117a774c8ab11ef23e447b490b8426042a484c20b079d22f6023811d0051218e2e383bd0efa1f8a1ffc04b07fd207e37e87aa9037085c1ec481581c2071610981028387070c0ed81c4902317a4484868e901f1444088813a845f184c117480d815e17ec2fc85f505660614014480b84c21d6e4cf82318102046642c807f9262207a03cc60b00f246b431290bd2332086c01f8231231e217c40a88b910ba204448d885b101e242c03c91ad0c4a46641ee90bd007e188c8d88621235e182c3c4807f07f21a3c94e866b234501fe03c91ad0c4646c431291990c4246bc30585f10bda11b495b8483234646ac94e845f257e155c36091a880f3182c03c8fd9023242f410d827b00fe440c96291991032202c431822f08762164406881f0eb501fe962807e8ebf06442db407f80f23f6485e827b04360464305822f00f23f648cc843b2566046403f91a307c246c4305885f102a22e41fa83f708de11ac27e85110ebe40ac8d5905100d6011c0dc92d102991d7e03c8fd9217a09ec08c860b1032202c3af48198436215c117475f80f23f648cf8055233210ec08c807f23460f8445e848d24ad1d6e10e863304de014c11f808105de44e20abc75f0f921d6a08cc031217901fe03f83dd259501fe03f92ca81eb4b1c42d407fa30617c42f6845f00fe46ac95991b1253a460c03c8fd908760fb42f885ed0bd6117423b8d3f0a5614d4266856309c604c46a080f5009e015496740f580f24acc8d891831fb210ec94b88b1101622f424588b3101a207c2f885eb24ae467c07a842702aa01ac041826f220503d603c8fd90be217ac7758eef1dda467c29c84270926236c034806b103607d4881883903ee09bc0b7808280ff4acc8d8929d230601e47ec843b252e22cc406881f1162202c4688ee91dda4a842a78557250e)) (q (ReplayFast.packedGroup 6 0x4fbaa10c7d3277d0c4e1898028a83f490c0be811d03754e363fe938c82ff05f40bf9242a83b0a94983541b85364fa60bb93e8a83305f40bf8028a7d30e949f4541782a605caa0ac21325b9504e9b48174a8231f243e887aca05340a4811846b2049503e39387e2a81b1ddc1cd86d38da61f8aa05c6a105a1502632b9407920a21629f8c7cb05c5231e0c093f090a711344638852a80b5014242847322a550168ac846f22d1500e34182b2a8031dec1ce53ff89c615a43e88548a7fb1dc42ce87aca7f7202442b92a8a7f30a949df81e7260d4fde0bb83a1034d4fd61d387ed07994fce15287c70f960e740f393bea7e30a949f7d3bf27db1f4c1ce53eb82ee4fa63b4838ea7cf18ac20153e58fda4f8e1e693e18f2a4f7e48d88a4a72b03540e79394a7bb01241fe53db80de08cc14953d990c222ea9ebc76b087e15529eac089019a041a9e9c3cb27a34dfc0b953cfa49a0d3a9e6c77d0ad94f2e09a816ea79303340638028a78f15b42b584e30b714f1638e81590a794f0e02380d2a78303849dfc2a505c124ee34687e90b2e05e43b3843f0f2a24ec2aa53bd8f2a4eee425893ca77305ec3b5838ea76f05ec2aa53b585660aea9d9c29b05754ec60709302a75f017c12a53ad8c7a09529d5c62907f54ea631d8498a74f084493553a5830615aa9d1c647084d4e860f38104a73f05e42c1939d8ece155249dc8a112754e6e94f80f50d1d4e6609a81a4a72f1f642a5484182da21044755395871e0a6c170539383fa4e463fb83cca71f0384170538d8b564df29c5c7f907994aae95581a6a7131dc42b54917915a245a9c3c80911614e1610a85d8a707211441d5381842a49aa9bfc83f11554df610885d8a6f7133c2a953798d560b82999d07726654dde31283faa6c7235445b535f8ece154a99ec91b11e54c9645c8852a637083c1ec530d80b601740fa530983b2240a97dc61b26bd4bce852861b21694bae3f592e98b1e4dca971c0e505b94b6e44d88faa59b1e4c30a87948f63011c3d852cb8c362062925c0dd249521c610f8870a587189c96152c987ba4b2295cc3bf26194a361e092faa50f088c992480b8062202a2e7c7f10b9d49c630e92bea4df0d7c9375257877a4d8a2ebc5c50bad487e2df933c961b00cc979494987724c224a3c3c1263525165728b0c92870bcc965494184464b8a49bc3b325b524d610d92e892630f74975492f87ba4ae2494c673259921f61f4887c924316fc943491583c249c247cc3df24ad23be01d928c91d31874954422f843608ba407c03d101d207e3fd881e85ff088417f4229843608a21e7c3b3079d0b461dc82d0853f087c14f42a3843e0a8a150c21f054111461f08450882b0f7c20a433b876e0cea120c21d048108fe10e823e85a70ee4169444d87c2113219bc3b7066d0cd61db833487170ed41c542d587720b52167c3b9059d0a7610f829c860b0884182430184420c02457c3b3243d0f2e1d983ca87930ecc1e443f587ba0fd21f8c3dd07e10fe61ee83f889bb0f8c26e441787be105a20cc3df0831106e1ef841a89b70f8c26d44e187c613822aac5bf0aa921464578850915b22bc456489b915e226a446c8af11192106457884083b323e40ec484991f22122450c8f911d120fe47c883e80172284005489f9142227a430c8a110c120be450882e904b2284412488591422212409c8ef102520b6477882c922724544894875922a21d246fc92911bd246e49b893491cb24dc47248d9926e2362449c937112523fe4a088fe902f250440b48e39282238a46dc94111b522464a08890910f2504443490d921a246a476c90d11d92276486889c911f243444748cf9242233a43cc92110f120a64908828919b24c44664877926221da47ec92f11f92026497880891a324bc46847c592921f1249fc9430f89240e4a387c4920325143e248ff927e1f122f4c8ff0bd123f647e85e890ab240c2f44853920217a20ecc85303b1214642a81d8909b21440ec4817909a0762005c8170015204e409800a901320240055375809614942014389876a0e221c6c3b507190e3e1da838e8aa716fc2a9453b8b8214ea29cc5c10a7114f62e0853ca45712e4915444b87c2112a227c3e1089d11261f0844889bf0f8c26f53738b7a173a9aac3e526a94d36105934ca6770ef499d440187ca100204ac5c701290f561dd83d4a643088c990522187ca4882995c22526554c4e1de9312a64f0fac99352b78c8e4ada9b8c7f912114bb633992eca56b0fa495a52bd8db24af28c1c3e923054a4e1ee9292a53f186494f529787d24a5a948c04925210ffe1f283fea4f70f9493d5265877a4992924c5a524910b7e1e082de85cb0f0417244a18b961282994c3e9244115962e3856487fb0f941fe440387ca100a1fdc3e507f511861f4846088b70fa422d445987d2116224dc5cb093512662e58498893f172c24f434b877e0d2a1a7c3bf069d0d461df835089e70fac279439f877a0e7a1ccc3bd07310e5e1de839684af088c12b42538446094a12cc22304b113ee1f584fa89eb0fac27a425184460942213c3e7084d15362e4854c8a9717242a545498b9215221a4c3bf06910d361df834ca48303949204317844e0c5a159c225056510961f3842488430f9c210442387ce108a22ec3e908b9117e1f4845e89f30fac27c45458b9215122a3c5c90a8d) (q (ReplayFast.packedGroup 6 0x4d5c37448299052216a941c03b02724a0c4cf54f1885a18c497f54ef8c76109aa76c7cf0fba1d62a75d2a90dd253a6486885ca9cf011492954e58d861ba2a71c6cd264d53863e787dd0ea9537e1df83c129bb017c12854db876a1da447f54d9910e228aa6bc8ad0f8953569ec899e8daf089411182de8da71b5c36954d18ed21e52a63c02926a25152a62c03b045152ee05c81fb034d4cf6315927aa4230b8417182a9048e18228c0c7cb24d5422693581df24bd3f0e33d86949b5707942b64cfb8106046608c899e97b306343be8568970f1fac99e4b6390021d625aec0dd01be00a258ac80126f92b9e0bb876907192b86109889586fa3f0a303c21301c2181ca6282e090fb163c0d3481582aa1c5429d4607842642fc40a941501c20a6c64b94c704662b8430380cf284a176c1eb83d10fca0dac43e8dc70d1a365243ec87d0d1a2eec6748cb5167e0e949f594c11112225243ecb5d15ce312a303cae1042642fc0708815298e325c11280b7282a0eec06782b5284a176c1eb83d10fca1f1c3e6836b0c0e491c5b18b1500be4c84a68949d279222f431e887d1b56049c328921123ae460484492050aa206745ea4b15a82a205405b8c9715c2033ca1285db04260f5c3f283d116c60384a63836b056a42fc11994b9162a2e1c1d28b5d15ce371a58acb1519f52e1e5c38add29762f62a5cd0cb1fce09cc8a74b6398962d8c579521d8b2e3eaa663c893127d2d8e5b78c0903f23eac2cb8c2e95cf19446634ae1842642fc0708815298e0b6464b80b7282a2d8ca5c81ff15c22bdc3f5858f243a3eac9df8ae6a99f218442a521d8d1a2bb2570d21d297207fc0c88213217e2d8c40a829b016e5054a128ae1299e12f45a154d385f21b7419354cf8d1a199c588521da97207fc0c8821301c22054a638c9728fa0dac9238607217e2d8c2e680b7282a0eec3fa83d70f8e1f34a128ae1299e19448c0863d26424a828c0c2b5243a16d48c094d1844a038402f949d2792499c09381870ad9533e5af8fab162d52e610990bf16c6205406784bd15b146068c0900d04e643baa3ec21307a151e613b90b0a77b187c1fb50bf86f23f0e40183d896c72d8ca5c8815053602dc06794251f8612f45de4fc3a8f208147e1868d19d6199e0bb83a50ccd3f0e3f582051f5612f46754fab874a4ef2333c66727d52d8e1098b6307a12fc65f88fab217e09cc89e4fab850209ec8504bf19f863f6c13a8faa96c7533ca5c82050426038440a94c70466325c14d80b706a60dac5f88b6304260384a6382d9277d2fc610281532982222c41f817300de4a825b1c7eb29a22fc45fb8b630b160e94a3e54d1a9a212f464983a51705534632894d1097a2e0aa68c7eb0b1e4dcc47a88f111e6249c448891b0e864fac3dc8c930d1a1e5296dd2db26e5533e0678814a99b223447d54b9842652e4a65c36b07a15326926802906120d32a63c2e3298b1f2c1eb54c3861a0e6aa5ccc9701c2084c1eb87cb05c6491ca4e9415097a12c46bd4c978426325a45ec0a9044a22f2663d26f198d4aae9559372902b084c40a8c9786ee0f4258accdd162a52e464b54c186be52fe0a98717067536ae67d8dc717b20e946d554bd82ee0e943b49496a977194493754b98c9e49baa5bc3b50ed21a7447f54b584f245daa59c1630a9952ae1028172a4071c5439f4815902a4b6407087cb05c6084ca55941505520f441b593210bd604ae34a82c0824f04ac09381f4a07b480c81e846f23cd2f5e2c5858d0ae62f5a570cae10b16163c56c4ae19686163457054b1829206eaa57c58b0b1a16145e754ad82a6055465853398ca24ce26d5cdab1b8e37045ec893b1b2952ae17082dd0f961aa41ec837706d64c82a54c211294f16a42ea54a5877a06040fa54a38b3e1762a50c1810739527e03b9416a93b1aac076849ea937224c4525499a9223652958d2b105a14e2e105938aa92f22441c753b78ed64edaa4ac4a5097e12dc54f5493a92248a46ca5491897a130c6a3548f8b560844982548d840e4b843fb887311460f3a333d45b034d199633285eb0ccd50760c0941ca9170a941ce54898d564de407682e310fa091412384270941521e074824d05c552162718548909b05dc1da81fb290a068407880f7109a20f40b55485908e210c41e881701e605aaa35c6ab28d5520e40285d8a9031d9c3ca547fa8b60692a3ec68d277951eea3c8bd90b2e3652a3cc58f0b162ef2a3bc043011951d60ad8348a8e7058c2a5533da6e64cf43c95471a6a20b8aa37c7d10ad151b61f583e90acd4e5634b9394a8d703b41715469830206faa33c1590e3a4c22a32c18703e9518e3e387cb0ad651860f3925ea8bf0dc41ec87c90f965142a2ed3bb034d516e4248898a77b05dc3b493bd034d516641e884ca8af4eec3c95455854e0b82a29c1e70ad5513e12182df05ba1f64a27545184860b8ca27c1ed069d5136271928aa6f303b49bc544b817a512641788baa88f01249aa54458ef60ab41ce540d877a5032a21c043261a00a2a20d1d320b214448dc543fa67a4dcaa1ec1e7021550ee41e88a7079d50e60fc813502ea4e0c0d1541383fe04d4a0992e4a86f21140d354358306167c0e05433842a1ff4935431385560c4aa18c135034550be1e6942d834e50ae42488aaa8534f641fb542783be49aaa12d3f3054a0f5ca11c1db03be) (ReplayFast.packedGroup 6 0x3e1e7c383bf0782017c12c85f725960c8c78195191f1a3d9a965c3bd077e480e09083169f1b13fc0f787dd0a964c547a94f879c123c0c6fe846b053223e27c0c055010212d420c4f5f82aa480c7add27302dd3d2e17a82ef18c13cc63c586ea9e3b19e494b4f038c4e0efc1e0831f0f4e1c3c2fb8ef584a6096402f82989dc3189c76fc7a70e1d382e38586949c0314449ad468b807e1a2c4cf4cfb80aa020a2f4c03b02d209dc67d4415856a54bc70d846f1e450f7e36681230a424c3a17ec28729bd0bee17d84151e310bee17d83df2a3a3db417e8e83007e17a470294df050e096c77a899f0e721a2e42c890529e117a601f842d0c621b0c11083dd00aa09eca988e0124b623f41fb83f50832142c282848b08823e047af8f4b0aae544a17ecf6d1cee1b0c1de83bf07820bf412d827b04a2094ca6f85e9002e17d433682b31bbd0f7e17d83df1cfe3e1c76f803f29f2121c7ad825b0d8214144cf885d121a49c478143df87ba54641ef8e691da23cd410d803f29f2121c792825b0d8214144cf885710be217445c890d161a24c4375953d0d1623f21efc42d1dc253e4243825b07be3a0c7af803f0a0a1a26a14899e87bf121c12d94f9085a18c41ee83bd077e0f0417e8e730d8214141ef82590bea17dc18b801f02420acc71a8e59007a087c336932507ed0f7e21683dd077a0efc1e0804f002e006402f83171bb617f458682b31162396410f83de890f0ef41df83c104a2094c00c951e85fb00fc10d842d0c620f744cf92cb10be216445c890507ee0fd4a7886df0d1223f217dd519077a0efc1e082fb1e6254cc77082fd0032017c18b85f70d9e094c7908f391c123a247c6825b006654e217ecee105fa105678e86b51d610bf61de83bf078209642fb83170242094412d94f92a32121c17e8e691e4a105472044879d063d7c72a8415807e08bc283942885fb0ef41df83c104b217dc18b801f0c5e17d4128825b05fa0f7410d803f045e215c42f953524b622e4a9d83f707ea382c344845d090e23f424584d108293b8677086b51d5554e6a9a899eaa670ef41df83c12a663c8476786cf062e007c00c82590bea0acc15c5533aa3210b47348f352a76382ca9782b89e633c647988e7f1f163b7c01f94f9063a3d6c72885072552217c45c842b07ed0bee17d8f6c9c2702a41594dd5813602f217dc2fb2a663c447b9953b1c1654bc6ea866d0d6a3a626ead53b1c1617a435f86c7007e54641df83c1090e096c128825329be23e400b85f51bda37cc92d845f085a22c42ab83f5090637f2243c03f2a320efc1e08e131bda37cc216899f10be22e41fa83f70906121c27e8dfd2a723752709c03f2a320efc1e0805f04b217d44cf885f11721ad475a8eb9085a0fd424184871d825404709553f885a3ca22f4d53b007e0f74a9e82210bd2215445f886111f2096c11748f9aa320efc1e0825104a6537c02780170bea37b46f7845d085a122c47c553daa320efc1e0862f0c62096402f8decaa7711b401f95192552217c45c83f5085a54f2a99ce8305fb1ad472d42fb844254641de83bf078254cc12d827b04a2094c7338e691d123a0c02780170bea17dc31783dd006610ec1598e590cda0bec736845d091623e492d88bf116217a449786c72a7639ca17dc66d07ba08841de83bf08da028c1fa88b111fa202417e82fb192554cea99951caa7b1ad475a5533aa6639daa9dc3bf0782120c2438e7d1c1a1464a9cc557015613e422f80192a6f17d412c5535806610d442f88b925ad54ce7888e01086a54cc4974e0180623802a99c4791ee554c60188857045d54be1de83c11d6f1a1405982b29c171ad475b4e019c1622ea1efc63107be54c2409ce952a32204c30586250c5618a41e083bf0bd6094c12d825900be0ef42f68017056617bc00c83171c02013c7b68f29077a0f041598ea51cee10d40188f79043e18c41ef952f045e215ca98d25b11fa23e4339866d091611747a5552f8d863b5a700ce091c0a37b47008ddb1bbe378c33683df0c62086c36188fd2a57215c11549078cae241c430951a9027204ca95552d8ce61132a95d4e71bed204e4098e94aa530bd41778c5eaa4f2d04a91d523196d382e430822e902701bca8c83bd077e0f041ff927b24a6003400780110056094412c825b0bea17dc31e82b3062e382c7b68f291cee39247528ed707be015410d8613013604444095525951e0bb4534552386ae0d7c68d552184f608baa8fc5f7062d50263099409045d5476a8c8f28aa3700c41174e2b944e0d645154e0b877a0f041598e2b1c3637547068e0b086a015422e822f0916387642b925b11f1204e409899e9c1738ac7058e1b1c2a38746ea8e0d1c220f7c110811100aa028c11788139026217aa4ad495157e353c2548aa4aa330efc1e095178c8e01ac12c55159dd63de439c8f6caa270efc1e0845908b617d400b8258aa2319e48c140f58c324aa407a9268aa1f18941ff550d811a542e00b80d2aa1350ac0d255078f0216e2a82c62526e9540ea1492a8aa03155c8c154ff80c2109aa7dc62b29f5222e445883f02dd53f61df83c1077631341af8af8a9f7148c91054f9877a0efca7bc12d0db20c5aa7ac6790d2953ce3129220a6af02dc9d949198002000c151886d06090d76361811106ba0c0c441810d106a2464973d2e702710d761ad835d0272)))) (q (q (ReplayFast.packedGroup 6 0x4c2c14582fb00fe020c7888137007e00cc6ed4137877e0f0431e8259002e0034985828b2a320eec09b8e691cb6376c744842f0c4639941e28415075e03bc06981b9090e34021d7c3bf07824c2c145863d04b20034732831d1cbe376ca8c8e69085e005c027825b077a0eec0408821104a227445d83af113e332c49783830c2e396415a8e82913f0efc1e086230c7a096400c800d019e121c293814c890f0efc1e0923704461f5c0f48e7d090611ac7418e6d2a2219e42b486cd0c110ebe1dd80d3151e06440dc8149075e39f42c88a90882b396c1e28ddb03e207841dd81031b9a2a3209bcebb0c3e0efc1e0930b04b6267c42e889d10be22e44118137077e0f04985828b1bed04de1df83c10c7a096400c804f001a4c2c12d82892a32105479c842f01020fdc07b84fd1c6605340dc8f85064613fc09b4415aa32121c1df831d078218f412c8019009e0034985825b01020fdc49780f709fa05340c8889f082a385476581b9075e164476e489f878a3bfa20ac3bf078218f412c800d003213f40a684151dfd1a2e64c835f1a1910560c883a9075e0e0c2c884151d4e06e47084415877e0f0431e8259002e0ef4159867b058206e47b342fd8bfa0aca041c07f05f6020c788413d822604da041c3bf07824c2c14582890c7a096400c8017009e003412d95191cee392401f861f133e217c41a8823082a0bf409c813d0222044c0c881370106378a20ac507026e0c8217ec1691bed04de1de83bf29f20c5c3678f648107105403e80ef01a501fe17d83bf078218f412c8017009e0034985825b0516546417e81370c36020c7348ddb1c6a10bc01981690a2233ec03f83f68107020c6fb81691c91020e30d803f133e217c4118835010603bc03e8dd70a2204e408881131bc653e46f940838c3600fc4cf885f104620d46fb8083082a10bc0698e410322144409e41379cce37a47588e3d0c3a00c40b4899f10be20d4411807d01de03dc70c80d3032224d409b8f0d022253e476742fd85f63c4436e83bf078218f412c8017009e0034985825b05120a2ca8c82fd0d16142c28293251eb11a2e30d890700661a2c1fb88f9117603bc430889f161a267c6e6ce5b01ee3832586c0d30322267c7328e5b1cfa0f143c583ae8d1700cc30d86dd0fae1f3c2178e691e5e267c42f88b907f211ac2418f230d163cd2483c61b0dba1f5c3e78ddb1bfa00fc4cf885f11720fe423584831bde3814345c6790c421eac34a42fd8c360efc1e0863d04b2006400b804f001a4c2c12d82890516546417e868b0372034c0778df7090e23e601988f88d17186c3458e691cb6376c7068033085e03dc47cc3f700fe0202345c61b007e267c42f88b907ee37dc243c42f1e510bf630d86dd0a0a0bf4243803f133e217c411868b264a37ca39bc2c1056e19ec159468b864653e47108eb91e4a03dc2178080882b10540414487a64a39ca20ac07d085e3ad407b8e1a85fb13f494a42fb877e0f0498582891dd50456409811505f6184c3088e6685f73c6430f8e7e822b3db474a88131cee0beca8c87cf077e1f741e081150e660bf43ab86270dfe121c20a8f051e061a5421a85f51bd2017c12c4415890e54641df83c10d161cdc03784150c5e0a641294737aa320efc1e08ded00be096439ac5f50d29121e12d827904f6537c6f242fd9d2a204c24387332a320efc1e082fd06f6094c3178735082a09ec6fb4415807e105239ac3c11d2a0efc1bd82530bd60bf440995191e0a3c846f486ff04f610d478144878e6654643e783bf0fba0f0436e875705fa0dec129862f090e3c146f4827b086a241a243d519007e121c20ac99f0d1621646f6890508764bfa08ace95102639dc10d82fb1c123b7c1ee803f090e267c42b885f10b2496c08688231172241447c843b125e2c3427e85110a1614147c6935b25fe1cd439b86df11fa1a6408a80551f0d04561a98e952a320ec46e684151c823a8418c86711da23bec3e28383111a0c14180811506754d6ea8c83bf078218bc31882591c823cbc006804f00323ad40a6808101ee06e470d4f8d8dba54647c686311e4a4c96a7c83229f1b10ec36e8ddfaa2a4bfa47cc6dd077e0f046fb805f05fa09642fb8f8c890f00fc1ee821b077a0efc1e0825b04f6094412994df090e54f400b85f51bc60acc3618ddf2552215c92d88fd0ce623e27c6c32925960c8a704ce951026382478895192a7d382674a88131cee0bec70484fd1f1a00fca815315917621849544f8d90263a5479086270e163c0c12d827b29be37a2781ce952a32204c7828631077e0f04115885724b61a542fa867904b23c24027848d0831382674a8e771e0638227c0c86104553c0e1df83bb04b609e413d94df06fe3792704ce091dbd3bd6313870f0bfa1a5276fc8131e21382674a88131cee0beca8c803f133e217c42e88b9113a0fdc1fa8e091e7210547508edf1c820c747818ed11df63cbc1c185930b220eb276fc6270a0e14347928f2f0d9a3b7a704ce95102639dc01f82fb133e217c45c83f507ee215c92d83bf078218c47c081310a0e143477a82fd1f0e013c02a82591c1237f42f585f50f4e1a527c3c4a708313bd674a881305f60efc1e08ef50bd617d434a832906421e9ca7c8f589f033a5440982fb1cee18c401f899f10be22e41fa83f71046215c92d8f811c923e1c17e831f1c11) (q (ReplayFast.packedGroup 6 0x13ea96ac6bb1d7d23be10d88ef25aa24a297fc4a718714afe3159220a57b53a44cf52b1837216c240cc21b161a23f400188188d1300fc3444e4189fe11ac72052958c5249ea942c5731b8948de0cf80c09d9f1464767484b90961f12405c053101540a608d83049f1b123473e4f8b821a0c027c3c1910f0216ca7c2c43b125d3d9610587f91eb30f3c774934c9e7351241fa4f35a8b205b2214c5c90b963a5c2148f2c9e5f010c1438f2980be0242792c04b26a93c8e2e285c70afa16246c74f218b8e172c95a4f198b8a171c3d385b49cfb016431a841891d7081444dc7f126e64cdc3a140578d8620dc30d83dd101e044437586e903f205e473e83050606160c2a983a502a6239c475888911362144a60805727d53c361b3927899f7046467d45af8b8a171c2d74f098c524dd2782c46f07f111862e385cb01661a142304f03924e1d0a77dd3df0f213be62e485c71d953bce01f94d507f13bc624283f89dcf05240df4909869a0d3c185824b0c11036e06d940a8d431fe448480db0d424ac21e4c7f707913b969ef8792810b04640424edf887610d478a8f2d0846108476ec00d0bd6494a2d7c7a70b5d3b462e485c71c453b3e366931e9c47048c27a4e179c46385c765c3eb25793ac62e385cb08b319e422c4ea780c2108a750c7eb0f313a7638a81550fe60d941e788a7107a237c49381731d2b14f421a87429d131df40c6839c9d071fb43b393e29cff50148144e7d8d8a1da41824e7384460a42736c06b274539a62de85870dc2173c99b873e9ccf130c2588ba49ccb076c9d04e5f80b208fa72cc63d1c29395631d842490574a04415483191a220c2728c199251d390e3b885649c8315446bf4e3d83324a149544e398cf2117271bc21b11dd38d6342845e9c6702640ec4e21813a11d405e4e1b8fe64c2270cc27b2a35383604e866b1c1920864108199123a20d49474e15867a095a708c7730f51195e31884350cad383623a844c9c13086c46b886111dd38163e887c91bfb1c243d44df38e5e52ca6f1c03700623e4248cc2ab03120e5a440c11b060a378c954429d91021784115885724b2043414e488186022464440885d045121be01d838302220a8c43792591102215c1828def8bc24aa26f6c25d133d2196432885885ff155c993429d86020bfc2f38009054508ee73b80a1053a3c441938eff007e187c954885f106a215c4308ed71c920f7427e8111027606747b3870b021a0f041dd85191ea61b1c182830307060e941d08ea5047631a26f4c3a50dd537966e4873e9bc7043442b4ddf83fa50ba409d31507f10a7e08d829e8cd3187c01f92a8853f1b1c26f429d9dfe0a74712423b80fe08741de83c1047a08ec42a88090cd2025c159429d9cee02847888321064e3b5c01f861f2552216c9638857021a49646f1829d1c6e54bc40989051c86395433485ed0bfa38e4236868f0d6a1e0472887510e1d0a761c18ddf053e0a742f380090609377e6ef807e9bc700fc30f92a910ae043492c807f0222378c1c183050bce0a7c1628eba9bc700fc30f92a910b64b1c752952f1026241433485ed0bfa3dcc6f187810e1e1d4475d86b51ed9378e347846d1e7d377e1628e389baf1fcc39f8dcd879e3726456892c961b0c144428854813f1fcc1e74057843a027c02b800a95f304341814ae5877a0efc1dd89359706326c1d08c928143028473b490790fe08fa050c0a10c3e3c421f1c6dd06510a56020950c845f004400f80d281430a5472480a11e2253e411785071ea508be03f803f04be267c42f88b907f212e41fb413d821e04f2050cf11052a08bc1f18e491dd653e418d803f1ef2373c7a980a1133d21e6310865c904b10e447c43e380fe097471c807f04ba0f8c764831b1d590f8e03f825d007e53e49548eb91b920286360850902260f8c03f821d0762215c42f885d11a220d448684dd09be4a3c09c86e90dd61c540aa87670b0605e40fc87e70e8649e449580531142076440480a10aa9208628486c1257d0a56117807f063a4b2c2fe85ef06320a5470c8ee5008e097c115885710b6496443c89051d3a3be403f882101de3ac416283c505ed208675889051d3a01fc10e87cf058a0ae44948f092a2202ac34a934901a50a5618c807f007e0a5448f8861133e097412f8eac852b389418c92cb0bde17f42fb8121063a53e41138295104220943998905120e3a9477f86bf0dd61ccc023803f0c0617bc2fb807f043a23a43c5885724b23aec162893512523bcc7788ee70cc606e4055924301a524d603f83c5058a53f2483c65d1f1524161de83c11c252096a7c831d10424b2c35f86e91ef120867bc85051ea50a560238319259617bc35f85f702420c74a7c8295104213f441285050a164a547ac4825904213f40238f6509fe4a547c248218f9e1f743748f8b0eb2208214ac73306324b2c2f785f7104201fc11983bf07763bcc14a8ae4904301fc119828f0cc508be03f8263104200fc412831d063208bc42c890500fe18cc32584371bbd230e39c86e8904b3924410803f00fe098c11794f9104a3d4a44fc291011d209642f88b90a0e10dc1fb48218d763ac2409c3bd078219ec70944878bee096220ac82724ba11321d7c8c308990bee17782f515f104de366930e81eb1e3407a4115877a0f0439b4083933e4f641fa407f9d2a0efc1e08813022a) (ReplayFast.packedGroup 6 0x5bca8994c10e861d8c099802f060a014c32780811046220ab0dc1812c330c1c1cd56178446089c1a55577aaee05bab0ac7d30f961ea2289c8150a26236446e561391ca24fab08c5952c1f2b9c1d2817728fd583631b865cac1700c41188e18ac130dc4aa854058d4e5012b03c30f073558163f386e10e7d580e831906d085e3e7ab00c7e10fbe04740a655ff86f61bcc5b155fda1021ad483f55fb8d6a479a46dc5930fde1b8434683a70f324f7c1e5453d91b614f2af9c36d048657caafcc7d30fb2139437c86daab5b193cad655f7a85a0f2aafac047029957ce185834aabe315242a28161084957be1f583e70a8957b60b18351251657ae11383eb0db21822af4c1dd272d517e1b8945f2bcf090c48a55e586ee0f4aaf1c30b069957860208090a6d7081409a936b25c9574e8d682752179554eaa988b091b71c5446d89230e85558e30c899ea50f573c3da5117844a088caa447b58fa61f7c3e595d3250e1d16ab1827504ba445a3a0c7450f6a1d02aefc7150e8554c6a98827d17e156ae2a595ab0a8957762b681e50a994eee9dd81a4abb705549e955d9897a2c9c2558b36abaf1da41c555d58c4e1d52a1fd43f29a1574e7d8827520093eee13a825d1f7557460a983a72ad5573e13990e6a6db4ebc9b64ea18b16081475050958502099c1399094ab9b04d40d4555d86f65572ae5c36d2b8957262d293a4ab8f3d6c39f55c5860e2302ae1c16306a13a86a1f8ea08a77056429d55c182a620f44938173050202faadfc243052156f6030849aab77054c3f794ab0d7620fc49580beab730c1c19355b783b615a2aaac1852aaa0e6aadac20d28b156ce2c783a7115d56c62d687aaab5f0db419455ad86b202faad5c15d09f156a612195a786da0a4229ec1550a79569618393129fe343541398ff0ab470c1c98981e506a156860a99512ab3f15ac2b28187261d14f620387150a7956760a9816eab3704c417c8326ab07193cac1559986ee5542acbc71706be1d0aacad0050d6a401a042c0310109564e1b68258ab2304a40fa52778e2e054c93b558fa3b2397c884558d831a061427c558b89f2152288cc80b223156260188e19086a0154118558782e649cc39f486590ca267aac2c163069d560e3f7926ea01b10e48065581807e267aa95c87f2a55241e4838856aaff0064046557d8e1218b2abdc7d30f961eb2041c03f010555e692c952a9cbf18d472f548183fa46061d389369bfb239445248299052267a0e4c17928ba52020e3d00723ce10bc8fd41ab842a46020d4c1a9038e06aa0bac7d30f9637f20b8c175039205c2abbc1cd0349331e9f48769198d55d62888812aae7109407482dcaae33ed403586ab157d55be5938d0106ca351a774d2df1dd155b60c2924284ff09fc1329094aad71fcc9e94ee99dd20422a9ad53521cd3ed603582549f4b3e941348fb4aac3019cab0549f9f62099c84852758e2e49d4a4f54d98fe6080ca6c4f0387963c0c45355698f961f643ae5567801e005c04855658e2e054c9845563a1ce09a4848486b80be01741a8423f90d608faab0c34104ad557e7d890d1085e436aa6cd4c129b20f2aaaec7cb0fb21c0c32d8756904b03f4412555b805e3eba9e9c20327a5556687386b521d1555e0378172aaab04940fa5553a4b224a29a6c1ed02053ba607186ac915f4d3477488aeaaa3084c1ec40c38f961f643aa40bf8e2e1d0a000c0c3000202faaa7c319037555360308e54aa9706041cd4911924e2442aa4c0e105b9551e16c86acaa8b08340855543841a06eaaa0c061084954fe1068102a9bf04449924e158bde17ac19e8e1500320c5a3d8c2230f61492e0f3924a80fb00c403e48818d8e2202a63c6d7298d484697c9210a593185c96448c38c1e230a91bc09b246d38f601b8e3c9cd31f9c73448218c2a208243ec1ff10f9527e100949ea50f537c94354798c6e51e2409c61f102554f601d899e9e0b00e47824e51806a3942778c0391de1523617a948ca7af05ec9eb45cf8b7a173aa9dc7f124dd538e30f953aa5eb057c97a4f238b263c8a6f1c03f1bc52b9e1d28ae6a9470844a5153f583fa4fd2a1ac2112869175e3fe85d69253087c49448af8ff222ba290c52129c549262e39248aa7700fc1fa553983b6079c08455358862436a7c2c6111f0954ce30f850d102554c65f8827104fe3ed2a8fc09b0cda0a82a8ec55708bd51ce3979472aa3718dc31c87e2aa331894a7355138e2e0ce2a86c2a51d11540e05480a505c153f60c18568a9e308442ea54d58bf217c432e54b380d2108aa41d483087210cc8ec54839fee10ac7f754798cea18843044d77851a024a55fc63f0849131603281f4895f2afc2628ab3095e35da262c4c509562aaaa32c4c3098e12e455952f584920d3a141c27d050651e27f5cfeb01f203f48134feb9f2603ec7e44119a5ea3fac08c84311fe13fae97a81191fd53fe61b7837b04a5046621b842b1ff101f6130811900f9378603f826104ba3782a2cc5cb01c607d2a24c20302dd50be0fe8207040628826ddc5bd0b8236eaa05c58920f950163518608a7ef1f4c92f53eb842e520a9f1c0b10abe117a409c03f10254e8e3fd8754a743171ca32535b8ee60c1c1cd81e506914d560ff81a4a69307f49fb533786b20d5c5ad48fba69a0bc447d88ad26e14c963618302a63f4ad47a153158d9a))) (q (ReplayFast.packedGroup 6 0x130cb3c4b7d856e0c8c057834528b107deb7081f70cea01e434a41f7acfe1f2cacc82d50fde5b84044808700de0d4c1b693c72d0a323c3278c5503ee2df493b8ca096fb0bb45be95d118a5371e11382ab061a490a62acb7f2c56315418c953926a931565bf962b18aa079c06e80e32aaa5b7c5ae8dc726a94f1e26195bb2d314d563e982b707364d026e3c30d2d4e0ada62ad62b0fc21f7c0fa8c550cea0c9c646c6270d29315615b839126812dfe33a87e10fbe040407f86952aaa17cc31393c913ab0474ac8832685ab1f2cacc967f2dc259ec33a808700de1f646468b7f13aa5accb7a82d50d260adc62a9285052259a4b338ca3ad4e008ca028c678dee0c2c1914c558fea1f4c3e5835306da504cb4b870b0f5615bc9b988f5107a52ac0a98c5519450b56b3f80872dc21f2cacc8c8d16fe5bd43fa96b313aa59ec33a806f0fa61a5cb1596af250a0a44b7286a701c608ccb34830b060e5bdc0ed9555280a189c1948131056e0a6c75b849b084e4f1c6e384ab26e623d447888f3107a21cc422817102da4d540e983c505aa319ab7bd341056d5abe1a984c32d5d5bd63fa89d50cea01bc3f087df020203fcaaa93c9023a5644190832706a6189ca0986950e165a5aac8c7e10fbe0494ac853418fc21f7cb5396e9268155b60c4956cade70854b78c0e3021152f6a5e88a2addf1fdc1e556ed897a3402b75c34d050e0d42b74c0af2d4d5b86b7082c0acf312f4ab75285acf21ab432082909b8f4a146e356e7807e00ec83156e58fb20d34b348290adc7089c094924293ab275417689acadc359fc668c0c72aaa03fc0808cd0adbf17ec30086ac99a30ae4668822524855b263f983caaaab0f9cb644cd18fc21f4c3ef82b92aaa5a9a5cecb9d19a20e9469c547ba8f62efcb6ec3a3171951eead983a119d9371ea3d8dc6a50b51ec6cc947b25095b6e091814cadb31f4c3e585a12daf1c2c3d5567f8f964b64b3f56d5a05e471cb68c46f23710cd60a98334ad5f35bc5d795b31a192e2e1d18b8aacff5abcb1686750fb259fcb3d96d10a96107cb4e56d38742596ab68d6af2cf61f2c9c082931cda5adcb67d685097a5a06b408d00ad9b0bb464356cb85da31fa647cd3905da323ab62d6c50ad95b261f495132d8f038c24d4f038fe63c0ab62c56b09d216e2b61c0df00d95b063e9839b2d4d446687491e70c3e4462b5fc0310eb508c6018823104515af60339668a21f0154029910ead5f5abcb5e969d00d60a4ab5ed6af020e031c9ea80ef2c1a182c2f996bf05125af435c9118ad7f0f9c3ec828f2d5a01acb3456bd8f964e04acc96bb898612e4b5ccc7d05da3462b57d6af2d615adeb5b843d08623fdab5bd005086647e2b58c6bb0d724862b57c7cb2b32041c06393d50fb2583492a94d50be6520cb5883532d5a5abab58c1072cf2038cb0685f329aa031ca1e962d2d620a2403696b527914466803911921d15ad63e982b929865a9ab59c20b03fe081456a56b1853201e4b0656afad2a5a641af83571a195ab697a94c8ad57478c801842f23ed589e2e09626ad53473c8dc843b1fc15a9e33f82b2ad4b15dc2c48d56ad371f4c3e5969b057205d43d482252c1a1bdcb4e801d28095a8e311960cad431894b06569f8c7e10829a6c1dd269959de2f59676ad3b0a4c14c836d2cd15a6eb3f867f05715a6664c8c4f85da313ab4bcd2b05da32225bfcb7f173d5a5658d969385da2bea569c1fd04060bb4569569185da2bf257fcb2305da2bfab47cb3106ca35aab46c14d064d5a2e4e289d109462732b16c1dd2c595a2659181f91739598e3679662ad0f089415d567f8d5a59e4b3f5685acde342a5bcc2ed16f15a0e1768c6cad030bb46354c6f85da31bab3fc64105253496b3f8d25094e3462b3fc4b1097a3442b3ec2ed18e559ee310960c96ff0bb45bf56798fc21f4c3ef87cb2a365834b3bc5ed0d5931561768c5496fb0bb45be44ab82f205dc67c44a5895612944ed567593fa282425189eaace7165c2c18d8e89d71f4c3ec86030db613ac01455138bf2544ab34c7e10fa61f7c3e59668ace319f422e48db83fa236a646cd3705da3232b37c2ed18e159b605380a503e959ae0328424acd34c7412c543d83b650f2b33c307262659960f2834cacc757ac2985661803e0532b2fd5eb064d59761af964aacb70d942c688aeac570774b154e9586ca3a52b2cc3652c6558deb1b8838acaf4914a685655899e144ab29c14f06a1594625e8a68ac9f1c540aa8f5b9eb61d0ab26c5831a2d592e3f381f9026a1b84ae356498b4e4faab23c5c329b5552e187954a8ec71d8cadd56458dee1b6ab21c6370cc1590600d8424a50f49b405f47b5a50e0a043da563f820e511c08c563d84460a3ab1dc4ed0db558e61398fb6ac6f05e440b53d38bee17f43564e9582aa1c5410187f3074e24dc9e988a711be249c74a56358b864f5c3b59612aaef07e4abb83caac6704d410183a70b2a24dcabbc8a7115620f44249576ab8f054c38b95c6ac6307742a455b18e1656c2b17c34d0696057c12a562d83da042ab15c1ed021158a60a9936aac4f1c54a6d562583ca0252b11c37b0e0a2d8ab10c37b2c3f1bfc3ac561d842a58040238089020d544e2ff86ac9cd34da49b94883840a39a2411c1352b8d1d8e10285bd0e2e054c1db87ef0b1e4dcc47a88f1107a222449394db11fe) (q (ReplayFast.packedGroup 6 0x51e4b7b4c578f964d64aec4a658bde5c023b1c7cb2bca1d8c88c817f12a652f40bf82fb14ca315c3b153998b2a4e62974c7e725d1315e1b69665040205fc911869705ea1fbc1778c692d2e315cb138f4b0b2a04d4b07562782fe488c3f7820106da599417a82ef18ae1a5cb2b96af2c1f05dc1d2960f034a0be442188c12c4e318ab2bc36d2cca315c0bf8953223204c4b8688992d5e21240bb83a52cad5abe2cb8c5eacaf52ec62f4a6582fe254c3b1911914ca52f63ec836d05820adcb0b96650cea1a4c159800f003e5c14b7f947894cb05fc17d87632cea05fc1b6966514825c0c91187ef2466595ca5e836514ca5c3c44889332dea53443469524acaf5abc52154bd82fe0db4b32923314825c0c91187ef22321f640bb94bd14ca595cb87889910925bd40d2570f82ee1da41da86970fb22b9c9f482f9058e23041a68c63029e170438a9308acaf1f640bf911924460db4b3294bd0fde5c0c520923312a604c409a8a912e1a2244499965705761a1cb7a94d0acaf05fc52092230fde0a6cb2b570d8fb20db4b0b8ae727d20be414d834b064a0aec125870d0df219d430454bda4661da452097030fde24dca5e88a71146229414d883d1122246c15d8ae70d0e0be43c8834d0dba053c192813102dd506e448941aa46748cc5434a419482290c1d28a86ae131a34a685657aa4a1a34a5e8a43150e5bd4b25d65727d152f61768937246652f451e4ad38b4e1eaa3b1c76315a6176cb844ad3a2320adc11282c102fe1d8c2ed92230d760becb8187ef189a054c1af89532aae02fca3c892b124620fc443816f2b4204c417c83271c561be4b258ad29e071c5c1af8f030c964f6e0a9835f27b51d8e3e595e50ec65bdc1a9817f2446553c17d96b3189a1fc435d95568ec7446415b8225058219d40bf825b0f961a5c32586370c42579491189532a9e0becb5987f10c1231341af8153017e24ac491883f110e52ac0b795a101fa04c417c87631c571bdc1934c4d989a38aab85c04101a55936b268d1cadeb2a3c2cb8a4294830e8c1d38a40a2335bd40bf87cb22324d649d3954eae130bd417784c118bd555e0a9926f017e08cc495955705254f6ea6c93db2ad55c1e3e987cb0b4e5b5ab82c36d2b4e092c30496ff86165bfab81c20303f2290a535ca6b152144660bf91192e0529ae1768a6aac970bb4b255703a4ee0a54b4e57018cea1a52667c8ff29b61d9c66756ff86420c8c37c814cadfb0a64148805f2cf159d6b3a8a9aadeb1f2caf296f4adf719d4b7cc6930c115bde14c829100be59a2b7ac4c92de91e3e48d878eadeb05fcaec4c4d85ea3132b5ed59100514d963f087df2d7a4d9412c56e58ada16c2b70c6b91f555abe1768a3cad3304b427c51198f96579488c543fa87e0ae2b4bc2ef16ed59963e987d92bbb0c1cb32839a98d30bbc63455bb8e2e0d647815557907e555a88cd1190c6e192c0bf87d924460bec32e967b02ea5a64a8580772b764bd4b3c807906ca401c17795dcab775a5cadd56998c6e19740bf82fb2446446498b807906ca12e4547569786ca0d7c626567980820232715d67914ed2a0e5418e2b15330d941af8a7695072a6451b8357150531361778c4cac9729dc54d8a912c96290ab28c9a305d62712aecd5d92ca15a560ef849aacff1f843e987df0f961f6415c87a9044a1bdca02867f24c51d8e17d8ad305da290c53b8763153559e61768a60aa27107c0365119aa2644643e593a6ab770bbcadd567585da29caa89c3772cf6544c0bf83530c960db417d82ef02fe56ec91155dd98be1a3463455bb85ea1fbc62e92751899544e0bf82fb051a192cb51817f24460d4c1b6969b15a60bb43f78a4314ee07e40a980bf1256248c41f888702de566cad04ad394ca28f45308a7315a61c5c1d38f02a62f4c5c5465119acf64462631cc632a2629b2aa7d5bb2a9d318e1778c62abb30bb4ae8c4bd151d56ee17a95ba98c70bd4631551385da2a4a98bc2ed14cd488ea899223262d0bee17d8a2b05da2892addc2ef18c920463358810aa9f29bc1768a96aa27488c54c511986ee5a84144828d2d764462a85c2f505de3172a1fc0a901a54f1e091852aa2331ae488c40218026008406953559fc203dc81752858d7654ea93bc00d2a15446680380fd223140a636190289b8f089415b4ca3827e06ea252d675094a277425b89f496931f4c3ec95dc894757645988b4909462cfa5bfd19f235a10b48cc4affa55e4662406c0e3260505fe0d5817e83ef1e9c9c2417f82fe1f2cacc8aff09865a520bfd6e10cea59fc0fb8215101a033cb7995132cee5b7c0bf86950b560702406c1f72cfe5b8433a808701122754b7986ad2a260854b15880c93ab08543e580ff16fe27542ec85a70f4e089cb008326901b022404387d3056e4d044068dc70735275610a87e10fbe1f2c07f8b7f2aaa17649e487a713a9315615b95552a72371c9894b7d8b1e50fa48cc307123107deb3f96e12cf619d404387e10fa607dc10680cf056e315494282912cd2586cb7496a7296207045be8c8f8f4e3bd262ac1f7019e0adc10687d305aa58ac9a042d58302553c1cd41f78f965664b3f96e12cf619d4043806f0fb20b540fb869318aa39cc94282912cd2599c6478ca3056d323e04487d9018e5554b564c5586a60db49e38c5483ef1f2cacc81f718a63156b5d968498a7) (ReplayFast.packedGroup 6 0x3f643098824938b0c8c1a8837e932358b4a1e81ab0cea05fca0a87d30d260ad406680c7019e4c1c99c81df132238e4356963f138a511c2b5969d12265c4c73383a12d4a4732a23c6750fc21f4c3ef87cb0f4e5c84b2f968d00524c7403646ad8c7e55c4356499182fe06aca2380cd018e033c15a943d260e4ce40ef962d0fa61f2c35586a72aaa562cb1f849b2dda5c8c3d585690dee1bfcb6d89912df55c8e35386ab0d2619d43d395012d1a5014a1a81f70616094c036568d804a089cb46558b8d4e1a4c33a87d30f961f64248965f0f5615ac37b96fb00360094ac58426acbf1e9c2d897210ada0534b2f5339ac5a50f4343941502fe1f843e987cb0d2e042ca2c80df01c238e455f95552dbe58fc01497210f561bfcb67969d12265c4cb8d8e6707424ce2b90c7a70b6215b4091812d064d5c7eb16943d02165164b35407d80a601f2b8ecbe505da3032b8dcc1b094e3072b8cc11d27911ab6aa486acae2f3f24856827b22ed5c567ec90bd04c2440ab05c3a12c155c4e9148cd6981330545b783a118115c46b8389d7097a27a2b83c4c3097227eab7bcd0106c22c9ab76c6a323065b1ab74c4ad184d5af660e84b118414ce67ac84bd1746351c68081fd0ca25bfa4f0cc1b097a30824efc6ff274526464c889ed2672277a4e2c9bb12da27ac4f089c5268e25fab4dcfc90872455ab4cc7cb0fb2587aa90c6192d7d475e11396bca37f00f428892fa8db31b64b4c4fe780763e627c2c61723e533467f391d7219646fc0198f8527b254820bfc7cb02fe334488b93db0d564e042525621a2f21acc8bb533788ce11e48a94cd1a66e05fc66882c093ab27548ad842b22c94cde3e587d92c4205fcb4d4add95ba4cdab59c7d30f961ea40ba86f728095a76b448d1909863402b44c4bd0972342ab22c4b9095a2ecab0ec5771afd582e0bb8ddeab631f4c3e587a906421bdcb0755a786be571a9acc4bd16714cdeb5996888e831fcc3a083ce998b2eb49a48cdc96174cdc6628365161541e610181fd15ad315e83c850520c907de3e987d92c8905fe0bf93b118ae05fc88b87cb0fb20adc16c82a703ee0db4ad3834f02b60a3cb0f9358ab371fdc1e75599a04e455c8b390ad08de020e30f808283ef05fc62b82b7054a445c35482a70d5603840838089010e50d43018027062e12943e582152e0e58040fb8326aaf312c469e537186b20d945825341a34642f48cc91251252187cabc4c5782fe445c35586a92682021c0449371018e315a9b8d341020205fc07087cb0bb2169cb0e87a7056a0ca41439548a68305fc35591170d524b449ea80c7056a55241228c57894a50d262ac7d30f9656c2629d17522ae459c720916e93ab10c421b9150922344e48bb873922f505fe33a817f2606033c06e8107056e3154159417f8f961f64b10817e915304840a6417faaaa314c9ea8693115205fc3e595990d0e1a5cb3d92532c1627544884c538fb20db4b0b8c5691534f54349817f2aaa1f2cacc967b24a6582c03789d511525bdc7398c56915359ec12d836d11523d6456e83532dd2314c8bb9157215a184421b847701053d669158913a4523512454c3530d261a1c4549371114e20f47ac48a995ba1a5c3fb83cf114e22a4b74883d1112244cb86864f13d232ac598940502a6568437b959b02d5275604393d5042a275415b962b18aa4d02b05c17f04b603bcb4e8293009e01ac08c8fc9215a582c8bb4f59898612f46528b2702a652aa629c7f31eb1244648894911a6d24464888c532dd924465918ca106be2442a05c135281524466508d0b0fde193c48856edae225bb4685543183f250c2b88c7ef0972193c64d8911817e244435e570f8f560c7c0e1570d8fee1af2b82c7cb0fb21bfc3ab56ff8fee1af448b9390adeb1ee41c7490986da585c48456e9a922365425c8d6aadcb0a9c06382ba95bb5acc10181fd15b95b16b6283a3074e2e42b62ccfd07422f6ab57c12d0a615a5e15294a0accb1da40bb93baacaf0a94187933aac4f02dc15b55918fa60614ac8839ea7774eec3ca560fab220c5ab02c317064d576615282b8a97b1aa49ed86f72df552c616c828ea91f1f4c3e587a90f5a4f6c38583eb2dc950d63e987d900525bec37b8311064e048c36d53db8fa61f2c3d481750dee4be29acd4d524854b6ea4285b4998b4cdc6624cff830e5b12275c0c7019a4be49e4831109d52f765ee83a3074e2e4a5eecbdd074233fa88cd6772e01333e3f087df0cfe0accb7480ad03e931a617a8c68970f07fc9f4858f0fd64b6a54cc6e10b0e2e1a3a0cdc90e811d8e0bf87cb0ec64d6454c8ccf09924f6a667c763286a08440bf87cb26b2254c88c82c1199e0adc33a8225297a0acc00b97010c424a6cb4e54358f961d8c9ac8a9902fe553c3e593590986542a9edd38d2a9d2a660bf87cb0ec64d6488c82b715325764aa78211291e16acb7481c098af1f843e987df0f960db463396fb28f24c74ad34a998ec605fc3e5935918ae553c6678a98a467080c1d18f02999f084488c82c10cea0adc3f087d30fbe0db4b0d82b32dd202b4a5881f52e023bd43108323068a569a54cc7cb02fe1d8c9ac922305f6446462b954f286a0844b3a82b7044a0b043f789530d2e313454c83b70e2e52f4b74923329625c043108ccf07464f6a667ca91152a58142df8ccf124552f63e982d52a96))))) (q (q (q (ReplayFast.packedGroup 6 0x18f41475317aa164c5abb4d76905ea0bb4526576997c60bbc529569f9cda0b8c355969eaecf20042ec57658dae00a49a8805f05c5441612e827122095d8e11182e4a62b14d498a852caec3081c1e6575f8fb20d3abaec28f2eb718f432e57598bee1972b20c5fb2c81413e2fb966aa09b413c8ac917f0a224132babcd4b096a2a82baac32906421b3c18b408f811e016c030849eae7f44f4b9f90a080cb109c032925eaea3193c620573983be079c0679543194605145ae570580960ff2b81c5ad0f5d5b163e387d10ea959fe37f87aea5ab4b547b8565f900249aa941c61f0a0e044c94156018c7619825b0cb6105da2d9a823c3a316c9066e0cd819f208d57ce3148694abc70f9cb3f4c0398062da41d08c0cab9302cc75b94c3005156c65b38c19074a30025ced6c517391ab616c973889d71ab427555a18a2250a2ac5cd6d1a160e9c5d64c1797da0bb460b4821806a2082991c2ab2645551e33f9546ab0b187cac55435837250d27c2c6871f09552e1009702a96b1ffcaf24fb58e52578a586c7292be52bfe1af95a08fbf1ddcaa542218ee257220fbc72f2b0906ae3238fb482ff088458641758f9605fc9c087d315fe1ea438587ad02ea07dc0d587e10fbe1f64160965f008203fc08080cf25720244b0085b12b6206349864aff82fe06ac0fb96d90cc65c1434994e70f964e043ec94b52ea2024402f80612572251457f97538e8a2782ba8c6932e96005402183290dee52f4a02922b2e39198e3e987cb0c6e26443d487090cc543f687e825f216155c63209570a96b1f6489c89452572017c048804529694ae695c834f008258aaa5ac6412ae24ebc4ea86ab2d7a52d4856574f8f4e0ca2b9fc26321e55cd61b0836316a15cce17882ed17cd5c3e884825f21a159fe31f8608a06340f423c848108ce40c2af6d67f2e1e57b468d570f86c60d9c58e519788ce465ab7dd1e3207211bc8ff55ed86c22d02aaac011003202429edc47708ca454a0fbc7d30f9607dc3d4831b0dfe05d4a0a81ab02fe1f64ab3837f10d60244b2f8015019a568c9ed96a7057d219e8ab842b22c10a161428867114d244e5b58c050742303a0fbd6fb02fe06ac4898693282a1f644c889df0cea559c1bf81ab0d4e1f640bf86ab2e7257b43e593810fa65554b9f9707280a1bdc0fb951d0f555bee48986ab02fe5054b8e81ab2e721f2c9c089912e822782489d41502fe0d4c489938d019e5c3c9d8856f24565c74b9949138f96244c9c0922a92271f2c9c0817f035650541a987d91322277c34989e106fe5d14a7389130e8a3cbc19e805f1c56024411186412df5244eb9a9157215a5bb448984770b12204aba6d65725f15d2e009801b01215d2604190c4ae8f204c8f2574580c22afaba1c2a7056d07de18581f6ae8342b48bb826321f15c76b8e82e905e23172b9fc6a729fe5b1ab00c0432c014716215843723895bee00a96faae7b18a4a73573b8c7e1244aa0573980be4002b9bc1e50ad15cc62c0858d1b5d5bb6b229730a033118c80c5015adda4052b92d73722994bfeb9284bd25fd413eb9c904f0a164122b9cc50f0a1a457ab9bd0a304c643d2b9ac9d52e675a747b2891299b333642538cd6ae632e942538ba2ae5f08549624ce9874233a2b96d1ad04d2440ab90c64104a53e96b90959a8d5b0bc4356426f9f4a09bab95cc0d18460d9457544eb89d63052b94cae905da2b8a5f9cbf305da2f7ab93c3072675551e3209546aaef04d4abb5725985e12c4613453982aa14e2b91cfd9087a46b2b87c7d30f965c3ab90c9172e195c4e07081049d3b080c74e552d814654b2b76d0c108de430a0d5c1ab020d5b7e28592faadb3084c1ea50959b0212c46b84fbb844a0ae27d2d0951f763e92b5acbe905da304aa14c6690c3e00fca1456a5849a0dfab46c273046159fe5768c3106ca303a5fec1130a0e2ff29ecc66927b2538ab2fc64105720b649a7967e91530ca44548322ac7f0ca419e8326a7b7445c9ed4ffd88c611e47fe558b8c2e184487752f38c26186430f91eea227118c88950018c8209527fac03325f53fb6979861d0c3e457a7d1c69302e93e767f68f991f3a14147d14fed9fda144428390009fdb3fd42848feca91f1b0c3755447a2ae45ec288904aa86b011c28d96daa6833f2c13c8fa8a6731b0437546638dfe198a8b2cfc921f2315613090ac894b45848ab842f1f9106ae252943d0356033c62a86a50d56445c94b948e98ab12940ba955522ca5b7c62a955502ea18fcb3f51658d4e59fa632c6510e813156aaa80c7094a05d4b16943d0fc21f4c3ef87cb2cfe5ad498e96c3279112960bf8991094909be7e4917704de43e24c8c637104b188433047b5a2ca12348b546ad85d23192275c2ed17d512960d5867502fe505405b87d30f9650f44c8870b18aa5b643d5856f0d260ad4983927b104a1ab408c84a52d9e5a7448997130ff2582c73344a58d2649ec0bf8675056a1ab4a88870b282a1f6416191172a924ce425284eb049a4e8c1bf89450f6a4d0299cc69324f60464a8884fd267242b47e4827b2d792096349927b018e03344c8870b2db213f4b16817f282a1f6435596ed2aaa4e8c4125339a2d6456c8588463102527164e28437087a3f1a4e2cfcb0872456a412c6a72ae21a4c33a87d9138a089c30494350616013c1bf8945227242f45f891ad2332) (ReplayFast.packedGroup 6 0x5dfcb3049e58d1a3bda272d23d26c6514c1f5841705fe170c2df85c12f021f2c40087fd15625e6c6af8d4d13ca35a46a184e5093a127c346841d0cba182433c8f88af370bfc2e185bf2f32197431d849f097235d2bccc4171edd5e069b197198b7e51869c08ab0a47b16fc7bd936328a648f4558cab128c2350a558c4c709722ac291ec5bb270208543e587cf10021ff42ea81272cc216dc27a84f9093a127c2fe8541247a07d2b30c5c30b7e37fc6ce54538b8616fca298d4d1a86038ca30c4c11545514e2e185bf0972131c6ba80e315614f36a738106a7770fec78953638b7a3c3e2df8e789c8f038c56884bb1b1d38fe71f8f0f0a22391a71fc5051c7d37d627e8df4a53307b42a64e3f8a1238fa949c49909361f4ca29526d8aca159c3e994609eff0bfc1fd4f61831a4f327add59724da2bfa7a2c9e912ce12ec4fd4f3b9b1636343708d7c9bff170c2df8dfe9c8b119c78f4e1f88ee141423d84630a223d1470f8e45286a3cea7a0cd470dc2352279bcd510dc2354a5a4cb4909313cce3ba87790c113b1e30e85010f164ce20eac3650f82072c0ea87b71eb53b0e799842b1e353aa6071849e9ac317042de8d8909723582742cacf0dc22b326aacd5509762b1273ccd651ceb12e46c74e6fac1a197431d849e9cd702c422f4e5d8fb212442a64e579aae35a43708d669c0710e47014e539c76383c927814d0a9a048431d86db0c1138ee0098025029938be00796609c5b5c1c4f44e0f8c721c9c3044e079af61b846bc4dff9b4e1b846d44df59eba0fec2828f1a9be3012405580d29bbb170c2e085bd1b42367c6ecc8010ba5374609a93ba92630e9c9f248ed8a1e392a469c6790c112336161951691671acc7b745998ffa174a17fc2ff11661662465c8012f0122fe00c814c916b1aec76348b38c521aec3598ec68b330bfc3128f6e8997167ca7842ff9e26105c17f444b88ee3e0a20bc6bb1d790fc645a83f485ff3dec94985ef05fe3dbc3108599116222ec225925d10c2105c7038ddd08f2112401f89311be237d42ab83f11c6e376220bc8b3119a22c492e85ed0c16170c2de803311a6105c23c8449099603e445a8e0f1cea540473748b59176218433445998c161664019892f11a64b5c6e845999c0e377401f92d6889722dc476844b1c0e37fc23c850b0b31112e225850b1ed1112e45b88ed0c16112c23c8599116a03f4761444b8c1600cc469841791963744bcd80fd1d8d0bfe7bd929305fd0fc628d932685ff105c23c82ff1162538c73c42ff91a20bfc28284da85ff105c23c925d089217bc305844b05fe0fc445f88b685ff13f42858f691eaa0bfc7a048bf91da16647b48f551e82146c17f444b882e112c35c8e5c8b3316fc2de85988897105c23c86b929c622ec4308e371c75105e45f860b119600fc4698dd129c622c445d925d10c2496c7b786211ec2105c2258e371cad112e2f985f10b8616fc02181230052025c2258f4d015602cc7178ea92532096c04544178b8617040278061082e3cda6e8c4771c59234e2828e849197394c74048bf8b8617040778dd1009e0184465847708f238b428284db11a622fc20b8f330c423cda465c5c30b8216f4bcd84cb1196496c20b8e6a9ba303bc7bf850b0a0a374423c979b1cf13746077860b0b8616f46e88e2d2f320fd2716c47b08c638b27bfc0ef0c1622d423d847708f2118c6e88e2d1d0b0fdc9b184da9c5b17b474286211c5a3dfc7a495011eb93a167c18e2f1e9a54047b044db8b7e170436084da9ba300fc6e88e538c423a1245ac5c30b7a132c45a83f09ba300f401c85f30be216ec6e88e2d1ca6040407f9718a5274a4cbd4cf132f4f10dc7b757a582025162bd1c0ab00514a4e78986210be617c42f7860b0bd616ec21c842b2f425e946fc8f2b1b9e39e4aa68061007e24c47aa97712f460fe494984fd0a16392c9938f690086048c2ad802901ce07d40da96daaf4717acbb880611b9e17cc2f885bf0b7616f445888bb24ba21842248f41092638dc7258043024600a4058845503ea363c10a808c926316fc2e085050d825e8c49845998f0e1662bd2c6211ee95e8e9b184daaf4311e47ba579f814a02ac92f44498b8616fc3358448af3b048c014579b8b8616f4a719799916a132a181c6c706055e5e3ff83d2af2b0e0c16292fc9f1713fc4094ded8c3e37b23adc03101a603bc3ad429d84be0cb4114829d10ae179c7c55741877e1c943f14f0d840201d47864e35816638d2a75c06b29d5489e9138258a9d7191c21247458e8a5d02a5dc72b0a95516e0bb93e928b652eaa3fc61d29d541d60bb947f27d141a6842906908d641d2368c6d50da21f8abc9c7270fc61b542a657918c52494abc7c63d04ad233e0fc81fb145d22d646788b4af1b1b2c36487e2af170a249075789827e05149a84eef9b7a0e8c67b4eeb9dde3bac0fa57878e421c7c30456f98d225be298dc80306f24c6abc2c215100a0f62bc1c5a70ba55e063918754aeff07b424f577d85ea566a40ac1550e2a1fcc1e788a7107a237c4939449102a142439f577b900655429bfd37f2b355de61788c04aeef1bf49d157758dde4e8abb9c07f1cee098c7b657718a825cfe0348426a1fb1c8c2a54f4ba90653ccb5b4a6b9e9629aa136d73f21fa09e4136908aaea35d4460f576f8c861f8abb6d51b0cb95daebae8664aa17)) (q (ReplayFast.packedGroup 6 0x24c2225d78d0d9a22ca224c417083e0bfc23c844885ff127c20e925f08a60fa40ea85bb0b7a112c17f8609158222ce36481ef0a91112e1f486cd0aae18242e989fa889313f49dd441f83aa189c7ba86231165105e0ea85bd083e105c31586270c4611242ab84910ba622546a288b508963c7a45ac4790d663c6a20bc1d5083e1b343ec95ef0d461a9c20b860888930754315862311da22d478997a712ca11243598f4892cb497445886b329c63a0245ac1d50c46189c45a8f8891db0754313862b0a872b0c7a684631e3d107e3ec89e50a89105e3ec84fd00260bfc2018ef70ba64e049d3926b0b3a00840ee97010a96124481842ff8b7a27ec4eb9381098e256a0eacf7b05fe105c0ea841f14962aec2e9926b0b3a166c0ee81df1572259447683fb24be126c7b787d90d4e1a8cb8083e70a92150c9f084ed1c7e275c30449659572107c55d926b03c2077c0ee81d50ba6166c9c08a4b05fe16ec4b184c113f227dc6d0496392ca258c6d0cbc715821f64a0284ed0a912b0679987e324be1c9c22986089573107c0ea8abb0ba6166c9c085c315822ae46b884bb1a952b0620f8abb24d607840ea85d30b3616749d393811496176c17f8f7b0b8616ec560872316c60d4c6ba85590fc65c041fd85430b862cdc6bd8d112c662eca2a1cf7b05fe075420f8abb0ba6150c6d64ac19582130470345438aae150c9ba8f2a9587119c23c8f0a95832b0c3708ac09577075420f8a4b0f92355455d87fd1002105c7bd85c31b42387c79b8f6f112a553471f4e1f9a9612e46b84da183aa107c52587c91efe35562cd94851a4f07742ea4abb85fe075452587c92bde2f1c20f880115752f1e2fb85fb083a3af25a6cd5d0d1a34fa55dc65d2f31292e20f82ff0b8617045258abb0f9620043fe8da11b7e362c260868d178e2b3255dc41f0b8617049c08abb083e07542e9859b270217045a68d551af92d3620f926b03be07542e9859b0b3a4e9c9c085db05fe3dec2e08b4d07f6150c930925f0d461a546318d271b5b387c7228f0a9a4f07440e585c11a2a2edc59d83a727ea50ac9cc4b4d883e07542e9859d27021704567cacf09823632525c41f03aa0bfc7bd85c30b823cec52586e1169a174c935859d03be368c476925e969b3dec52586e11e76107c0ea82ff0b8617043fe8da31b1a3a1424e88ed91da150a525c41f03aa170c2e08a4b1b36166c2ea821515772aec2608d729497107c0ea82ff0b822d342cd8d9d0ba653c42ea9463042a53d45258aaf098e3502525c4c10b822b3c525868d0b2e3e0a5a6c1d5083e3cec17f85c11afa2d343fe8dad09821a345628bc7893a53d47ba4b4d8b82176c69381d103961edc2e99381274e15bc2ce8ac5178e36b405c8b4d074e0d94afb4f3b8e66107c0ea8f7b0b821f2c2e993810b3a166c79d8d551d0b1ccc2608e8491db13f4201804b11da3da42ab8f2b9c9614247aa4df9830e00a22a1cf130a0a142c7aa85571ed1107e17f85c30b7a107c6a78543112a539c79584331bf13c3e27692748a873c3c2a152758e4e57c2787c41724e9150e2de85c3083e353c17f84252a823c3a20fc1d505fe16f420f83eb1ac213b42a189e9280a3af420e860908a6497c07193f7954a13046a24ebda80a126424f845303da52ec3044543883e07546b084e305fe150c1fd88959e2610ac7954543883e07546b084ed09c60fac17f85bd083a225422983fb0c12150c4fd48959ac2107c0ea84e305fe0fecbcc92611ac2107420f853f05fe3c4c21c8df927c2497c0ef80e30b7a19743308ebd112a553a9f0c7cb2c8658341468758a58b18eca7f8e3e883f107c6b052758c763dba787c00d24a638fe78984391bf136ae0f281ed27ee15b220fc1d50a8a107c3ec89e58fa612446d58548883f151420e83e703aa0bfc2de8e3f03da497c20f855d1e66004c4f489fb24a614ac2a1ca0f07de3c4a20fc4171ede151471f85430b7607bc3f181d503da497c22a815d083e10741f3928b05fe16f477b80291e1e2cc46558d450cba4b4c3a988032d1235b4a7a835713c93c3e17f866127aa519277bc5bd1c59394ebd08f129c7f151420e83e703aa0bfc2de85490fa21c9c72b925f08a618244f497990a8a107417f85490e4e4cac0ea845508a61f4472b87230fba0f9c94584171ef616f4707801313f6287c4dc92530976259c77b81830abe14ac5078e531c7d3bde11385bb039616f40fa839f041a084c4df898b13a60e84add4e5783ce124c2b641d58b7a075478745458a8e15140f687d9093d37feb068f6e9beb08349624d8786be49d20eac1d509cb17042df8d870972357a26dc4bb1b0d075677b84e5082e0bfc7bd84db09fa07546ba8dff083a19746fa4d75acbe1c8cb1844db9dee176c2728f7b0f7a170c2df81cb0f6e51842a481dd0baa597c2b78e570b52136c6918bc3168e369c6d48d7506ca0e9c3468f5da7c20f2a26dd46109ca15240ee926b0f96597c0f695ef0a8a3bdc20b82ff1ef616fc20e925f156219747ae84db11aa22dca7a8f892cc2180422b924f00565c6493d94e72e5d5c6620b979b25ae3c6ab30d1832de5395e2df8d7f0972395aa30c7c92e3148f6a1583ca9def16fc3fe94609b3b1ff4bc141d58bb6170c2df8ef703ba077c108854b21fa1f6424f8d9d1a46369c5a38bc3026a075277bd65f24d61f243e587fd0a96) (q (ReplayFast.packedGroup 6 0x1522225c1d50d9a0b943e587c70c0a112c2498a4b0d920b943e381d50d9a112c2b481e50f9217042de85491b111b2617287c703aa1b3422585d18ad2076c2ea44938df20752225c1d50df20b940ea87a30896124c2e846058932395c92f45d18b8216f46de85ef0bfa362434a85a48927112c17281d50f4615bc2f785fd0f961704402859f0d2a124ca4e849f01c6318c56781d50dba1ef40e587b70b8216945db8d15074e0f349ef92ee89270b940ea85d108961b342fb87cf0f961f1c2dd8e5724be157cb9f81f488970b940ea87a30ade1b3430286030bde17dc3e587c70f921ef40e5844b1cae497c22a82ff251615249278493100220142cf94f50cba5ea42a28d3f174e357468288b5074e3e2435d93e48a8b075417f97a91eea2aec23c8f128927075417f87a30b72064401586cd0d9e1afc2e081451db23d547898e4b0222141c26e88310275112e94c849e85cb0754172886312c6124c4b286cd0d9215142258dab0a91112e0ea85ef0b7e16ec2de8daf1aca148c378844b2f52192c6ff454583aa259436689630b76112c248854492cb07544b288d310c60b942de870d1ab125964b1896513d2218c2dd85bd1c5a26824f4c3eb07d20f9c5a449a1a80a2f1c75e8f330c12114c92f81f113f21f8a4b2c49312c6218c17281d50b7e16ec2de8a1d1b5e286c28c85230a8a10746b297a911a6501430489650fa21f74391976c92cb15240f681ef24be1a043f1449390c616fc2de84931cf1234e0ea862b12c9124e4b1886305ca07542de849324da4a4c1f586cd09c614fc20e8a0f1ab2234c4f4925e91a7075435195e311a6259631197a88927258c43182e503aa16ec2de896503ce07c424a84932f1a27a43e8872b0ad2138c50789a11b012596229896310c607542de88b314321f443e986cb1c5a0fa40ea85bd0c120bac315862312ca28ca50cc5bb03aa258c53f88b308a60fa443182e50b7a2ac454a86090c5628644988d80952b218c17285bd002617cc54a4ab18b7607544b18a7f1166218c17285bd0c4e0bac0098a95941e494c50c4a7f8d9a15a40f281e91cba5e3250cc96310c607542dd85bd09c615a40f281e91cba5e3450c86270c4624c4519d7a91a8928664b188b308a60fa443185bd1c5a18224b1cd6110c7174c43189630b3613924b1c86305ca17044b193811589258e2e082e510c613046be486390c603bc2e985bf12c6166c558496392c6218c17284c11a7d258e26388638ba607542df88630a32148c2cd928b0bb64e0453f8a33152a2a8c1ab97a91c7e35dc776486385ca07542df85bb24d64e040ee81df03c22b1c4b1862b0c465ea455044978b7e1704697836516a90b9624b82e487bf22d47ba42e587be218c39984fd03aa3bd417285c10b7a36242de85c105ca0f7c6de85a58d1a3dd21efc5bf0b7a17041728db509fa07542dd877107be16943d38d89158223b450c925f093207c40718e572f1a4c3c008822f080640c250cc5c10b7a07543d38a1714325aca560c2e503aa0f7c3d38ac10c56188cabe4ac18b7e16f42e082e51b6a114c0ea84fd07be36243d38a1714321bdcb59860905fe16fc2de85c11b6a2594321849f01c6130456543df8b7e16f42e08db50ee2285c50c84fd0b762b042298d8915922f4c2c98f0107be02545ec81db19ee0e8469883d916ae0c7c09a8e4a87bf16f42e083df1c9e04d45ab4ac98ee21eb4313818324921b341ef8609280a06fc0ef81e12ede127a560d59f0d9a49b24abc18d0efa0e6a431c4970b820b942de8b5705ca125c6dd81d50b8216f44ab8bd3142e28642df8db50dba1ef42dd81d103961edc38186ff0de64c6c6de94051a622b04564886319ee2ea4499893d112222b41c6893705f20d4c1b08357188a3304ba0834b04963cca5d4c7930b223622564c725198236241ab85911dca0f2a560c5c10b7a285c50c85bf1b6a2b0477749578b8216f450b8a190b7e36d436e87bd03a2072c3db87030dfe1bcc6de940512ae0e9467b8ac19d120ab4bc38862892f0b9427e81d5092e0bfca5181d50dba1ef40e881cb0f6e17042ed85d30b3a2b046838ba9165a358c561c3a712ad2b0644a92c52f51136e31d94fe892f0b942df85c11abe4e0456482e50b7e170426d42e58b7a16fc24b8ac11aca125c1728ac10b7e16f47234ac1a84e0b924f2c9e51c063c6a24bc2e503be49ac24b4abb9a9232945938ba32cba351a24bc2e503e216ec0ea84972f1a038c2de89e913f212641f48f45083e3af255cc3cf1b921cf24d0c3e903aa268475e4a4b83aa3da423b847f1e26389c315932893f31f4429f8e5693d3038c0f881ed0b761f8c4f483e7083a124c2de8f451e6623b4a328d4493d315342b08498892f0b940f687d9092e152a4f2c437087a37aa4d0c2eb0c5624c24bec5f30c0a1c3a498c93112f925962dd893112ca1f8c2ae897d9e2e11e47c149659b9611e46e949578b2a515c9cc493188ee11f478f48d38c56100c009860891671a9c20e849e88933b0c21b84311e0d105e25c8d9085cb0b94bc042ff8c560fea175c3e90c4e234a172c4fd03aa16ec2de841724be127c1f48453083a107c1fd82ff08923dd422586092656088c17282eb1d3e3a3c45989ab058a3aca459c5d30aae35d477042eb8f7a072c2de83ef08ee27a42ed85d327024e9c2ce89a11386255c4be89f105d6) (ReplayFast.packedGroup 6 0x22400780cb06fe586c39b47c181120114065800d0f6e095495c47b78bea19942f585f70d2a1c3c81895ed23622dfc3db47bd8846109c24e85f508bd1ede7a08d3e8f270c241a44785a83206ea1d4c2f118c902ee1d680bb07521e1410393088f1f01fc1de83bf16ca08d45c0473d806a06640604701874a332a378d08123ce141c90546cbadf21ea21aac355046a43ca0cdc19b201e06748104657976a36142c78d808ba3087c04d8808827320ac09c45a5a89624ba2cfc61d257a4ce22a2c079236246a4282850923324dd482844e58226142436084de897718a4a7a4493830e04ba150c26718a908fe24985df0bba08fc1504493933e124c42b85e324b20a82257c61304f63864a0386568927241c4cf4453830608442cf81be889707741ec444991ca237220fd63702dd0b4e38086f10c11075e0ff92aa83ab5ce498141d18c7610820e5c2d303aa07440e581d70a8618ac2ea85d303b6200424986cd0a3a1c3a0ebc1d103aa0b4c0e5859b05fd072e0e881d50396148c17f41d183ae170c2df844903a235320e5c5c303ae16fc16985db1a46075436e87bd03961edc2ea94f10ba608545a38bc310021ff455e8da71b520bd41b283a7095e0f3a0e8c41f05a6132c22481d703aa1ef42e181d103961edc2e0844b0bee114c5d282d30a86176c0eb81d50dba1ef42e181d103961edc25d84e31a96354c6818ac3165112ee16985430bb6075c0ea86dd0f7a170c0e881cb0f6e17046908da3168a0e9c5618d9b0b3637741b284e4895f12ec77d444b85a6132c2a185db03ae07543de85c303a2072c3db85c108961b2c36684af1a422f042a2859b0ba115166d18d9b0dba1692257c1d71e1d112e16985430bb6075c0ea86dd0f7a170c0e881cb0f6e1704225821108a612bc5018a0b130e25c44e784e315862802257c5c10f6e072c0e885c30f7a07540eb82d308a60fac22581db0a863ccc30484af0b36138c1ef89311ae5150e3fe859d0ba512be2e087b7039607442e187bd03aa075c1698453089607842ed86dd0b761c3c40085d30aae12bc2a285430cea1f8c3918d9b1a42368c2d2cac3168915166888d7b166e2b0c6b844af85a6084410a81d70b8629242608bb288a7112c10881db0bb61b7422984930b361c3c6ba8d9b1a42368c5a28ac31781124e2b487c70ba5114e2ce8094889749ac2ea965f0f46166c387418b831637e220bc0412f450b4e2de85c303ae353c22484170b7a075c2e18d4f05a617046cf85bf1b4a07542718523095e539c93d934d1cca51bca42444983ae38fcbd4954d1129105e17f81d487bf3ccc175856a85cb51743c942d383aa188c31585eb03ae170c2de8d4f089255044f241d783ae234c0ea86230c4e18ac16985bd07be35120ebc2e50f92105caf782d303ae112c3e585bd178e38b4304845324be038ca3293f6882f3584169c1d705ca20143fe8801089607542e082d3082e124c68a8d8d0a8a166c38788d31a8115160ea86dd0f7a072c3db85c129e22cec5db8365074e139625d8efb2d91124e0eb82e50ffa1f1c0ea84930b36518c2ea845303b632342b4851d1261124e17287fd1002112c0ea870f0c56075477a8e52882f0b4c0eb82e50ffa200422581d50b8236fc6c584c10d1a2b3410a85d50b363b847ba42d383ae0b943fe880108961f240ea8d550e1e3bd446982d31a8e16946b742d383aa112c17287fd1002075c3e48d550e1e234c77a82ff100a1b743de81d103961edc169841729e224c4249441791a607543118ef50dba1ef40e881cb0f6e15bc2cf849311da155c94585451aba341420b8ba689272e8c6808d49164e2b0c69f4417874e1e3a169c1d508960b943fe880103ae1f246aa870f100a234c0ea86231dea0bfcab788ed1262155c2cf928b0a8a329c1ac8d0483af0b943e481d50b7e075c39982d306a64d8c40287c109ca1cf420b84932f5238fc0fb828b0cc91f0617293630ffa075c399844b03aa1c3c172936305a6075c2df88d30e7b201459783651a111b2636c928a85a716fc2de82d31aca0b4c2df85bd1ce90b4e16984e4882f14742918d270a910b4e172880503ae07542df82d31a12105c31186c88977075436e87c103961edc35986b91571105e17281d70e6616fc16988051a12514c459865d0d910b4e17288050ffa075c39987cb03aa1b743e085bf03961edc46984b90c9e1cf449688ad28a6345c459925f079e1974a7a86b91f11075e1729363100a105c1a984bb0f861ef42df81d103ae20043fe8dc51a662d641ab83611986311c46081f72b8a0be4119824319f2322c1d1838d05da225c43a82d2897716fc2e085bd1b6a20046db4417882e0b940ea85bf0b7a37043a78eec882f0b942df8801082d125e10a85d4882f105c6b3449389260d941ac8b0889272c841af8c9e88970b9425d88050ffa20042258493092d1e3e3c993df2d91125e2e085bf1b6e34bc6dc81d50dba1f040e587b7092e1b24325873d125a22b449b83a707462f443ef8cf48d93075436e87c103961edc7b7873f0d763732249c2e509761ff4400844b03aa1b342f785f70f921524945865d03ba17542b784930d920bfcbd446c983aa1b743e087bd0b7e1edc6b38d6919522cbc1af873f1ede2494359878e897716f422585bf05ca1f2c0ea86cd0b8236d46b285fd1b1e12ec56880e324be460c3e48605ac56)))) (q (q (ReplayFast.packedGroup 6 0x2e4a07ac0971e2214a407a803102623d9c0f087cf0bb23bfc05d8ea507060be403f87d7077a0f041dd8f7906461eac3c5835318b6335467e8b19058a1fe448340f59ece07843e785d91dfe02ec752838300fe07bc3eb83bd03e207a414e8eeb063e3de43d586c311d218743c5885d19fa243444e86eb0b120eb205dceff012e3c4403f83bd07823adc79f80bb007600dc7248e25056a384c7b985ed1d76186412e822b10b64b1c9ba8f670f1a49a205dc3c1077a3adc79f80f51ee619ac05d40f587820ef475b8f3f1dfe0be404b8f1100fe0ad433d8e2505663aec007825d0452217c41680f51ece3c24505832681eb02740cf8473018102ee1f08eff05f2025c788807f043a186407a92a91ece217c430882d01763de419386c310aa18cca828f6c8177186404b8f1129f6389404e84750e7a113c7244097817639dc09e8ed7007e187c4bb8f7300fe08cc1de83c11dfe0eac18081972552217c416810f1d4a3adc33d82b31e7e003c04b80171d7611bc39e80bd1c9203bc07b8df7063e292c44f410fa552215c086925901360e0c151888125da179c7a98f3f060a1b3428c8557021e13e2180ce77027a3b5c77f89771ee602ec01f83ed00fe07bc0f881e103d20c021d5ce77027a3b5c77f80bb007e25dc7b983ed00fe07bc0f881e103d21e9c0cb83019c4a08ec15a8ea507060a7418f8eea832f3d9c73b80bb007e187c3eb81e9090a4aa47c5953310be3d4c724882d0a4248dc2b5952f1d4902ee73b813d1dae00fc30f89771ee6373c03f83bd07620f047bc86c314063bfc19388e910ae217c42e9259021a20b4486889d01761e0437586e509fa1d7c361838306024bdc97e8305075a0eac19883330cde19c41658117032e386a05dc03f11d2217c45c885724b204f476b861f00fe02ec7828f3f2a5e153c75240bb807e23a442f882d12ee3dcc1de83c109fa02ec3afcea51d6e19ec1598f3f012e11bc06081911c5d02ee27e861f007e23a442f88b914323d9c42e889d105a215c0869259027a3b5c3618dcf00fe0ec404d838306024bdc97e92ed060a0cc4199866f0ce20b2c79f8117017625d43af4a4b8c421a5250cc50b1de1280e73b8e251dfe25dc7b982b51d4a04f476b86c3007e187c474838310ae21744409259121a3d4c9768f3f0cf25444a8089751e623d9a2a7d7951d7504f6a7c8f53027a3de43608505007e25dc7b987cf0fba153c96583190bee1d64a3f88792a29153ea7c8f53027a3de428283ed0142187c72481130a9d04f6a7c8f5307da028430f86dd063a392409e85070a9f38f477f444f813a19ac94f939b10ae217c92e882d089e03042a783a50a4222047a949778d723aea4bac5050a163d4c2ab8f6690e3280c50c8a4b282a2c945a0897512ee1a4c43880e105c219ec17182f115ea091c30482b5152a12f45ad4a9581c20b8c1e085c50ffa2a5414381069497292c50c4a039432292c55c8a1912ee25d4070941514062c941788af50e124842501c87101c20b8414d8a03143250543d487af164a1d843b987710ade2c5c5ac817b058202dc0678adf265e28ce51993489407280c50c4ab994322ae4501c7fd14062d6a55cc871078228643b685ef0bee19743d48ab1a5aa5e3251bc5c9281d28cea4b884294332d7c50c8b5b15622c9455c8a3714662b7c1d38abb01da12cc5a54abb8b1e21c417093bf05362c5ca2d8b4094672ae45198a3695732ae49d88ade95732d7c5588b25074e28645ad858f10e20384170829b0fd64f0458b93e9113222444248933269253442408b4095632ac43038a36956328642648b5a94931b4c18b4a199432292451b4a95af1a1b4c1914a198b8a2d7c43883c112ee25d4070821505c20a6c2ed8b2505e22bd49e082a716822c5c1d18a19019e507caa24a1996be2b7c50c93e9248a259253fc5ef0d2921f67d1974c90e31aac5a584a716811c6e05b82c08e3322442c7876902ee4fa41d294db29a24b3443e87190e3621c2525ca3705ea0bcc59294b515e929262ed82f5164928ce17a8b2526020bcc1bb8af4943b14d4a8e853094332d7c2cb8ade830f061c27485669417148c9f34a03897a2d02500c0432f391a3e33584670d1d21461db815310a127e603f8ddb04ce396a46cc1e5073514569b9851511b223ca4f4c7ed02f2160c6ef437d90060df41e949e58f720e324e7c80306f20f4a4d0c7772c0d261e9ac85db169d25c610990be92cb1fa4b8448f98c2210ec47c43018d860e0c18049638dfe055a498c7250eb924962ac84f2920f05c4476c20328750c0e08d830291cb11a423d90ce902b19e422f435584062052173c2e706a923768de84312369234e32c865b0c1122d63e8839a91675ccc60782e918bd225e2fd85f30cb92256300968690c710dc23d886290eb184430d921a90c73ce40004831a33246a42839050905717d42f6865e8fbf470c24691c68f8717ec2f9865e8c0b033c9c682c10c021f04302821102121f0c5ae46018c0217cc34a47c3aa72328a3e0c5ff0be21a523dec5f50bda19723dbc2252ec5181610880cb25be032cb798211099653c42d4926b0f92032c3db87bd002255042fb84f90c091ef6b15854a8f6f0224108965f0cca0114065800f001a49ac3e587c70f9253c42d485db09964e343de8ea908b61f0c3db87c104a6251488190bd235a2dfc131971a8f87) (q (ReplayFast.packedGroup 6 0x45bc290899f063a1344269885715f244b24d8c01d0bf226c412c84a906ae33ea4b6c3e522ae187c7e483e7094a0a8412d916100aa0fac8b7835306f60db41bb96bf0a4227bc4d8895512da141428387f3040e571a150c01d0be217e44c990ad054209ec13b90f922ee44e412b836f241d3306a4f825d2c71327e30f899e99170fa41f5846b09fe47f2642d157010642b2632d6d1205d318e3fd961e98b702e48134c4787ca0fac567d07723d2420c283920c93a31f443d4427f84860a3a136c27f04d9273638587ae92ab27341f383e90982255425396c713a1284e0ba93c0895312a43038c192d1528261f483eb13763d844f349fd83b60f624b0c20f299512a62548c1912c212b44ac43d5841e0f52254c4a9188d27d63e383d689670e9456744a9983212cc2ed84a8931b0fa41f58e42895312fc2548a08896730644fa85db096627f24c4c9890b2a163c50949899312161c4c64c55860e0c8a623c955183212d44e84c45874a534260cc6ab07ce0fa407684a0982f07940ee81be97e71c8caf74beda40e478c282921697c7076c2ec4bd9830651b25e9c0ed24492f461b983d2979305f409f81be978f081497494cd15fd2d1e5a38c2e9787491ca354b918b2a2eea1f1c3e300c20f9c04980912bc25d2c07080432d3e2afc3239247058258fc5c8928a978351944f04abfa8d62afc1714ba9ae8e439a5d2c7a50f3e1f8a5c9d2db0b712e463668b898c4e2c225c0c3a52c952dd6381815687c70f8c0494b6585d2299a5adc47b15392d665ad81ba87c70184af083e304265bc45ac4b5b83021cda5acc3e3282a0184af08425025717ac2fa812a968f2dacad98c3287c70f8c261971c95c70c1c1a848638c861cbca7f43e380c2024402195672bc22d1c0d5806f15c6218c5ad8ea716b207dc4a29729182e2fccb8e83e316bf12b460843e382a61c5c10187f307c52d6eb7984ea95c70184af082130bb62b8cb788c21095a30e2571c2e900c2578457182130bb65bc463884ad19092b8e03080910086559caf08b47035601bc4318beb17da2b8c5f196f30fe60d941018ea716b207dc5ef871702a60f8e1f1958696b30dfc1808b57860e1cda5a5c4b11839218e5a5886296ab0e8ca6845858ae616342c28bc896972d1c030863b267e5784160475f8c861c8ca7f427f8ebe09fcb96486383561d122b0c89f113a11bc2b0825d10c5158680f8275202114ce2b08532968f25c45a34b498c420b025a3d71d075613ac25b88b2968b025c9d04b41862e0c82597ca5b05de2faa594c6750cee1f8a23fc47708fe40ca592c15306be52aa590cae305de288a410c82107ad1cd62f58734963f2b1c17a8a5695772aec17982f114552c6615282b6962f0bc45484b09a5f2182433d82e095eb1e6c3cf853495d31e843d2853495bf1fec3ae4ad18cea19ec9c74acf8fd6163cb254acd8e0618b2565c1b929e12b2656490d708c64382564c47908ce433a561d46b2ce22b0a563ca8f05e6303a562c1df0f960b82561d26705bd2b0640093a6957b0aa415c4abb94460bd45744ab982ba0eb222bc0e708ad1836979958521ae183486a46fb8dde1bec3044a95842a042252ed46b24cd286617982f51825282e5f682ef14b9280e3ff8e1087eb11ec01c83f484d3280c1348275212d280e877825d223527069ae86ea8ad700e42b5498785e20ba463049778b7216d44bac5570a61247667f85b4920f027405e489f913e423413490d4913f09d412e910a913b227413a825d2221227686f8269211d21be30d8e00857f17f415f486384d24072410c1df05c5206623c91ae8f1f440c16291248f1b118c8d2475f84ea441239ec0832179153e231854e8dcb1b34175466f819238ba308c2c101520ae22b5c61101f6218a2a7c47b206d14a64c38b1e88af115c92f45218c3e1a2227cc7a71919113e3fd87a90fa24e8a1d8c0e105c50eb63918548875720049c043018e5e570a15fc2a925190a8e2fb85ef0cb90a76021805f051602420f7c5252e0907a612182e283931df4b0c419f8b2e3eac0cb86871086506c15c419d87424e4a0cbc177074a069a09ec5830391043e1ab941681eb09ecac440bb8176297c17a8c1881770bc41798a9a812f01fc0f781f103c207a405d8ed729f23d4c04b8f671dfe03d47248319063a39dc7758f7904be3b1c30e8f81123d03d673b80bb1dae53e47a980971ece140c77f819d022601fc0f781f103c207a401d813b250220d442e891d1d8e3de418d8eeb04be531204bceff021e3de405d8ed729f23d4c04b8f11032e3dcc3c4813d1c9239dc360850901e9065e0cb8097252a3c420cbc10f1ef202ec76b94f91ea6025c7888e25032e3dcc7848e49006a3944940885d11d239da0cbc10f1ef202ec76b94f91ea6025c78888211c9204f696585ef26e9043e05d8ed7012e3c441de83bf0d9e0c5c0088a0a81eb187401d86eb29d24aa205dce771dfe0be404b8f1101763a9407a813d1c920c9c01d94fb1c4a026c08785df10dd04f677f8ea50706025c78883e500fe1f5c1de87cf1e1214947b982bf24424a4430c866d29f617ac2f986250d963de47b697730d861e2431989c1103103d607a8f6703c21f3c2ec8eff01763a941c182f900fe0ef40f483bf07820eec7248327064206fc0ce86dd06a62e245c08b9116ea1e3c199820b0ff20b141bd83cf1bca) (ReplayFast.packedGroup 6 0x281488491e5183210fa02cc3e509be47a42a882f921a214ac011813b0c06016430c861323ce47942238527053a3b84884831f0e8e46641a5832d1369111e1f2821b0276007400a96e720c6111c42b94c504b60242223c3eb07ca477408d86c707d2476c1f391d907b6234426e840f10120a7e051809d04f3449c15a903280b30fac1f291dd0aa2046c36390d104360fa48ed83e723b2008c1ed80592dce4aa442b88d1053e1374206840f088e23f202cc3e509be47a41f591dd0aa21b1c868821b07d2476c1f391d90a56008c09d860307b6149c2ff91992372016414e91e50c6209e4115885722ae23f42fc866b1dc2479a02cd0d122125c3ca95805889bf0fac1f291dd0aa243441f491db07ce4764011813b07b6187426f90630bfe4664344822b04f25c3c14e91e48d130fac1f291dd0d8e04ec42b885d021a243418188c3065a479414e91088bff0f941f391d90276007400a8091051a15ce21891e48acb086c2b9455187ca0f6c01183e723b20fa48ed83eb23ba43448c3855123d2137c2b290628ae700dc04e93fa8acb0fac1f291dd0d82187418c91990aca1ba448f88610bfe08aa2b2c3e50e661ce4a6a91e489bf1b0430e821b007638dc089885710c2234426e84df081a103c42a8447888e20222a8c31b07ca46e48cc813b003a00543ad808c8a5b17e48ab42418436186433594cf2551016602c863504820cb418e91868a57005400e813b011a008c1f283e70a56434421590da8a5715cc011813b003a0f9400a83e907d6024412d868923b647742a887c10aca14ac296831d230e46e414f86c70236235c4428861060a08a41158383006e18648939033056a479a2b2c3e907d628344c6946d17b2159450a81db0f8e17644c447c187d60f948ee85010a0647a4831831f247e46e43add157038f51f40e346898276005400e809104b60f9c1f5861f007e267c42f88b908ee0fe427f842b23e917fe13891568ae7008c1f283e723c610ac8fb44a98a9e476c234903288e720648cc446badf611ac8ed8473206510fe145934e84431e9c3e0402384420fa421f94290cd2217c45c94e31916153c2b980230372118c8ff402387d2153c01180150952034a2b9c46307d20fac8fe850720e112a61f383e92d8e129c4ee443f87ce436c1f490dd091a2774b6383e707d2306424c849b0f96077c85683d712a508861f2915704420a8609d801d002a0242110c3e521a20f9c8ec813b04b608848cc8287051a0ddc88491e512aa184c115885710fe0bb472f422187ca0fa48ed89db08ce0f948f3835307ca1f048dc9797038d04ee1f383e5290604ec1f283e723b20fa48ed82a10442256421f848d13b910fe1f383e91832038c4d184a105d20bb44c9895515c21d8a110c3e502763fbc07e82a082770a8409d82210952268c21f82ef12b110fe2ff813b044212a44d189550542008c1f2801507ce0fa4a0a89f30f820ba434690e923f6401c81e861f00aa033c3ad42218276276c09d822112fe15cc1d0843f137515ce46c825b0276008c1f2801507ce0fa44d8443f8276088421f83c30542008c00a857312b2034c58c96508ae715cc50989a28ae70bb41504221887e0f0c09d82a107d208849c689e713d61fe4105857326e623c44718689137650744f1468980460e049eb89dd18321cdcb2880cf12b110fe46c825b027627cc4f7843f1412279c1d18bd90ade1a2221fc13b13e627bc46c825b054215fc34483a3137610fc4f1c2ed134510fe1f483eb18325a5c4ee87d1087e57bc8fe90dd13c6133c290468987ca0fa41f590c5238e47248e6861f18ca06e4344850720b127be46c825b0276008c1f2801507ce0fa44bf83a7136343148e18fe1238e187c02a875b18c911ae2358485206d25b60ba938e91b304ec15082f1132517fe09d89da8bf30f144aa84d190060f4a0e3c3c512a904ee46c83e507ce04642f885f902760a24330413b87ca0f9caaf861f09a204ec08c82a10be217e40e38fd904e2267c42e888f0bfe1ccc32e45ff854217fc1b441c787ca0f9caaf861f09a204ec08c82a1085e09cc8cf899f29aa2174399888f12da0da209dc32b07ce0f9408c82a1003a17e409d842f11b226c412b413b87ca0f9caaf861f09a204ec1958119054200742fc8fcf038e095c12c828909523f642ffc3c51fc1071e1f58fff02361b1c1f48ffb07ce3fdc10d82a10bfe0f6c6608fb7133e016442b880910fe0434051809d1cbe0c147df8f9305860e04709413b87ca0f9caaf83e913de10bc7fd83eb1ffe0f9c1f281190bf200fc09d831b063240247ce86c1102651fc236873310f2071a09dc03f0c3e0fac4f7842f1ffe0f9c1f28119054217fc7ec8271133e2174486813b063a40247f085050d824ce493887811496071a09dc03f0c3e0a844f7842f1fb209c44cf885f117220d41f48ffb07d63ffc19580270c060c5c7b083e507ce3e7c98c928302260fe41ab813b08d611b44aa81912d56071c40d974f0b6927be19583e707ca0464150801d0be217e446c866113630a2412c919f095225b61e291c291b30f9c1f281190be217e433094d506f60a3a2f4c30706960d243e888d889a300cc01f8fb0854342b47e483e507ce1294150825b22ae00cc8b0805507d645bc30f896d22720a3c2f4904b13620cac6f989e309a245ec282852089a30f948ab861f07d6))) (q (ReplayFast.packedGroup 6 0xc9c0a48969134e080c49b88a512361e542c889a4842f05ac4ce8217135e0b941d383a312f2001c4cd42e5842e26bc36e816b133a1fdc11282e512f2001c4cd87990ed21e4449e88ad0dd224dc1038951019e0ada374c16b133a089c1118353064205244b4897d06ae1a3e00e899885cb085c4d786dd02d626743fb81fd0d1e26a40bc85830ece0b92347c16b133a07f410b89af0dba1fdc1cf899b02ee1da437482e585ca02dc44a4007844e089400342178d1e25e411382252676266c0bb873f02d626743fb82b7016e25a40b5899d03fa085c0d08845114a0f2c1b286ff13591cfe0b5899d044e089499d899b07421b1e4bc868f87aa2544264938d13550f560678dc6842f04d4363416b82d626bca0a895107aa085c4d584bf13490f560b592dd135d05ae1ea877d12f21fa40b5868f13361da43cc8791127225a438e895104021e5c39f89992636178c4d647998d1a26923cbc73f133225a41af835b135a0df44c7477d83220086112871d00420ada3adc22321e91cfe1b5822704461ce61a583490f92112a363c70b134d0f561ea8377131e25a41bc89ad0d1e266c113801b044a004c38e895101161f0c03a86511f820e0c7e843d58d1e266c113832306420f544d783a512f24c6c0a4897c87ab1c2c1ea8e3a82d7089c36e832306ee0d4c36386dd044e0c9c1bc836b026226644b48153135a263c347899b00360894009871d12a2022c03a816b1072221c57f94c107063e9c12e8fbc8e3b0894a0a8601057105ae100807502d51b1e36389790dba089c98d89ad064e05244d386e126de26ba363c6dd044e1b1c4d7896906460c9c1a9837706d604c44cc8153282a263c4b4868f1336006c0098951011601d46f3884d1f890ce64f283388d8f1b7411386c706f20c8a363c6dd12d21b1c374c59713491b1e11386c7131e0ddc19146c7935a0d9c0fc87e70d1e266c1138323064e0dac0988999053a178c423468f844e08941cb81db13ea0e621cfc18d073d1a261138225267518d610a85d68c63000c07183bf02c61cbcb7594592dc6029c08446038f321ecc3cb45ff8fa21f244fe839a8bf3000c43e45f194ba55220eac00303a9178e38b8153107a2224493816f15fe1cfc09894d28acf1aacb3845659b2a12c46bc45518c7a0a2c990435d807a186c1ae453b86ee4c02296c0ab278514ae6b68bad0b063592293c7210c9113869ed916908c645620cdc19b26950e7e11382250efa0e7a26fc0211b8d13664a1976889af15b42b387710b71135650c8b1714b1134e56382f1163d11be101937f2891114621a9194888f3f5c2168fda888710bc21d91a087d71c741f544418fa61eaa21fc725069d107e40b88430341106e2df8135083d103e38b840e88231c5c1ac873e87530d8c1d4440f86be220a203c3b50fde101a206c7152c26487a205c7ef0c9e361a204c7f306ca55da203c69d2c690fae267853a87d305d41d843e7a6d2173a1f2c20d019e5c4a1edc155289107a607081e8865b0a6c17c95d685430c1c190429f86ca520214ec3a5268509e62319134844342840419130802b1b1c00a41c7aa125d8209dc1fd02f2069208dc72516c50166a4d8ae6804f009c13882652121009e856825f21f1008e30f9580803b1c941a5401582360e0c182886d25d90026215848d07ea4a8c706400783020e5a001c0230006001c150813b07ce002414692ae800f000c295813b003a00541f3808d012203bc12d8007038e436c30f803f193e217c41688b9004e016481a402787d60f9c8fa802708c60fe427e8507080e41b20e3c0230856000a003c01d002a04ec046835307d2459c0e38006801310ac00183e70012008a02cc46f120d002e2158009886e47e2003c3e9238d000e2958023004e0f6c1f2801507ce0fa41f591d923b64774868805909fa088400184cf09aa135c0039033006e027400592a90012217c221882d088d002e09d860307ca1864309861d23ce47948f4831d1dc20c7c8c3829d17e61d1c8cc910906960cb44db4009806e086c2b292a90822533a003c059044214ac27e840e8007088429583e521a2016427e8027081a0f9401190d1000e479c110852b00b20f6c1f391d907d2476c1f591dd000619ac27e80270016027420540038cd61864004800309b24aa41208857081249742284007844214ac1f290d100b213f41f591dd07d2476c1f391d9004e005414f8279081e40cc01b843f0bbe178c2f392a910ae217c92d88d1105a1384003841b0882111e95d80c0887f0f94868852b00b213f4110840f206600dc14f821b07d647741f491db07ce476401183db0016046c26c9187063a47a430e92a910ae497447e840908a1103e013840684f314ac110829f07ca434402c84fd07d647741f491db07ce4764011802707b6103c26982790016103601b840ba066101e0dc95f484f30f941f491db07b6177c339856504f108862958059188e0f94206822123cd002e10d843f0816101c005880911ae215c223443f8436114421f88c9118a103c43088d5088f37bc270429f87ca0fa414f91da887f002c4648450881b016462383e521a25b9c27e83e923b6180c2f886192552216c963840d0e1e1e04347440d80460f941f491db07d6477486880592dce311c1ed8bf3081a09043639187063620c429691b8881b0f941f391d90276102420686350c62) (q (ReplayFast.packedGroup 6 0x15bc0f181eb09123b9c4e044898faa1f34b6b4429891215c4214457b86ae32d22b8c56f03c607ac4e981be885310a42e285c70ae2363c6cb857b1b01274e2b787d50f9a171c2e581490f5a3b4422c8f251e2a3d5c7208f428ae3274c2c385711b25274e6c285751afd270621485c50b8e26fc6cb8d8f0b062eea4dfc9bd177e15d45dc49bd8aee163c6c944898852171c4de846588ca1624b0e4465977215c45da442988ca3d0c758848880a7014c02a84288913171c2e592b51eee122471449bd8b8a171c4de8bcb177615e45ea49bd8b8a171c79182cd1b0115761de85c50ffa1dcc1f545338aba14ca4ddc2031e0526e62ce93848d471f643e586a70d4626de4d8875887930d8c32883c8936b2e2c5ca49b3922e25f22ffc3a3115d112e1b585ff2bba0d343e3844a93631c0c3798608935f044c28384dc935b187c01f8505138126ae744831693531a7cb7f49a78e461d624d2c7f32bb526662c18998898b2004844406980d213120e4c18d0391268e47481bc933f03ac014499d92fe0ab4702860893375634989499982f24d7c6fe948092cf06ac93094ea892319e4314863b24a600340078425084e117c248896712d21f8c32e87fb0975265e23c808280db17ec31e863b00da00a24c9c7710f51263e3ec87cb0ead26362cd85d903ba52124c5c63d0446188c3a6927d2f1a1a0c30443eb8c7e5dba1cfc39f07d5000e00195c89313000c584498380062e2237dc0030df525fe00196f892fb000ca38497b800652f215fc003057d25e60018a0091a7000c46942d380060b4a1efc00307bd105e00184168d97000c365496980063cca4b3c0031c1d062e001818a8f0b000c3c2495f80065d924adc0032e712566001978692ab000cbc4495380064f3a4a8c00323ad242600189088627000c189494d800655b24a5c0032d59250e00194049283000ca3c493d8006531a49cc00316b924960019210923f000ca6448bd800622f248bc00325f123a6001944291b3000c9e448d780064a323d8c0030f61235600189409193000c96948c580064b0a461c0032565225600192a4910b000c93148838006493243ec003249521b6001924e90b7000c9214029800600a2304c0030c110ce645388a31112224419c48558d723dda05ad53901692136486928125cd210e361947e903f089c111836f003920661ee83f500724e1a40bc1110d8605fa11ac2352a751f0e180837e889307fc22443d58bde0f5230bc7ed16a9002630b80088f830e9c4f447b780fe2ac23d9c03f1bd91e6605496c08f2f200c5e847938daa24923becde113f11d6e01b88e88e7f081cbbe473982b61e4a38ec71f2ee9115e35184568dd3000c161800726a1015e2df80568d8f0d7caab468f876e55922d5c35b2b81137e1d2966488931fac5be43d58bee598a1c3c7eb1d410dce0fc939886e31fccad6433386ca55aa166c5932e610b2e0fc92e8858f19049b2417d82fa328a162c71f2bfd05ae1ab94d880370b1400d816b058e256c25e938d12cd0b1e00d816b099213049c689fa858b0f5400d421781c6497a0ebc37b064506761af85e311e9006e26f801b286605aa045c5f30bf61982010c7fd27f9006e010873f0036089c112816b26761a3c2248227044a05ac99d801b0d1e0e84363401b8036022c0ce84bd1365067604586e90116067426f80ef097a272438e895a833b06743ad82ed000d067639c808b033a0b1400382cb059a16f41dc83850fea0cca0cec20b041207fc4bd871d1295022e00d8739044e08940b5933b000e0ee411189bf131626e40bb82c509be1c744e981fd0fee1a7c17681cb21ea0b2c199401b8e72089c112816b2676001c00d808b13a626fc4c5869f05da1fdc0ce88ad2c4e27ec11382230602285c2e0822502d64cec4df80070772582c2b785930b02283c50d8771103e287c38a87c5070e0b12045c08b0e721ba41c282c481171ce4003822301160b1c16590f481171ba400d808b0f2e11243fc8dc7016e075a045c01b0e72022c1058007044e1a7c17685ab070e44a2045c97b0b1a272200dc01b00260dc41b9871d01161f0c10b8997099225322d5c5bd000e0ee411382230ff24e2c45588a303b216ac47f473982d61ce4a0a84de8e7f1e5c4e947398e72001c112877d13a6262c1d0873e8efb1ce43be8797897a27223bec77d074211223bec007044a1cfe176911c8e73089c112816b267626fc374c227044a05ac99d86c7897a26f2162c007044e088c112912322520b1488045ab8e22594a224c4bd13050dce113822306e50dc6113822306e21ce21b9c373003909ae1359090842f088c1374007800e445c10b4333870e0cc41999308842f085c00384490d8e16ac4b346c7842e001c22484c9096a281a347c98b074226fa2d5c4b112bd0f26b8689170791112607686ab0f6d0e7e224921e842f001c88b86d709be1f2c9be85ab02d718047dd4007800e1b1c00386891336085c0b5899d0fee089c0fe817707420c9c191813106a60f2c45588490d1d0b963b887aa800f26bc0b5899d000e25e41d381fd042e089c17291811156212419381310dd2266c1cf89a90b0604ea374c16b133a0e9c0fe81770d1f068405b8dc685cb05ac4ce822704460d4c4b4836506ae1a3c4d64007842e089c00383530645001e4d7800713361da40b5899d0746085c3fb82270f32) (ReplayFast.packedGroup 6 0xd3c31c865c882b21bc3ea40fb8c3a54f204ec0fb0bbe027207dc0fb006e20a4442409d81f6027420a8884917b21b42a34885806e241a413d139217a097488145d19baa1744413486f85e23492434c4ad178904e601a81391c4106260c48861830a00a242ac43904e6265a426c35706ca32da41bd02308d2454a419d2950c524f3240cd33722da118c8ae415b82b604ba407c375289d1f8e74486d8811f3aa404747d58faa29546108ea916951f5626184ad14b63aa461c47b1876e054c79a444b860e112a158c2b103124fba3c1c6212c011bae2cd94850f921762369c06700c6064a07cc03308f603e2368c1ad03251ade35b86d120f6142c83046d189fe140483546b798ae421a357c6f9130519b63f8959724e62c92335c0af0325179e1b6894a8bcb235452545cb85b25a9a2e4c7d90c86171e10b842480d35d643874005800a01a22e2c00513150fae00283ea8b7700144d14491800a12422d9c005165116be0028ba48aa300145244489800a5e4a230c0052ed91136002966c8853001436843f5800a5e321f9c005244d0fc6002974087bb0014a8d435d800a1b4a198c00529490c1600288bc824f00140934303800a23a2141c005281908e6002930c846f001498e421f800a1ec210ec005259d07d600288c883e7001493e41eb800a221208ec0050239065600287e2832700140fa411186a60a0ca989340818304d4ad3405783fa0e8491e934480a725643ac400997ae26fa002ce7b0912187c002847b007216bc1f84005801238a427e800503d63dac2e285c725623932004ce2900123dc473d8489086e26b4290825b1d2e014c0208f288013122402985cb2a9a00242158f2c801339eca148488800b12240048507000a27d44098e7a800b00147be80090226122428385af007a07ac7b5805708f2118c7a78f1913de064441993bc80af3d0c24480090a0e00f42d783f31162043492d92d50c46172c029954d03e63cb47c68e970446154431e85a506563afc1818edb0d9e262442a400993e600162448009000a11e423189f500ae26d2004c4890c3616bc01e851107ee22dc48688bb106e1b744ee4005800a122430d85af007a14441fb88bb10c222c400480570cd2398202bc4890c3616bc01e851107ee22dc48688bb106e22c408692d50c960fd4029806f0b8a17242e386c310de04441ae9325101e0c148df86eb076e37a40fc87e700ae49e42248db48013497492d85cb00a64b54aa685af0b92171c11382f91d961f5479384590c4226d40ca8f8d0b663a4c33d85510c7a0c2c30440058912186c2d7803d0a220fdc458925d0b96014c96a954d0b92171c00480c1000a087c3368193032a3c8470b41958b92171c4da952d085212344ed41938912186c2d7803d0a220fdc45b890d1162043496a864b07ea0f74361886f02224c948df86eb11fa1f9c11c926e800b0024244861b0b5e00f428883f7116e243445d8837116204340f580050d8621bc088880f060a1bac0fc8666800b0304244861b0b5e00f428883f7116e2434458925d24b6172c02992d52a9a16cc23089b50cd6064c37585e51e5a123422680050831064e10e80c18912186c2d7803d0a220fdc45b890d117620dc45888d125aa192c1fa805300de044c360928f26722ff442689af237e07e43c19278801303040048193046e1e0c0ca821c846f122430d85af007a14441fb88b7121a1bac2f392c8843b1e244f44193843a122430d85af007a14441fb88b7121a22ec41b88b1021a0fd42dd86c310de0444992880f06620c1437581f9076e08dc0c993e9103238cc44c41958912186c2d7803d0a220fdc45d88371162234445b92d50c960fd4029806f02261b049478bfd135e46fc426819524f1002606084890c3616bc01e851107ee22dc48688bb106e22c408686dd0b96014c96a954d13ba3cb400489eb0aa20caca6f89b508c216ce4f28ea28183122430d85af007a14441fb88bb105e22c4086925b24b21b742e5805325aa553409883ed03d63dac2e285c90b76171c336809b10d2547c96483b50ed21abc35b80c1017a0b0c06b8781032206540c984c9096a16942d98d9f28ce3cb429894df1cfa3be474649f5891211ec23c8eb11e4238c24f9c1eb1ed63df47678f5693df122423184790b8e172c74384591ce127ae74884611d150fd61fa8e7a8b5f122402985c90b9616ba1fac48900a617242e583f50b5f10ac7538f2c87eb1224011885f1172187c01e92d707ea020c2d78e3108c63c847a745af8b96171c0f58f6b08b21224290808309fa144423185af1ea127762448511007a04c41f681eb1ed617142e384cd251e4ce42988f86935b122413185208b4b017c14593ac89133c5402980452f223c5402995191ee21acc7bb41e38bee17bc33041058d8226b2029c5c50b9648bc73d8dfb13ba014c7b885a51e5a07cc0f1810524aa3c544f585c70b964ad42448d3c93d7171c2e58463263d014e2e285cb00a609ec30996bf01de48ba4eecdfb0b92172c4ee8edf1ee127762d289dd1e5927a677e8ef91d99279e018940893cb3be474d49e3851239624eec4331bf5276e7658f2693a718f433045a58b92172c0e840f981f216924e0c61d291d26d62e485c71daa3b2c79e47d58b92171c7718ecb1ec51f36327865316e115c64da8bb0891312347a144299daa123476941eb8852)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16e42da855b0a61380639b80dd2a89254eb0b89529bff495414c4dfba27e11e48984dab88e636aa585c62b29cd28565858a149bf337945ed8591179515ee2bd8b3e9bef0d5c65d4df383ea1beca7642af855e0aea6f7d0bb225e09cc7e94deda32611e48c6431580360c541ce4dbd8252064a132cdbd1739097e03f825f04ca396a12ec25d00fd37ae5b48c25074e30326f4cd4f1a01379e2c78d489b7b51ec6de4c0b9816379a5a0d3210bee555479480431681302ead883a70742302a6f3cb73208e2d9a44fc89d08c6227a6f2c5930b2e36c26f0c18511b1377e18683969bbb07f46e94ddb9b2e2eecb198d809ba71fb47ae4dcfa38e474423691b89b9b1fcc02b41a99ada35145d6958b1a1652042cb942b035103d68e790c51fc203d48e14dcb8fda3bec49b447f88fe40e423d91e29b931ebc4c985b0862b0ab418a839a9b8f006c0ea4b0396063ada6e2c86d0a9117fe59a8b0f0bfe2c6a670c3a119c137061028b1c9b7f02bc1594dbd99962e5c1d28d1c94eb47b453a91df0d6d36ee2e694af0cae161c2c48bbe9b7353dc1934db78b1616345d0495b92b655126dac097043936be0ba8b4a9b5b0be45734daba33e466485e842b0105341e68381f68b4b16940fb84da96472c8c0ca4da9846601fc02f943d0da511261d284489b4f2564bbb4d8b92b24e8a5e2c95917a21e6c0ca425d9d5a0974731445b8f921f3c5e240b18162116a065cd8b2271031606280cb005136967fe8fee9917322c7dc825d1f65330666091649b47431440991b89b43428c40991429b3f455c40990ac9b370a0413a8fb09b2711fc8ba4d91804e209a6c7c01b13613636a2390ad2852455a6c5cfd904e642f26c4d3d9226135fe0fe83ce9afb15bc4e64d79812e07ca6bbc1f9279535ce09f8d67828a00a26b2cfe1087a473a6b1c0432aaa05326b0c27704be3eda11bc07f046d09061f082408ce719cc58d83631665357e30e96be875f44748a190f5228a0ebc8a34d55a18e3f8c13d91d48ae7162c2b94c3b89ee2b3a5b7c74916dd14ce2999510949329240c94c37831639aa5a0c37f168123964728c37202d30561939361062d2fee2c78ba697e343ec890916922b20ebc8b14b6f8b6626c2579caf3182a0d5c5fd458588ca363c6c0857d177511962c28464822304445f8435586ca0d522b9c59716dd002e005857323b1122624494bb0c111cae3958648986f239480c49a595de304461d89a5186d0cce0aa8332968f2d1c6074d4f98d6306c1738ca49a6f006c37d87a89a6734cc21e8439233534ce7ea84371fb534c6441837e9a5f17ac2fb870e9a4f444c886455f8156157c22d467386ce0d8468643af88c6028e33980a3091a0ebc7c646a1981e30bc61386a117cd349638282fe9a47264c2dc4d218602341ea75947299ff094c76e825099fb42b47e4917701ea458211acca5183635146a38c6b046a2c9a581c9a126551a2e3458b3316060d6458d4cfba2ee33e621b915699ef428c779914299eb0c3442d4cd5872615421aec35d064532b637d80c28a570024295468b8d160d5c1b28cac906f20dc23d84632049330e49c953e9947549c426937116392136426952299430404632488b82a6222ca604c9f95f60d4262bcc57051d322e1398267212531ce04b81948e871fbc3a14c6581fe047442d461b8c36187c7c290f098af18f41f9442987ea10a42984c4790024e1261cc7d90f961d6260cc9790476049a5fec72f0bcd1dde3bb877b11a52fce31d94ba97b3050c0144bd795d630845b4940b183d2f464ac8754978b0104055841710da049c2a44ba58e4209625bec09716f9292600b8a4897172304736410383c207c40814b898da609420dec20d03792df657d81948eaf0dbc4d8875696e30f0416f82e100c62a425aec06304ad06fe00b81be96ab401c8f3843b24312d2e3fd83f09447288c1ab8a4e952308dc12b4a7d84320dfc1a081928a1b143435b4a758d6e14448f64a2994520d5c53a4a31952228c41ab8a7c96531f44aea8b258cee1ddc30441bf801a06fa591ca370e56182250acca1142a34da58fcc991a1a52fc58d4b1792d258ea584c127261d2136426835f193510d621a90671f4210bc8374435886a10ec2168f9a886b3e6421a905c95f71cb4394860895f30b0c00386a90d4a0b4c06146818d020652570c9b106492b1e51b932a95631d243a7819494bb3ec4873843b21a1296633d86089493007c0b24a1f823a0c9250dd0d1208a14348724a199caa285e50b8fdf08563f7250bc433087246d250ac35f164526de3ec87cb0d4a26da509c1e103e2042a507c10b03e25c7a46ed1c511b928364ac875694130f441e98a0783be4fc2502d267206128064f987d115bd27f6392875693f7006c0f381df12aa06ea4fcd18f1fc205a482c49f5846601fc0c9888307e527ce37f89ef8ff61ea20dfc01912bd06de0f381df037d06c60db81b1032527ae1fa835d064d27a6021832890430f0416c863d10410c5618a8608904319740fac95903e91ffe3ff882093cb0a1c9d749dd842604224edc36d2a2d26fe9e98940936b317457d836518e526be2318082935b08dc12c49a3824200a24cbd0af102645624c5c05b2b79252e1de830d089a00a2483ca79154e0d6454648fd8162064a474c18b0ad123260ba81f490df07840f8810890535dec33245df887e) (ReplayFast.packedGroup 6 0x153eba580931cee1a444d24303812654e4437866508f60f8caaa95672e96000400581d50a9e0dac3038213282a176ca6e8303134a0c9c2b082f918462bac5b48c2518422f1c5fa454f8cca002cb8e80e1152a153c4f04e818ff628324c7c675131d39ee60886211ce2292a73bcc8d0f4233dc73b4e7986323cbc73582b69cef4b641bf498f932205d4646898e9ceb1fec3d5447b88f60002001d2671d5252743e980029ce31bfc3fd805295bf256456f4e6b958622da342c6850566255c71a4e678e3a25fa713c69317892f0e5e1949c96ef1a4457d8da096c32ddc1788b609b4305d42d74cf7877e189c4d287a10f362bec0ba819496af58fc193946b16ad0e461c882fd85fa0c5a53fc2a914fd3356392891e982317d42f6866097f3559c794895295df5bdc60d4a71a3ca41fc288921a8b0f16242c38bb0930f261cb5a4989aace55544af971c917706046df48b79c6a255c75b400180020b02442c7d30db6250a434c7e713110d46abc8d44846b13fc9064001846a0d4426880012e96024c15b867b007222cc1d88991131e1aa44d84039aaaa559c0498f2900860c8419486f3007120be5778bf906ae30421a8c2351b120d42356c58f15b50d4611a837900025554ab3835100861ab4310964312be22ca356c35101263cbc11a86ad00011d6e60d82f11a011ab61bc88b301860ec21cac3a705da2fba1a8c23506de5554ab38327022a0adc1a886210ea6590c66a821c86a30c9c15b823506f20004aaa974b06a20a944594351856e19ec1b783170bde2e3c34a40918d5a53749e08550800300046c4823480730adc356803929ba4f0418b4039856e0c1c7138736800308d400084d10072010c1a88f290122017421f806110ce29c21a8d51902ad00e61948001846a362401c80010c521002000c0391cd6024caaa95672e9608d400086210cc21d4cb2183b1022a0adc39b83dd07260e541938d63041a0c0a0cccc1318860e9c5b64001aace08d404995551cd60454ba580c307621cdc000820d26c206041814001846a024c73580391fda03bc3998d63288e33dc0008351204641240cc8b6c80735cf401c43f99cce21a45d6403989fa024c0779567046a1ccc7f68da10002457c85290230eb600dc42f8843105a44ac44283191c66454a000c813202642d401c83f9117622dc417890d000253940cc909f063241025c7c2b70cf62e3a735c23506de024caaa8f2f264253742fb864127820c5c6c483269cc70e9c6644e618cf6323272ecd8109922ab272cd17b22ae142c8ba4e5785e2346271fd1b927b243126c5c1752e012f163fd8bc4825b089409694f7055600a26c4c6ff13492f3e33d8a4a971f1a4c6c54b6f971e2f3c1d18b9894e348e46c4450d8e9e2dba1a8ce3f22b508d61a88093046a51f2216d21323c610b48fb423586a20dac28683e3046915968f193d921c908d61a880930c0e4b643e585db1d52159491592ff0ca208d2286c35101264b643e386070426006ca9c810901ba1cdc1cd831b06320c3449c80450a19282e5388a0a97bf0bbc5ef4a7385d20bcc5394a7185d20bcc5384e539286127a728c91705c5393e8518083228539363b987369c97306c3288d469c932b449c781750d29220eaaa88831e525d7c4af46738ce65caa723d48712792dde5b082e916ed39160fc81350b2a137a721c6511779385e85193d92285028e70b93d922a2454c87b80a3223d38fe87b82632149389e1278e3e99f316bc24b43518cca5cf41a84a7f849e18221a8c3512bda42f489c91992ba60f8c5bf808286a31994b9e809306a22a5407088b322ee455c21b8e26934b323433d82b68d4317f453f435186fe0efc1a9801b06a2189c15b867b15f619ec14d8627191a1e843cd86f7032a05d449286ad1286134c3a286a08fbf302c3ef89a486a3006c1a8869106fe1a4c57d83bf012605d42d794e719f139069888651122533e667c88b301c20b8c797963e99f345ec8ba91570a16367a1a8c01b06fe0adc67c88b3054e390402183191a625554797895f0fb20d42720d63f0e8a51ac97f4cf9856e19ec34a862922ee33e415b8e270cf657ca71fc2d712f933deb928cf6987713f461d4749a1ce50a48f242d38e9216cc16949e78a620c9c09689ab09f50276234809c81f310e407c40c183f203024dec27b13cd26261b295da87930bc41e440b581ba02d24c1c01b131125f600d89828f0b006c3c245e58cee17924bdc58d137910463f984108bf31a242fc46d78dae25f2492c01b12f50afe2f682be87ab17f41ea48d78036249212fc01b11ad097612f825c856307fc97540e581ca0ac24dcc7fd137138f601f93bc9c77006c3044237846608da0e3c1fb038d106e0fc841a904707e44114e338cf22872718c3a520e90c4e1138312923f585c48f4e2da332118c8d145739b7615cc625447ba2ae11ec8134de59bca16445ed4e299b7637945e54d899b124282713d0ad27b2455a712c47908c6469a710c029062b061418a4e1f8d0a30dc0014e1ba3c647a428790629c2f429c854908b014642626d5cdab08c611dc8ff4daba3ce11f48f14827904e36aa708d5e12aaa063c11c4d399a7234642c88d289c1f34742c78b969c1b0d34b0b88829c0f573c802454f91ca20dc2a7827523c91436a238d9e8a07140c28691e084e309c47e44c419882304c1b28af09c07)) (q (ReplayFast.packedGroup 6 0xeac218426980020104af08093004e040411c81ad1ac61c1461c89888353009c000809302025784020806101fe3ca4ab3831909d609a43a9841524d648ac0008093020213ac134875324d6559c0208f2901fe578403080270632045485f841518224a5c11c81ad06a604c405b806f13125c743ad899102ea36246d581a90ade1fd438e85fe84d3024c00081152bc2009c08084eb217e09a2275c0012bc20184332826d0bb6002c00080410cca0454794975284db024c33280270002578408a810104d308e40d68061001613aa08ac0270002024c08095e1047206b46b184fd00ba01040308f292aaa04541368733217e43f4382843f04d2078c4339239226242848799133228238f401f88b125f6496c3608f8d226e44d42b184fa84d3275491c826884db0454013800101260404af08239035a358c27e804100c23ca433289d504d251f4339426984da44c208ac093022a0eac00095e10082024c013811500c2040411c81ad217e0c641a980ff1e52559c1348c110e96219c3ef8415252e138440c8da10ae5105624d89751cd60ae2134c0012bc201040308278822b0004af0804100c23ca433289d5022a176c72541158126009c00095e1020208e40d68d6306fe153c13440278ab600040498101022a009c85f80012bc20184a8c809307564cf407780410186023c20a455b812604541d580012bc2018401395190abd009e08a80930756009a275c09300020104794875b2e3a55246c485f1056a227c60192308863220c91584b7293a13aa013c093022a21ac00095e100c201740208f292e96257c2188829087e156c01384c315e5156e73d88268863257c0498115086221ac0f180012bc2018402e90fd020208e407f95550ea2156c5848acf217e0004af08061130e5274915455b8a6a156c298495f822a10c443580012bc2017404980411e52257c414843f13121d6c91c899108e5257e04981150002040485f8115086221ac3a887530126078c00095e100c2017487e80cf020208e40208f292ace5d2cb8e89891b1217c435487d31c221b2c70185352b3d21ae00095e100c2002c00080411e5236f2218c43102291f7e6808ba31a8a0d44ad98ea902ea3522218c0012bc2018404980ff00823ca4ba5843103c61f7c31187511ca6364497f47df8002578403088671b19157e02082799e5210c208ac11504f2176c00092952bc201840208f290cca5ac42184279822a176c00095e100c219940208f29001636f2134c0012bc2018433289d500823ca47254115800209a494a82790229153e00095e100ba024c08080411e52559c93585d50f92166c5718e1084f31994b584269822a09a404980010cca578403080411e52153c00595490ce61d6c15a847284d304541bf83530126000406786652bc201840208f2900de153c0059473293a06fcaa48d890be21d6c0ba82b504d21f7a08ac0930002033caf0805d00c204040208f292ace09e49ee933d0abe49ac2ea87c90b36384457181148abf1994218d17722c21d1421889e084f3024c00086650202578411c806100823ca4aaa956713aa19cc734926b0baa1f243e5808f12be157c435913117f209e46f4486b800257840308041012604047948e6924d61f2433289d506fe21ac18d8d8c9cd319944ea8e4b8cca36f63a289e0973b12f45ce4d89800201041529366913b1fbc786426984d2119c44e4cf7829a333e04b811c984b0efc092947497eb0474092832097af0ba45bd4bc5824a00a25c7c125064d028e27080a296c345e423c9156824b04946de426d84da29d629090a08d6f1c2c194450f95f20ec2281ca750d6e143c2814931900224c20dec1830b4606f25afc2750a412d5e72586530c9e30c22adc55b09f52d068518521228519063208bc492eb18844c896011d511bf64ba85348d031bf4646467d8cfa1a02594c9e1098630ba568c4ef0759263e2618d3e910722cca4e8351a4560d4238ec171040a39a22b0cea729fe1a9c10b454f80165c72293cfc3056d13d638e89171789122634f8fa488f70484b57442d89ea2b3a1cac49b093252740ef81ed199d0c0e1df87250b650b4e3a782d2822b0dfc194400180020b02048d397091100e69d3923b29e10006b9e82c10002024c048847b00720f8cba5898f022a39ec29381571cce269201cc2c1012603840488001131e00e417140918582024c000947d0cca11ec1f1956701225c7408a87370bd225145bf411580025d2c0498f29275e537402185f519ee0ca2048c0012aaa559cba5809315a202441d8954902ea362c1528c8d0bde0c8c19483170086220a048c2b71e52010c0498ad1000251f4ba582a5065233dc5a0400185820c0c1b795672e96024c6c4800102ea1fec0488b8f022a1cdc3b9821c81235554ab380930782257c1d8938f00860244193400180020c0c1bc836f08f6559cba580930a9e0854b7988011c7210b4a6e971d0ae6158415b87370cf61a542f5837916520b545af96d5072a2d822b9cc11149510b66c4836f0859153e000830306f211ec2a7971d096e13aa2a7c3031b120dbc049842d95a2038434a8a4b0bd64c8406182e28607199423d83e32aaa559c0498001060619e471c96f30a9e0dac3038213282a5374a7a8c8d1cf217bc60a87451c6625dc5eb85730859153eab383031c720dfc2a78e7916ad2bae2cb87691bb9) (q (ReplayFast.packedGroup 6 0x29605280a7852609bc25f40a5856e011c00d8579043e08bc0a6821f27860294053852d045e49dc119807f0632011c3498a7d089a0db40b28b9d13b6126c9174b9da786029493b81d12bf2235a132cb9d04c93ad606480d10051399e8ab85212159009e119807f0686009cb1f4e1d999e57d264fc3191b4e34c464f837e9c331e6c3d086f71d19087e119807f043d276e4ed81aa8c83295417a8c0c8af308cc03f86910d26190473344659cda4a2ca8b426988ca15e41344e0fa14645347e291451c32015470e4db7a6f248ba605cdb71c1d03ae24d849901d64002520cc0b01760bcc5204eb3a6f253ac12f904f05b91b6e4bf88950db53ac612182929d5b4c5c0cd8d93174516b62d681c29d4f09bc14989e08377079c0ef81ba9d4b08cc03f4d8da62e3632661c141028e330a751c73504a9398e39a83f299c31ba41704b5b9fd6409c5ad9156908714d418c8be28ae315c46708e6307020e942b846c39f5a433485b86c310853a86a14827b1fb9378e864942923791e0e3c1948290873fd486091851bc6210a74fc1ab04a25c8403184a09d3740546f190152852470442191849d2f0bac29a49038d3e240a4cfc17d1829039e073899e9d27018c24f4e91a8ca48b2220c7cb08810f5618c83d49d1f04942a8489d9a8e2a745938d4116ae2272395c41d0e553a3611b897e9d17438c28290ea836b06d40d781929d0b3a1460d4e879aae3522742c4c114a939ee31c85ae9cf3131c55648e59a7e130455041a991ca14840d44b77877e1a4c5bb4e7789d60c9a3f1c3270fc62b3a72ec46b1cb939ae6ac84c9154138a671491cc9cd3006c3498e4b912a1eaa5f6c4fb17d9184e43a861d0c2647c26abc4c1155135566a38b271a0259646a44be387320e5c3e38be297db2fb46ae8ba70b06355a5f6cd55218e14848dd4235846a2fb208ace691c5204547254e69a39a04549094e4ba436142c8f24ce199c2343a6f4c5910b262ec22c2ce7511aa4e8a11ac2350a1637a211ac23523d109a623282690b0938f65958c1f00ea2a82714d1d30a1646e2713cd2917960e9c6d846d59d121b641cc83970daa56322bcc5850af2164c5ea4e25897a30a232bce290cad22fe00688be8a070c643f185029c23002cbab4015a1c6427486e80152171380e3e887d90fba2c8a6f4c50123b91f8e3f194f699d334646748bba92d325a42b64b919b762e446cb4ddd8c224f0a6e6c8950f5121ae6528d0106b2351a335cd011a8e2e8c6e68cd688a302b43354283850621aa223ca9d164e34046a182011d0508b6116902a8887114422184469bb732f41ab8d2a9b7b0d7c1b28c9c9ac33f646b09198937b18bc4de457b8af6346269dca5f14a60e8c5284a239446294a0b0c1611a7536ae7cf85112011364604190129b1302cc7354d6383724f0a6b0c42f233d23ae38b88ea9a7703aca894cf394a628ec1d38a5e99db5a3c6854cd3954e0d945164451a33611447ea4c6388f24852563c4e929f91c1ea978ac6841308240ff8a208deb49dc12a45418dea1c1c304453f8a62150429f4c418b4e2732226c219089a034a610c67f057130765938ca51a0205ac6a34a7594ea44c25dacbb51a260e846714bf998825cd429483671a552f768e991b90a0a47225ecc3ff06512e7e191920306512dbe9aa914896134954160421f827e087a0e8c0472a06034c0a0893c80cb01940e84af39c4a465c8ce473d8e7a4662532c62907fd063e00c818e8a4718ac29193ea9313295425a8c1c92eb0854b894421a9d610824afce6d0bd109f6290918c84ef089433f89b084e35e3c13540cb819609c4065827d04ed22c61ee860884d709acb8a489f95f60d3a210c1f7084252cc321834e897f306c52a84bf1841220e4419005086e3fba441c43d08724792435d4010c1114fe29885350a7e2e4a0c7c017031e1b4a434d62f26151a0e3d181948cbf188c32f467f8cfe1a0c0f946ed93e61f4463146e7823a57d22f0c6ed0bc21b9a433c2032b3521860a58bd884ef3f2413b90ac84d7358413545638da64eb2291c52307f509c61388fb084d709ac7d844958cfa11742b1849503251f7e4a1849889d715445328316822b302c2758651022a334c1d28d3a8e9f24644308396889f1bfc22742638e9e0fd413147d58d1a311238ecd491a8e2c9c6808d4110d217fe6a48d01074e2e8a2f8d1eb102643b22afcced1a3a0e845df455b9a8a3d9468042cd859a2dbc69683a519990f266a58d5b183e341434e83c88a9f0e9c6ee452b8a56159227dcd051aba0e9c5d344eb981619445ee44318df21c3448b44159bb62cfa166cb6f074e0e846794279951e12d4688426d8b66292a134c2cd179502c60c580b084c71dfc558425d8d22389a11cd18723ba476c00a9126835346dc234902c822b2f745cf4093861638aa013cc8d100e16ca000c027078200041dd808f916612e4b8e4001800257840308041004e1f8404783bf0776024c12e8ead247212b44174093804e396c00095e100c23ad4049807f0fc20efc1dd80ef06fe1ccc08a951907563b1413187d4822b396c05b8f11014208ec215803f1d560c7c76486c325f65b7c2828ec1286a3ae2013c001004e0454a8c92952d61009e00081152bc201040498027020208e40d68d630a4a125c030951904f1045604981a928fa06a408a800101265784030826d04d2) (ReplayFast.packedGroup 6 0x20045e8411586a60a6c36a971d03561cd41298ff904aa0cf4a39889d002e1a1441b40a5856a0054119807f09ea009c1b680a5042a399473140a5804e13d400a82b504b619ec98b80a5022a08440e093051b7d045672c8b4109f615c429a82ab063217fc3428e7e814b0db415a8015046601fc27a8027014a08440be87350d420fcc0d78c14814b15bc98b836d04b619ec34387351d0e096400b82b3014a0c6451b9447143a2d04053c8370bfd02963428957106e17fc2234015814a0054119807f09ea045415b93790c4e18040138e4906363c7432081b517c653c427080a6836b0c6c2268c8d0b5249942b89148822b029427a8e60814b009c0528dd9014a005401384f50c021a1c1bf833d049a58fc0da9379056e0fdc10f81150ae2378c1e490c50e4e3a840638988836b0a9c1fc87271c52378c6ad8651183d029600a8027046601fc27a8601014a1ccc400836f2d8a1d54061823715221c7c5b89561002e006403182b5054a15444c1832709461f6c27e859b0ae238d474d86c31835029600a84f50c020dfc19e824d2c7e02949bc82b729d6087c023874f0ae206d427e82391bc63a8486241b58cde4f0c07780f4814b009c27a801506fe0d04b1f833d046601fc15a82a505ae06d42b880a51a425bcc3209148814b39b45b780f4802b091c12d84f50c02009c05284fd03a21be418d86af05d6077c16b85d50a3200520e8c2470486091412d8601004e143415a937929d6074429a88612482174a0e8c50d056a4de478e8601004e1a8411c853113ce0c9c27394f711b24fcc0e895e924d508e615a93791e3a08e2052c37b04860914119807f06a60a0c22680a4850734145958d5b194e05aca6084fb110e0f94451873f154102961418e2907f2029415b821f0fc50fe615a82a505b20fe42b842838d420a0c15b87e3043e57d4968822e85070ad433d82a5054e0a0c2b78571288204c433591b923a65b54282951d23910a0e10882828a0345548af850122b10fde9f994230bb10a0e15b899f02fa0a9c6b3423989fa0c6428d8015802a148411c91b8802b005486241d18a1a13f416181d105c224f4298832703ce00aca7b82830c162c0c1fb90d123d2449c47791da87ef14841fb90dd2aa64272581d0450a42418a286c50d056d2bd693392e28bf317e49fc46418c820bcc1788a8c8af34de471a8bd289eb009c27a857928661b6e1378e848af3006c013938d09ea1ff411985791c32367403f837f06860cf436d971d15ea16bc5bb900124ee2d6a57ad3851cb2239236dcd9d003638643fe86910d26093c44a8e690db62df42ce8b772ae21aac70894731c4629c435d944695d3341417a8aa093572a74680948d18d513d627a802713560a4c6ce82b500364e343fe836d1c322ba4a1988e495d308cc03f87e3008e22fcb6d89ad0f3e08d253ec5d30f4e28de98b944711c926ae27a8107262e2d6a27ac027271a1ff4348869306a60f0400d84f50526090c1238e1912fe39a42b7859d112a595c2d389ab056a39249bc822f2bea1f8cbab49ab87820adc16c8a3713d6522409881070cd63fac2538a9e806700cc01e8f968d87385427e89ab1bc61ccc75086c29357385439345b59cca330caa144ed856a041a013c027056a041c276452d844a091c16c81f489db009c15a829b06a613b42da86d50a5a09ba36acc0d14aa52345f245b589da009c15a82930a5b14b498b867b191a3a446c9883701661a14a8e8319266614c4735452da62e19ec15a86931d22364c41b879f0f4a4f8c11b8b0289db13b4296836f178648ba296c37b09db1b542768027054e0a9433d82b5044a1cd434a8c8d0b6a558470a82d905ae14b4393c3272d4a2182296c3c1064e39ac29681152d4a0fe2383c86113d51b56013829304860ad436a450d854e089428646d5852608cc5ad8feb154a2a9c516928514f116d61378ac30c8220dc60d44ed804e3a9c16c84ed004e0b5c34982251c3248bc930849f178638d4b4f92b70c8e0d0c58b8a7e89db1a4c01382a7044a0a4c123897f044a0a4c123889505ae0b642da8e391c6a127cb4f87070e4e13b43d296250a9116d6930922e87f30fe40e1427ba14a456c13d8fc68a5b06d42dc450d90c20134193812d0a6112fe11a8e5c894706d445f43f9827e051449e4165846601fc11282d7048a0a9c5e24027856e006c01380cf02ca284c1fc85b9089a0294214cd3f097a35621fcc0270d2605d47248ea713b60d4675482d39eb212f41a84165856e009c06781651d4e50f450984290d420b4c18d847b067a14d44d585b485a75a74350873500360c9c1cb862705a60bacb80821707f110a606780ef00360c640a1839711b215c407a806b1d4d059615b8027287a4c1c0ba870b0d221a4c509801b02ca2bd45748429064e2df423d831682cb369c0ba80cf019a031c0a188d92d3a0fe4754806b02c90fe67ac8cd906a2524c25196d307f10f5635087350c4e0bacb8084a082cb0a4c64f40a78ae2385a052ce29046a1b542b84027856e029c119807f003602940b28027089a58fc1ea444d8e6a143477a4027856e02940b286a10e6a029c119807f003636dc4ed8ff9004e48bc12c806700c649dc0d88e970935059639a80a7046601fc023821f24ee36dc226834104b1029605380a500363864b1f832702ca0f563f18e6a82cb2bd457483d51d19)))) (q (q (ReplayFast.packedGroup 6 0x38c10b842d022a14fc03396bb19f5045610a938108b62a52033c9770852019c6f48e1b022a286a216c00101120a1c18c8d89056e031c0808c6510da25e43ee8548884738bcb6d8dc487ef0054000837b002a0004143806101220db41bb929b2cf202340088043134a0fdc20b84fd1c66108c41b8d9e884713f498b92230952193c5d44417882e511c47284b91cf1105e17d9223189a108c53587e70dc2030453891e90ad640fa1fbcabf28d6413c13782a52c0907863288d5a812302440ba81e081230784a19809100160244b8380150d261a44048809709ea078400a8001050e0ec404380890d2248ac071821707c60adc05b80c70202105c60c86d487c7387c3b98eb68707025c1f541f19c9a1eaa0f0c01500020a1c048929b00361a4434994650ffa4e3414a81e124d6002c0ed81df00c2578c55f89a10e6d0786048801528ca1a4434981e1001502861bd8000812307c40ba801501220e0c9c68294812307c40ba80150d261a4405081f10f961f841c185db0036024494d854324d6117cb4a40918a86174c9358d9d08b21e9c0ee81df01220f8c57483f7011a0064251842c87ef0044021842c870707c40ba823883e307c4a19838287c7000412d959887074e342ed87fd002a0d4c1c1926b00024a6c14a81df056e0a1c1fb82e3053626aa1c1c641262e0a1ca1382e283e3028411c8383002a000412d81f119090e0ea0a801500020a1c1d8968103e33aa4914410d800e0bb44e14105803608bc20b40a1802a00041bd801507c6041400086d3002a02840ba850c81431b4c00a825b042a01840f88f111cb6008c42b801b10de3abc08680b7056a031c46c823b01423a6460c831f1d563ae4764838320511b4e2ed80150da61ff403097450d5602340218d9d14f91b4e00a86910d2607821fbc8371b26167440a41e18ffa174c93581e109e9041600a8001047205d411c80150112096c1f180610d221a4c3c086d3016e031c08080ff0036216c60c86db0f4e0fdc7648f111cb6041475c46d38d221a4c43784f51b26321227ac01b07ed0f8e00a86910d260f8c14386d30bb61b0c27a83b12d021434788886f1372544423186bb1e8d14363fe86910d26006c1fb938489eb1ff400d850d262e0fdc27a82e28da700541f182870d8608e41d894152d02022403086910d26006c36980b7018e236408080ff18321b6c04b83f68db7018436a85c91b8a158236ad511186e0252369c01b0d221a4c43783f708fd1b0e1f1974528d61d8a286c3bb07824c5a1fbc79f0f4a2c8c1f594fe802b00541fb878306f6005428683f68d5f0e841768c588d0b1ff49c2466b84de545a29ad3c1054a4fb228dc5c3296d14665398bef05de297a286c6210cba18eca4144f393b60a4a211cc692ce909be9bc826e87ef220c00a43e5ad3e03a4076842285ab0ad416a873684df3acca7585eb2ae5005613784f3002909be1f287fd002a18841fb8661132218e428c801507ca18841fb86650bb6190433087510c72264428686390ffa09bc2d785d284c342d487f82611f9914362868e588a334e14286c0970b5d140e3fe83c11ca216bc27ac1df0bb10fde00a83e50ffa18842e9926b0f3e07841fb43e5802a0f94279ca4b0ae60dec3de43f99b2e16046e143959d6e0e521f2c01507f20f941bc8664888f006c75b80b31c410fe600a862104720f941fc80cf2a8a040c91a879f0f4a111a1fcc3f909e6006c15a83e50472005433287510ea61d2c73a84411cd216143b882df0c765444b8e962d17e25b0c134850311b10fe627982b507ca08e400a879f0f4a19944c88b4b16e208741fc971d0efa300c8a4444787ba19821f2c23907ca13cc1fcc2b5287a4c1a1f2c23907f20f940678e0087f30054144825b04720fe4279801b088e59ec43c863b287a58b45098ea92d863c7446c938908c2140c27a44618c421e6c3d084608a074f1c29a44f584d247fc8f189af21c913ce0838238888f1d443a986591cd10fe600a82390c421e7c3d28a1307ef0dec23043c9a01214147ff426f9e221df42908e5a802b00542ed826e86270fcc14942eb8dd20b72141c24500510a0614082751f6509be00a823925b21f2ca0a8735020e0ad49c7837706d6094c753425586260aca11cce91098212f455241d1a4ce0ada0e0c4f3159d06d668782ed18e906be14082751f5d045683e95a1242d019e6aa8ba2804f0bd46894015802a13d40138115056a0a4c1378067042a033caa487352e3a306c6f584a7141e383a08ac10700cf019c00a86da814b0c644ab4067852600560528015022a019c119807f09ea1804013844d29521cd412a81af042a36a208ac067046601fc27a8601004e045410894a70899045605282b500ce005427a811501de323418d89db24ca15c407a41158e6a49dcac940a580ce13d44d24067804e019c10a8015022a13d439a936c80cf005408a8027014a13d40da82b7043e58fc03341b5856e06be39a86f4822b029400a84f5004e0adc08a80cf0e6a03bc12d836d13b6096402780f50ae23a240d78be31086140c5f641af8ae23a242db84fd0e9206bc8688fef0c265afa0d7c52111f23ec208ac0a5002a13d415b802706da019e39a86a104b20064031806724ee084410f83312c09029600a823300fe13d401382b5014a045410a8e650da63a8a08ac015014a0ad427a811482fb) (q (ReplayFast.packedGroup 6 0x2942395c47722b90826104889a835f06bc7f84483890611b483944e7803e139c6e24727848651aa38ecd91204513fe28584ff22e51c6604b89ea890b121439e4707a85e2b5237ad4f52b311b6e04b83f48dab165c26f46d3846e096218ac01f062a0aca1fccb1d05ea28ba004c3f900122eec5ed857f17a9074694b81d0890f121c5cf40ad856636fc0568a48882b195c6dd8d391bca1052365d1710a0a45fa337c66f1ac51b0e34881f4890b46ac8158485233114ae40f852a820b49dc08243f992f60fe21c8c2231c3102be05783908d4f0dbc66a46898036394231fc6a70e55168e2d18ac68c27057456842bf80360afa307c36d0001178e11389a28b8f089452c45ad8fd61c622c2c025183115b61af85e28ad71a2c58f454b84462082295c7250ead140e113894a89f7088c4fa40698c4601a227ac68913390f7e31383de89d71fec69b44bf87a62b141e8414786be2c820a0c147028200a2251c4c92ba10826102820885cb1ff42ce82e48937090c0fb4495a90e09343ec895288d74cd45ac442d8f92380a184c309061610b222fc111241e09aa226d0bb28524632216c693122e391a13ec27d217510a657d890885070a9c141441785ea2ad21fcd67307f10f56008804b2c090e6eb268b96822b04541cd8ba084bb18a41ff85ac83e3497c24d86a7084d030e55b82f51a39028e00a809306f6030c2b9874b0ea60dbc051862904ba0f5494a9253001e07c212ec79f0126030c1bd89911b69030e00d809329c2030c12e8219802a18a410c43d58c5211042c282df07f614bc1528db8875f491c5e98e9e81d749840d580ea85ab13344cc4093802a024c31483fb0f7a292c6ce81c281270054314809304331a5433d9295056d04562c085971a69024e08a837f0146006c00a86290d222bec94a92532b7258fc049800f12fe1cdc354946b0a0648ba08ac1150432005208ac11506da00543149253001e003494a80a3003659a412c85f50e6a0b540f887fd03850e6e2bf8b9a85ab08cc03f879f0f4a16bc11b89eb16461cc208ac015022a090c10c4115802a045410cd73d052504561228247002a18a40ed801b022a086402482392e02540ca5480d284731ff444a8ad28433076c00d80150c520f0415b867b054e0b6434a86090ffa1c1a08ac245048e005431481db0146006c94a811504320f0419382b70cf60a9416b82d90d2a57ac74787a50a5d070ea328238822b00540e182b70cf657cc3cf87a5022908ee17a8b9683b74eac00a4115846601fc4d682370d960b644f540e79e4a0052053c2451279028e53280148123174c50385d48073025c1ee4015802a00e4033c28d000100e600a800106ee00540518087011200e418f856b0072006c18d831f002a028c313828700ce024405380b7056a03fc11d9549191a53d422683d524ca13f407389d511ba591425684b90d5e3442073c5711bc61aec1d740a380ce002c073801505b600e418f8627050e019c04880a7016e010415a967904760bac02e805b29ea4c5c0d880a281cf005414a80a7822a00e6053801b00721f843e987cb06da0054050828700ce02440ea929b05b6076c3b1911913aa039c193823909d6084416a94a081cf006c0ea82db25361f843e987cb0fb20a1c021831902920234073805d1316128c27a951103661254a7e41db8036075416d86a10fc21f4c3e584292d2e076c73b42db802255fa0edc1d50086052409f8955011a0bac02e82b509464e9499394f1097d06a6309887521b2183c86a412d953a0bd468040a780721f8400a812d052a006c043810108be029c193412d802a0adc00d803906da0a1c0338091025a0c9c0d4911903b60224043953900065b1a0edc0a10ec6275414d837706da0d4c75689ab047220dc71a859b082d06a635087e10fa61f2c21482a505b653dcb0784eb03b6004400c856d011a2a5448e846b001614aa096c09100725c0439a8015056e006c33a87d30fb20ddc050828704b6019c037831909ea06a404395392c565b1c774839b2cee0854153842d12f216e411a812c8353010c3e987d900de023402e88bf131613f4b3b8947025b002c2a5857103521c72053c0b709f500e601c8015014e0224043812d0ad708340678784825b0054053808701120244300803906ee0db412d806700160c9c09680b7020213ee07f88d904760492096c3272a720adc001812d159e14c427d81a91a7d049e04b8126814f0244350803906ee0db400a8067001615ac05380b72cf208ec02e805b047206c4a78456b80161a8414a80a7864e0adc6c681bf054a023400883168073006c00a804306ee028403380910072021c0058ea903aa029c0a188d912722a5416940a7808601bc71796db1c7222f438e809708be12a201cc01500860ddc0338091253602340df805d00b6002c24f93171c7208e48a48039052a029a29fd749237110a6a3584288a1b360c59c8d13137632ba0ddc2df05c60ad40dd44f59b120ada22fc0c719410fde1d38b7880cf019c31f801507ee5d1435589e50122000412d9745101a5cec3e593810cea1f4c0308601191a030c3618cfb190a138441b891d11b1116e0c5896888b30a9c175442dae862182214caf50acd019e00a83f700c2024403386270e6a53d42e3411581222692033c01500020ddc1bd828707ee0ec403080910e6a1804212842703aa) (ReplayFast.packedGroup 6 0xd4ca8380ad0fde09ea056d41518962bdc6218b732c522ffa03ec939021501ce1ec84fd000201cc00a89710cca271418c831f03522974115885d121a16c43a9843b1026486c90c918b0d1a2702039c3d90a4a147c18a821300360f5c3e48457019e031c94a8dc505720ffc2f6860b27d60004a0a8213077603bc1b583190c0e02b467f8381014a002403e9003240e462487280731101115e000810687b30c541fe800112e2199444143158416011c160420b8096005202cc05927e90096000808907b2196c9298024816702cc68c8203167d02ce1058dc0804b009418a82d2804b00041ec865b010e022407180b3016e040422b874709e2007c01285851b8a136c3798e5289e30f640598001051a006c42d86a32f3d115e000828d07b202cc22b8089010e13c400d802889e330e4bcf44578002038c04380b30202007c05b858507b2022432d802508ae3aa455c84da88af1f644a88884816700041ec828d10de02cc22b8c3900020f6405980251d52136c2d284f11571169632d8659042e234c99586790575115e01287470e9a115c10b83f50cfa234a22bc0250d4502ce000828d07b2196432d801b10b6115c2d289b10002216c15d80b31872085a2d2c45710de231434a8c390d850f6618a83d910f259ec31d835087b35464000828b051a0f642d2954d104d16961ec8001051a038c03c8e6e87b30c54000828b01120a3433f80e307b25b1c24f87d90f9655443ab8953069e02acb1543d98cfe038c000828b28d6225c3de8315010e0a3426d85a50eae0eec160821307b223643e5815d042e4e848c147578d16130c50a467faa32225c3de80010516021c146867f0c4651f415c875701fe040446c890517e91d5eb158a05113e328a33fc2b90582000404380ff0202236448281250645176604b867e8b6f1fb43ca43158b6e0c5415b45b7818e00042db885b0756225a2dbc2150baa16dca1985d901fe0854000828d023a04941928757075601a23abc62301fe0854a8c8001051a0a2c612881b0756166c3de865d230618ec3ab8af309721a2a3abcca3104d17660008089051a033c2ec86910c6a1a1427c88a88bb317645254315862a16de3e79380862b000418a80ff042a08942db828d17e917661d587bc862b000411285b7058221bc10a92df2de6007c1128621137e1cdc18a863919f21cd218ac67b044a2c9418a45b7811224e442d80a9152907d631081f510f116c6aca8fc88b5f166c271898d0bb21f44adb4565aa2e3a4c12c44d7953a12d469e445b850e51aa211d73d0029105653d8a2f13762ad21cdc06128ed0d0e5d8806517450c4e2ed837e846b0edc1d98c98822b04541cd4161a52a0052091c3430ead039e1bd800281bf138c004406d8b4e1eba032c5970afe2eaa001c00303aa039c00181d5029625dc929801480070b04132800305120ddc0ea831906a6037c15c8d89019e50f402387bd24aa048c03296db0b7208d420a88750986389a032d43d05723624063962d0036011c0a18861127201b4b6182d302c20192091d61526260ec4709406587ca1e6403240df86320ae46c480cf018e006c02382150216037c49c886102460c4c2fa85ed08b6140c2db849686274b44067943d1339000e132837703aa0d4c15c8313287a0ae4067801b008e25ec9ee88bf2db6220c20a87af0b5e16c43e484d708460f8c1f28002882b10542dc91e318c615924bdc293018e011c0a187dd12f50c4ea1e8293019e031c18c836d0036085418992d11b5217d4430899d933a384c4ab93130b6d2626b658d1a90eb373c6d146fd926a565c495883f02de51240fc8b9683ab0dec0ea81068a07006c3fe8dcc83ab0ddc0ea9255002a0ae428187bd00360a2412d832705a651ac709830d11b2058461d89890ec6085c37e8875097a260a281c1d524aa00540ea82b9019a08543de83272c5a042c94e80df0a06384a4ced43d019a006c10a92d1270a042c70987c7298624e24c5c21501c6042a4c4d69b1ccd260e68982ed18ed247663f8c5113762bf22bcc4bd16610c462618bba83ab041c13281d5064e0db407796b1062213cc67e43118572031c14993d50f5e089c07095d9050653dc18888d70c5a38149ee8dc50b4215e448e497985da3142189c21525a20c4a48ed4eb12390756193836d12f20754279826512f75ac448e4265906600520eac293020e089c0ea837706a6038412288d9061a0c4446b89772d6209948a44979842a4b4418989790e6a0ae24bcd62d020e0a4c9ea83131b52140c2fa8e1292ef18a400a496985da32024a5c0e5005124760778cfc8dfb1bf471a45af9a4616c2045c6651822022c31089910ae625642d74313a87a0c4a484ce8b21a123e671a82b891df17b472948e5a1ce1acc87448dda186119c86548bd8ee622763fe87a891370fac21347f585e22e5a13dc7f5189106be0d7827a8e931d2459443af9c6a0eba3e6c7cd16d219445d74875ad9a34a2421c2ed16f50786ba8865303c1208662b82988f0b1e1469447eb8f3a06523f1d00d23dd186e30d91f28fc335642588d4a8fbb088c03580288fb7163c5c247858962347a2a6c01b112a39d2216c42d0a9915e61f285788eaf551c0ca4755975a12f45d14753abf647923a7c88329de520a21ed1ef087a3fca3a5d7171b36381a03ed115200601f4872474989722782398cbe105de))) (q (ReplayFast.packedGroup 6 0xea61aa931102f60e8466b864f06ca0ea21a7c35526220d941a789131c820ea632283d6869f05ec09a835526220d941d087010abe02540fc813708de0bd43578a8b07d208cc121888b126904de380855f0d221a4c00d814f02a610a449a409586aa4c443f7817b03f21c042af85d70dba1c2c5da8135018224d41d4809507420d947af8ce50936230418e86af20ae1acc3a040958bae05ec1aa93110dba1c042af870b176a1fbc0608935075204d40fc8ccb02ee02541218c5f0d3e04dc2068ce90b120d3a206c8c100421b221a7d2e511e6211438d81a2826f332c0bd8bb5026a4c443f781f90e02157c68a8715081a345c0108ce90b121cec28a864b0c9e4f6447240959996175c0bd835526221b74380855f0e162ed43f780c1126a0ea457286f70e1207dc39c8137012a15bc1a795f505810256abd941101290d3e9888d150e2a05ec5da813503f21c042af8513099e345c0108ce90e761acc840409583ee34541a781e503da235c62f869f081a345c3b88683012910361da857d08190ea61aa891302f64c4436e81f907520d54af6817b0e02157c3858bb5026a1c2436e931103f239043f78f5f1a2a23040fb831d241e41522ebc3550c2a1c042af86a32c2a1554720891307ae175c292464586aa4c440bd83a105e2335c1428e9d046607dc67243d786aa4c443f7817b03f224d40d483d7114e249cacb455580360ca42aa83230582048415c861105fa236412283b08c2b0ca46ee82c08baf1c042af86a30aaa0b04af680cd018e254c03c920e8aab006c19492f506460b0409088d886ab1c042af801b06aa106e34986911ce10d5638086ed0abd05ee380855f02f62ef420d83550dd9106e56c817b177a2e8c5cb82030fee0d4c1b7837b1706244c0a983d700f64f421aac01b0e02157c348817b177a1a4c4ac87fb0dfe117c5238ad902ea2e5c20d8b7b07820ec432288c882f7117c52387010abe0f545dd821502f6175c5da417b95b22e5c1b282030fee15541e788a7124e0d545db817b0f7e1d0c3278ba28aab2e5c22f8a4715b21fdc380855f02ea0bb41788b7b12260ec45d182330486193c2aa417b87aa2eec5c687010abe18542ce8bb90ed605ec2d38bb48c2b117c52383d517761c04342855e8aab49bc5c1417b8b7e117c5238ad909fa1c042af8b9707aa2eec3fe82030fee0ecc2b7817b0aaa2e0c38b856d120115560ba83bf0e5e1fac44b417b971a05ec2df8ad9172e0d9439982030fee0ecc4c089850e02244c72082f107ae0ea47d288ab1146185436f88a111fe15543898810881b1dac2df840c8d331fdc1d983590e2e535c39f46538ea6280222fc4c717450a1603d82030fee194c14283d68837080c380855f0dfe006c34386930d223a0434f82ed0c963e941b08357122624d463388d287ab130c5d1439f8dfe1fec6e4430b913a1dbc9da41a9926a054c03693110e2e328c5cb8ccb076a271c4e587010abe1fbc18581a90042345c6208bb501821b8c36f8d77083620f42be876b0b7e05dc1da884711ce2404a1893b70d3a1a6434d809910a506a649a830b00da4c443f7815319462e5c0fc87010abe33a49b58bb5139a15bc0d4430b80da4c4411c8a8f0816340211cc2650472000403682390e02157c489869308bd08e6380855f02ea006cb4e87fd04720a6414782330c7a0e4403f835d12fd08e610a8089004a16941c8817d8bae22a2036c06d116233a2036cd010e02157c5cb86ff05ca05f444e806d0eda2ed411c875326ee244c0008b1d00f604d47f78f9f264e0f2211cc701089e157a0bec7010abe1bfc00d86930d2205f4380855f0ff61bfc11c8d15134e0dbc1bd801503c60f54bc842398e02157c66586ff1a020b9468b87fb003621041bd86590cb61d4c1918e69047225fc2b78bb506160e7a420c913163a332c380855f172e1bfc1728d170ed601ec2118d9d1769108e0aa81f90afa108c09a884091631734b4e439f873e24d244bd5af06da0c8c090801b115257d404482c1269a1a4c3488428910b38ac440c3270e12235a43ac36515b11c0638096dd172d1c061d387008acb52742b2486f8a4a18f41354827850e0002409c2890a011f5e030808c8f9f03f43e747d1851600023e7c4332d7d1eae80491e90876486a3ccd38d0b691dde4f4808c8b6b0b4c40681c28807006c2da425d84ba1ddc160862b0e16100a3cac9172d4d1dde160970327b91d5e16b82b88ea7006c3fd86590cb637323a6c0252a891b2e0148249062d0fd604b83f48cff006c33f802512b5097612e93aa8d471f244e8467fa71a070a33ed5a506fd0fd63d1879d07ea22c212ed29504b9100e0688402838356ac0e045cfa3060af22d8c4c7151d140631289d2890741a4241906508e2417a27fc50109fe1b2a2d2c291000114ae08180e68a4b096c00081108a3f039c7528292828b05142f38b9e89e31f3c3eb87aa884705e49bd41b983721b9a1f3c72528a10f662f495dd0ef6092c3e387770a550f5e1788361079d0eee0008fc884f701bc4c541c5810e0002039c315003601cc0a18939042602b6000810a80e701cc05693eb04260eec18a81c5029a047407196bc838b006c18a813f1272033c0e240ad862a006c056813f037224e40e2c1c508460b02056c5db000202b418a801b028624e4485422b840a0f9c0b741a9833a173a056c37906d6) (q (ReplayFast.packedGroup 6 0x96c08681d7065204840be8009019a031cafa885b03f613f46ff825483d74c5c08d817d819e00261608009056d046e1fb81b480ff4c5c0da810d2e3a20040be80250cb207c40f583a7051e08cc03f827d0236033c5bc427d8e8e26c41368c2083d707c498b817d004a262cb8e865b0cb22004086827d0e8e0a3c119807f04da30840f5427d83e24c5c0be80252e3a196c32c969304b60434147811b019e49ec06680c703f6096419488bf09fa095613e8357189d07ee39285e6823708cc03f8025042a399408d83f283e30decb8e417dae3a0dec98b971d0532021c14888010eba24c45d2411786da0a82081c1f903f607f4515408989da002410a810300020224b9e8015022e4e340be4117804a5cf408b8009056a19ec39a8001010e022410a938125be0424b1587c904b2037412a96ea8013040c27680252e7a0ad413281172c5600049ea82ab0506009400095bf27aa017c0ab85b505a6038c62a832311523adc1a384fd042e07c43b18b93289a002427042ab80020ad4b15867b044a1a4c214800127aa0a0e02f822506520c8c0bf81210506121a11ec49d137238d2110d28715fd081e4bb869482ff08941558cf4820719ec3138695020600040438089004a189c33d82250f4e1e6c3d0817f0c12150437d86cd080223a410382330f6e0b643b1844718a5081e0818627044a19ec0bf85410802009408b417f8f421e6c0818025046e5cf408b410382fe19ec11282070f361e8415a810307ba1bec2304207979e05fa0cdc6652a1621e20bfc17f28fa066c730862707f61e843cd87a70a4a0a6415a934d020619ec11286f707221bfc2e3889f07d6251422184848337189c33d8e0a82ff189c33d8015191a1c2c1fd4117802a169206bc6930c86340408b80d702fe066c33f89d300ea081c9ad8d4e8337275c34986910c86340408b80d702fe2b7c60d82f11a8e2d5c33283632279045e08b801481af190c680819b05e25a0460d80d7164e175c35d91908337190c8978aef04b6045c727417f8c8605fcb408799040d05fe3cc8117002a035c12d864313ae1a4c348807502fe0c8c740830710d6088206bc6431a021a1c325867f174607f4187823d0616066c1a980d6861f190c68089d70d261a44b4082f507822a7407088d70bee362c0fa430b8c86340433f8ba303fa192c343823d135231aa06bc67f04b6190c4eb80750ee64c8c06b828f04bb0e4431e8323061e25fa06bc67f004a5c2c06b423d8c86340433f8ba303fa192c4eb86910d0e0f0410396ff0d2e1a740fa8d3d0c7a51aa103c6430bf201d20cdcd0118d65a04244417f98360e4414841178c863404349929507f60ffc12e973d0e162e8c19480a30a56306c178852b03361df4045830a81af306c34980d7022e0fec1ff86b6822f1e643218d01153a0bd40bf8e4f0c86340454e82f51836035c03a85f9022e08820bfc6431a022a7417a871c822f02dc635869f0386035c3218d01153a0bd43fb8687022e08cc4a48873121e1af4325817f04220a64235805f28ed05fe32185ff07220a6402f8776822f190c0e180b701ae34040bf938d00ea4d6c08b417f8c8634046a483a319ae0a4415b82ad1495045e6528357164d035e3218d010fee1a1c54e82f5040e0d4c1e784b51a7a228c43988a7111222ac1d989d9164e0db41bd8ca51a8e054c57f94c10466072ca358c6b01ae1a7c970823d03b23e9434c8385022e193433886c502fd191640d81c28aeb35242ba8d428c87190c2ed81c28c870994a3e454781c2235a212c5490a8e190c212461584b600022ebc3572b5232922d8c5b10fe21fcc68545b19ad61fe4686456d8992342a2afc7f70fd2347228ac37b05210a5e9608296806f54b493f80368a271884b3d865d1cf61cd2282d679052a016c02e81b089c313844cb434983da0d345ae415f82be0d22267ccbf06ae34b2237cbdf149d1036a949524829b011c0a682db004a1032211d5370565103608080ff0dce3a942d243d7acf2017c2d243bf81c202b21d4c0a305810d761f2949c86ab039c14c434f82ea0d72185c6930d22505400d87a517a22ddc1bf4309812e039a01bc0371ba90b961118125068a23f4014423983124c1a0d4c76903f205dc2ca8dd082e3165c4b24137a842251a04ad277058101d60bd8075074201b458e4075962201b604a835300ea05ec0fc806d06f64c443f7836d126a0e8466b856d114e0f3c380855f0d5e131cac18a8b04660fa203ac09500da0db40d4406d812a05ec03a837f00da0e8466b8137098633a209bc7010abe025403a837f0dfe04dc00a80a30c6a4eaa09bc91302f6025403a837f00da0e84380855f19ae01ec37f82e519ce05e4000835313de59fc62087610ade2ed409a8171084620e467288e31196154c80493770a0a3fba03ac17b00ea0e8404a836f2622244c66b865500f608e203ac09506de4c443f783bf0002244c1a9817b03f21c042af8ccb02ee390409b807502ea3404332807b24f23454397969d0ffa008462081951a2e2ed42be8135201650e47d0879d016e38bc4ba830a80eb244c04a836f151e01d472082398002199480241378e02157c00a823901461c2c9d54095812a04dc11c814b8b62340209bc7010abe02541aa93110fde05ec00d83a106ca0d3c671870b19ae193c1d48913026e0ca41918131029611bc37e83090d5d) (ReplayFast.packedGroup 6 0x5b6c03982510ad209a4645411595fa0ba457640e780fa31dc1748377185102d6a0a807d812e22cc1f98989081a04543f9969106ca061c05a871502aa01f44c18dc71086053441180cd018e1b74454819501cd01f603e840d11661c2c0c5801b029a56bc1b680cd018e050c1418c6718aa0c8c365828e830f061c4c1840d1166062c00d814d0e5e033406385e68317025c0c5807d022a5a441f989890fe61034459870b029a031c0ca800305320a3c325823324dd065604b801b050603fc0808b8f10b5061e03e81152d220fcc4c483650fe6103445984fd030e062c0a98dc71376210c0a6807526d6030406696b90dba22f40b088a8830f045420681870351062e4bc8114830f025c03e811511660fcc3b1872f031616242be96b90ffa06543b8818680fb045403e8968831706441f98989022a5a4445984092b9601d208ac8b307e61034b4e80a50ec601f408a8d1c823718c44c54115895a34444dc811a80fb01f4b5c84c3014902d61768c7880fb025c2068215022a0fcc4c487e711661d8c9ea80a50316272458e83df172e07e403e898307fa597409a8c9b04f61cbc0b1836d17fa07dc46092f5018e037422882e5016909ee58e864f1a2a4e04b58964f0f9200941a992f50e9d01f658e81f90c9e27243f3807d1a2a09ec256884d1a22262cb798ea92f3e218c2f3427b963a14f493c827b1a2101f610a93812d621f24012801100f90f7e6e3840c831710340c581a99b8e210a0c5d69107e6262414f88a7124e029474a8365022a22cc176837118f231441b694732d6201e40fb86470cb9061e1768c7a822b10342008b1d1166371c5cb81f90f02180439a86a101121a1c1f989890fce053405b80cd082600640948ccb00da06a47d589830ade04540a184e90316061c47483df097614ca209c0c710b621e494a8015053110062068dc7108602941d388b30f021cd41f9898910f20bb43278afd06ca24741b691ac87ff262c2568d1087ef4d5c9f443c186f60f021f9c0a5081a0eacb5d43eb812e0dec0f586ff02ea1a4434986c30cb228321f1c2f316c907ce04b86230f4e13e4b80867703e6144a1f0c1f310f10f760f1868909b10f663129600878b0094083409d8916027201bc48d006d0f0600d872507b10e7615282e105ba09143e98b191bc20e721dcc7690fda04ec1a98dd28277534426f8933026222446d683248273160c3b3817903fa22ac45288491142246c09d81a7273a154c2db811302710e5e1dc890283cf0a941cb81e7026d0bae12282ea877b1844b8582c085570aacb8d4359877a36f458383590a510ef66ed8b50870f23b4a2441038206552c38343858c7a21a21b1c7f71afd0d3e3c189c4861f1e2c842430b887224ba182c2e905e20bcc6408d1d0c0e2ada155c4b92dd1090630488950b661eb210dd20108ea40ec0f7d20108da4794182821b03de41fa10dc30529f6486c10d92090a2e4f7210dd0e724020aac28484450d82044c01d821b07c238dc12088570c5e234440484dd009e14dc209842723f10c16900847124250b263c485e0855738242724283812e328211ec3bf26d907ae37f81ea8473207c0fd41f1844a1e52008c01109cd075604b830480130f0c0044185808a1f5a094c1851bbd02be09480ae839306cc04b86d0836b16f42d6419f803e16120c6c3c10a5905fe0448e48821b089453f40a580120294b67931718ba5c74b40810d02ea046c2538d0282370534063823d093a205415c410d9a1205340678b9502f22c6c0fc80c7016e16fc34f810d1a1e1fa40cf876719920ef42538d0313160eac650811719320ee458d8d0d0e2e1a3c3e282c9111a15aa052d3172d9e08540048b1b2e3a053405b80cf172a5a040fc89b91a1e1fa40cf8cc9077a3a244ab818d039205fc410831b014a075203fc6872765002698b8dc703e24c5cb8e807f036a5a4c004967d06ca046c5bc89bb2d02165c1418c4f06da08e2141d69306ca080c49b88ab11422124453883d2cb25a0c10a806f010e0ccc0b9814f039a069c05b96f318de109437584cd26be32a41b68d0683e34c5c03f81b52d260024b3e83652d0a05f4ad98b7880ff4c5c03f814d8582022415b407f80125c740a6807f0d264a5400a825c80ff053498b971d00fe5a4c004967d06ca1d8c35181f1077a039c11cc07904b907c615c85551c261ef428f414da62e0334b8e814d00fe00243b1810d004a021c07f81f105720f8c92f82391c2617d42f6850305a508e64a6817f262507c60448b7704ca08e42438290829b01fc98b971d021a00243d784f101121a4c15b80c7252a00541948ca104b901fe0a6807f0e165a0a03fd31700fe2de42c99680829b1c2c98b971d00fe00240f8831f0e120974012814d0b4a0e44160425daeba0a620f8d3172d2601fc5bc9683026a07c4b4082ff20b60f1482980150636120c12ac8b7057107c63d3931700fe2de4a1993172d060024b49971d04b603bcb4285b1210241641e2941326d64114028952080ff4e340be400980fe1bfc98b807f001259bc31a87fb021a07c434986912756256400a875883e301fcb8e81eb86f6194a004c5cd00fe1fec98b810d2e3a07ac1bd81d7065200240908097019a031c650834f05320a3c365825d0ea507ae37f807f836a01fcb42968103e21b740f596930d1a0e1a0f8d3172e3a0dec03f81eb2d26))))) (q (q (q (ReplayFast.packedGroup 6 0x25403681230f32006c0a28291048a03941538d73065232341eb82c0828b05543cc8a4b2bb20b043089679003606fc3ec96a3054605141944155812e1e6400d8155057e0a445258659058226c416d80d12cf20ca4374805d035a06cc0c941558036091412380e5054e0aa46b989b106510396b3c82b680db025c04a8073003601b4aec85f9054a03949f9818b0e6a0adc14c8879278609f4194406d87f20254039801b00da064454781552b52090c24d8b0d051e0afc557806f11a60ccc55a4155825e06445458177151e1fdc1fc815500da040c53d83570796229c19c883d05f206a40b783f9026204d41928705004d06a654784150129069e17a8c9a833b006c20d81ea8323131c096418b854a0394b8582b6830f090ca2782a712a5055604a807302a6055453d849b155d04be11d8a46824702540398123025e025c123801b06520c8414c86cf0c46245c46b82d7057217941f0412f851e0252091c095051e01cc04a801b048a048c6b9895528a9048e35287990532292c08ac21f058103d600f8458804f009c55640e7898e12b455540b383fa0ecc3b496110b2a015c9a2832f1095029e05386d6812b00040398095254202cc07380cb1781025607a80b3012a1ccc26995ed022a022435c9192822b025439995ed01ea000407380b300e64de46f792fe81eb00040598073022a134c07a943d0a69045607380b328fa070a07ac07301c251f4aa2807481cf02cc40d80950e6619945ab95ed235902ce03980f509a6000496880f500e6134c07080012a8a0254399837f03220cf409b807501ce02cc08a9378816701cc04a873301ea134c1bf819101c20004aa2833d026e01d407380b312da045604486b9297102ce07a84d300e6038405982e1057225dcb8040b3812e03d403984d301c20004aa28075012a1ccc4038115030e0dfc0c8824d0036115c46c80c7287a02cc0c580e70b96048c3b08a99025e050c84a412f812e0aa4127833d068227ac097963f021a1dfc2ac92890c560a042f84191812a1ccc07386650e8903d607380730c0e0dac07a85db032208cca35922e832302541798651145e54ec55940f585e629ea073c35300e6000457680f509a6303c07095450322039c0c58b470bf225b4bbc807501124d1c4578d7d1851039e04b80f5000201cc26980e12a8a064460780950e662bb43f78353003608544c58975184e02dc06680c716ae1d6c29e8d311856039c61986350bf230a43738075026a4162073c0952cb2520461488ab0dd62124616858301cd03d60398607016b176c5e04095812a134c4e780f4812b01cc30380b5004a01cc968809481cf07f41d38073032e069cbbc8179054a3a24616409581ce15bc0ce80b7012a061c05a802500e60384aa28191016606a4110938f277e0a6c333977881cf01cc0ee821d01ce1aac17892fe81cf025405a802500e60384aa2821d022a06440c381dd074e039c86382731fc5088635582d2843b311c07a41dd81ea311c0d4c0b5004a01cc070954503222c740fc819d016e02540c3855f022a06a4b708cca8353025c03993c10fb21f2c13695d8833b0f1405a4187830e347208ac18b032204542c7818683231fd45b5418b9cae30ba0c3c2f1186504566058d18812b02d404a81150cfe061c5cb8b1d03f2303c01280f500e625b42fc86ff07d20a6c04489f300ea332c3b08d010a0205dc1c7807b058222647f48fad1fba02dc42495750341061e05a8095022a19fc07a807305e22dac0c3938f27f20a6c0448075180a05dc0c5856f13e60b043b080b71465062e04a8073030e4e3c07a80892cfd061e0ba8094822b505404ac4d326de03d405a80732f2e1d4404a86a9104a585204ac0970f2e5e5c10e87ff11aa0254bc740f5986201cc07a8186816b02d46188115030f0bcc55a4115816a30c403980f585e2181c68d40b5816a03d4000874a81eb061c000807301c203bc619954516d604544c5818b15f2143c9df94eb180a0e9407a418b812e306c000807312ea0854070954516d62bb461486e727ba04d421a826f011257f208ac18700e6039c35592fe81cf30cc000807301c255145b58c2f0b1e1fa49c793bf0536301435c8b80816b02d40738115030f273c269411580e64e3c044844e816b02d4073cc3105e20bcc68d9415156902d603986a50d52006c656407d833a0b2a039c0b500e629a403e85db099231f205ac07305de0ba452b80b5148e257403e85db06fa2acc5178ab52bca52d41bb87c9156e0f4408f82cb03ba29ec478834d0896224417c8ae7151502d629d807c80e701f464b811500e600040738403016904560c5807d030e505408a8191139e51f41a9836b060a0ba463e8c7f18a2163c32888ea8323062c03e8187282a04545f38c33132a30bc4e7947d18620dac08f8bf68317176c03e4187992e01f208fc2b111ea249c34f88f711e2163c2de87ef06be2f1c38b8153250a565ca6d9251072e08ac319864d0eca205a039c14d00fa01cc64b80e7819e02d65eb8b6a80e701f40c880b5019a25c4a3e92d90bb61f943e385b901ce0dac1bb811500e6047c697928904a61d146198c3117ee103c617411f80fa51f41bb811500020dac1a985db04260c9c17c8187023e30cc6188bf7178e30ba0c3c097000250f45c4411f83221d14645864b266216541108cb880e7000445f95f5023e) (ReplayFast.packedGroup 6 0x1b404a8073115604740c98c92823b212406b8003025e09ec65c806d170604740968073012a05dc9f48373053632bc9c787d9194a130cb118cb4825f0474001812d0246035c2af8073025e053c1da818b03f205dc0c88c9b197232dca568cb10ed20a7c2e087151156228c0ec94db11224e520c8c11d024601b406b812d000604bc0a7818b03f2157c04a80730e4e090c1d886970322224444988a303ae346c1e58353122a07720ebc3b503ae34746888d150ed2170c38a893e83af0d94b64419180da01cc04a824307621f64aa4829b029e048c06b812d00060474097818b02ee0e2417c836d0695062e2af809500e62e5c5df8b83177a2edc101872706ca5b242e08715176652dc451414f825e0474096806d02460254039814f048655241d882a5199633ac672833300de0db4a58414f800601b404a807304d2324a097c00300da0254039812f04d202540398281192504be0c88123023a04bc001812d00da035c2af809500e6053c5cb820307962e0c4518243060222441969548829f0644091811d025e000c096806d029e062a0c8c00301ae025403982811971062e0018123012a01cc1408c9a829f05dc04a8073290222ac45188f7109222441b993e905364de49c795490fb21f2c3548243196e32bc1658cb5131a32cc16a95f0825f025403983530936213208ec00300da048c06b855f012a01cc56c8b1d160a2d0c1d98727048609ec59b954910e2170c34e829b054a2c443b493e91122224c451893f29021c541a9849b1675000e091806d00062b6413e80d7168625bc58e812d0abe025403982c304d22c44097887106f606a4b7788ab114622944248891023a246c9f487bf053606d409b8215167d04be195871726e2047445196ee823b224403993e905364de49c78b370d2e591a001c3b7065601b409180d70abe01cc0018b971a3a04740978d1b04661c5ca3595490762344414d82a50d2e170c6638cca823b048c036809506f6047410a969c800701cc0a782a9012a01b41ab812301ae157c101812d0796229c444883d0006054c00d837b02d60ec41198247066a26c417c8325026251220b5c6ab2a8e52c40acc0250521053e1ab806d0246035c2af8203025a0f2c453888900e65524119833505f202549c786a50d52000c00d89b103ad04de1bd821c825b01b4091809500e609a403a400386ae080c036812301ae157c03983cb114e228c4938891000651acaa483b105360a9434b812d0e2e04dc0a78b8d2c8e2eca0a7d3e906e2335a09bc3711a9104b65de8d9927d233aa001c35700da054c09180d70abe080c1e588a71112229448d88ab1092228c119816b066a0cec5de8d9905f21efc04b89ff065601cc0708095058604dc6758177036a0dcc6ca8d83042a094c08e82870005035e0368123012a01cc00d826900ea035c4b683e9029a0a6c0448233048a02dc46c81eb025a2b645cb816b177904b61958ca300e6062c58e8871162209f4b77871702ee229c45588a3025a22244248891029e056419b81a127722cec17c8131167a13bc249418b8656328c0fc8153025e05acb778ceb02ab05dc096412f86560554680412d914e228c44488912dea0cea06bc12300e60254036826900ea25b41f4814d0112090c05b81eb1946324c5c18c9b160a32dc0bb81fd2d9222ac4249349034215bc09a89cd195d01b6091809500da0db40d38123031601cc2fc8075012a01b41b6837b01ae0bd420a40d78246062c039812f0bf201d404a806d07f20dec5478d1b0816035c16086112e16034c9e1804920b204d40968de30d6a33420c5c30505da048c2af80c3025e01b404a807306f60fe40c88a7b156a2a3c14f83a702d6228c119946b0526062c1a04191824606421a0ca7b15162ad455587170a350cbe68d8a8f1b0e326a182c06d00e6025414482bf149604b6091809500da01ccaec8075051251ac14686110582034c93b8049143204b2176c06d05cb0db404a428186da126a0cbc8f3108a23c444883f7032d069e0d38a7a84fb07f458e427b812a01cc1ba8243122a0774036412380e6181c039809506ee048a136c6f70e121822134c0e100360e7208ec09700e601b40708095023a2fd411d42538df21c342a3423b854e006c42d971329620334053411d812e0254036807301c2006c16e8245043a08ec194811d11b2053211dc07300da038416e8233271e1a944b6826f0c0e06a40a2801b08625a8c64682ff2bb201d45bf8c1c843b025c07082dd048a4e3c35286a9003655744d8817f05765b9406688d912a2287a0d4c097028a01cc03680e1012a006c0d4881b042a0774651821d271e0b743ec86a90d4a09144d8955d2c4605fc15d96e5019a1b9c4a88324843b025c0d48073012a01b410a81dd01c2006c15382a9043a009442d811d024a0a44039881b1946025400d8221848e2b8210ed29d00e50776070801b289e090c0ee41a980e601b40708095003606a4a278243122a077661282a710b64a720d4c16f00da01cc303857b03520d5c2618ca4835301cc303969c832757649e0955d02fd05be59f84c3164d055664d95831a3505166e3806d80da025403981238a7652d4a2f95e5284a490425f8a090552091412381230532292c16093c3045e5d52091c3d103be5c2c16086a112fa1dda036c07300da048c0a286a5055206fc072414580e6)) (q (ReplayFast.packedGroup 6 0x4c647ff433580023f2a199c309051d04b60968326865f411428890ea8393072414a432d80623f9a026c0d1009903ee01d80fb10be20d442b88d10b3e13942c1928e8657576426c4305867e0d1c1474301a306085a041d1e301064392003c2c3000e245a0e5c2910532017c36941678396059a059c1cb01650bc60e587b085db072c42842e58396536a16ec1cb109d07660e581d885ab1bdc3848942857f0afc395917c857f11e423e9158853f178c7064231848a08c214ece3d1f910a06254800284fb042407182d2847708ec6b68bad0b2a356211dc58717f6357211ccb8b0cd5035e00d80d683930724a3b42218036250410e85f50c721cd4110879b18e508764a0862310f208743044231a8ee0a62087c5af0f92043a110c6270f421a520b9c01b02e5081e315867907f612ec3408206821f1f1c087421d8cee35e20e4c05d00b607220dac7590333006c4ac418f9002269a0bfc7fb26f20aa4a35854b141905ae02a87ce809f096c0129295002a0a3c06380cd009e18f411c8878809f0224335863d10f24a5400a947d00360094077862102d605c49c78259009e520c11880a51f9105c661c86750df65c020b5c0252abe18840bf80a5215900be4c384d5058600ba0b2c5b92275055600a82c0826f234c9784133805e31b413e802f826600bc09b83c3000e05540b2896d01120fa40ba85f901c20004aa2821512ea1ff40108e1d0e32063c46c812506420c9c38486ff021a0dfa0b2c3e901c20004aa28165050219943a54165a9d605347a587e082ab04dc09980e1005e0004aa2815502ca195c9ac8133026e0d8447d41658786389c17885b90cae452a0aac00125a104ce017813717d22bc407087f704060004aa28b6d0266389461f898b12ea30a461a80b702aa310c346859712763eac61e950d180d05560008c1f01c255144ba93dd0266262c1f494eb142d04ce5b683c303320e842fc8c06805f0a7c09b83c3005e09a40708dc7059a05341f480c7019a025445481950512094a04ac7090dee235a038c0e1076205ac16e402f853e038409b827b04d2371c017896d07d205d414d8089046605340f580cd00e208543fe8e1d02ca1c64440407187862b741ac850d2dde01c425e8b4e80e301c465e8b852cb632ea038c153137633c40aa8bcc805f04dc14f800702e2371c1e18add04d209ec0178071012a0f0c09983570fb6133a099c6ad16a5025609b87f726e64cb447888f3108a246c04a897316a62c1c56d8b13036a1ac4622409591e6246c1e18357099e2e1464a8197188901c66fb8b4e805f371c1e18add04d209ec07796ef114e22ac451883d10922244110821d115e28445a78bcb1b6233bc6ac8cbb053a4fa49a48095005e04cc03885d08443371c32b421d8fee5bbc452891b097a2f2c6d887d519dd05c66e3826904f60f0c10e850d07860d640b88b5315b62c4c3468aea82e3080cb7788a7114a249c48d822104760dc45c28c9502e232fa11dcba7169a336c6ae85970c2d08866788bcd02e236ca10ec0e1042a0dec10e82a9047605ac0928ccf04420ec214fcc6d04fb12e463b41978d0e065a13cc7e9243909de01283090cc904de003827904ee25c4630827d1b8e200410a83bf25a20fac1348137004a0b34044923084fb09e413b89711a5231846e38b9904fa1aac9bc93c1053633341408b871a590a069bc8089073d09f613c827712e21e1213cc2790c0e325c109827d0bb6321a13ec4b11906038c05642798e6614a46308d050c9e09e413d8c9d2b0608cca3584ad1a3d09ee070824306da56a41d882dd004a52c213ccd050a522fe4609866500f646b4802860f06fd09de6958607191106fea088649012d02360df808c84830a4c4ed829882cf059c0b4841e812f025c1204263812e56d2129c09706a9081e04b846083eb025c28241d7812e144a0dcc097037106ce04b81f48363025c44d408b812e022a0d6c097104106a604b81b0834f025c2b14193812e098a0c7c097031d064604b8276824b025c092418b812e36820b9c0971645053e04b8ab0800b025c0024145812e16ea097c097092104b604b85508247025cbd2411d812e230a087d48509c65cda06bc097035a35cc0d980048187025c16c85c4817f0a2ca4140958406043a039c77313e501b61418000804f07e4ace4003800601b40a28123004e0b9400180950cfe347468d87e700e602fc3258d01065e2c7205fc0e10e99025600181450006025403980bf0bda17f446b82a913f6058415c40bf8246009c001807327622a3c07e80bf012a081c13c845b2b2902fe0138003024601cc9c68d192762128a049c00f003e029a013c06d0006048c04a81451b8e0fe420b87f3004e0db40d386bb24dd009e0918073012a000c03681451b8e0db40d3802704660afca3584170fe60fe41018353017e1b1c491867f1496030caec82f50681009e325823300da02540918003028a371c20b83f904060d4c049802706da0a4c0a481a700de054c0b98839107e221c49580d681eb003c07a4093812a048c001806d028a371c1fc84170fe6080c1a9836d052601bc0d381530e2e05ccac38839107e1b7437088871256024c06180d705821ebc3088d6281af2bfca69841080db02541bd81450007048c06b8003025e09ec5c18c9b19720474a4088a3112201b208ec353035101b6001812f04f6) (q (ReplayFast.packedGroup 6 0x165405986b109bd01de4e7810306ae0d845278a3f0532196432d8297150a165426f807f1c6100ae0988043001a004c00788611ae60c540a389cf045a095c1aa82c30206012c023802b00ee28c45468a771456290c1ad815302ee288c17b828f0532196c43d8877105a216411480d90136405c04c8593032e434c54d8039058102660bb80bd1baa026484d82dd0552063444993e91535026e54683ef085e406c0bb8a771456054c05e8dd501320bb416e88e11126130c9e293e901362a4c54d86ff031d03661788faf1f1e02641f780bc80ef010c0a389cf0e6600ac17980d916020da464c807705150366179813100860034009800f10c235cc18a8147139e08b412b81030096011c13482710cb603cc2948ae9173201dc0a9817702da0bc441d80d501b203c442288d71a3e0684379817f059903ce4e7822d04ae09a4179827106aa196c32c89cf0206131c58d8b9502ee0ab4079828505e203c47c840f381e603dc0b342ad939e15c414bc2c10dfe00e42a6428b911e21741148fb0850b054c0b6883b108a05dc17880d501e2235c0d186f30a163e52138c1032f1e190455d8b6728d601dc0bb882f01b20bc2134c299098e190212bc9cf04ae2a1c2638cc884af0bd45144147862a0034009800f10c2010c0258047028e0a645a4976a828f19941188257028e19044a28d32828f2824011846f028e282a12bc257248e09442fb82692f2e50946978b9e84d319943208945088508fe0f683dc846309c4a98422d89b20a64147863d04b108961cb818e84430ab41cc412f8c7a04bc06180a484271d44332420781c209a42b8837b02ea02540a682770126065412940e781ce135a0e5c799023506cea3e819f8426067c1bb80ad815a038c155419f8426096c05680e30bb60b4a0cbc7e90d1a1b520c5c197056105ae0d59721093d04be311865c81fb01ac4f140f98c76197204ec4fd209a4c9c27f408186ae29e201cc09d01021e943cf87a7065200e40e58231052100e63cf869100361e9401c81d72d3206ca04ec0810f4e027431080f907290276348809c81f316941248776813b020400d87a50f3e2df463389410c12092c14b409b95022a5c1ab8a348103008cb6c801b0f4a1e7c3d386910d26014c0eb818b0fb22bec19d81cb128901e655382f51a1901be65284bd195501562bc8b26806f216c07f81248047008c7ec807929ce00dc0a68054806f466489c90bd00463f6405b801b00de009400080ff0202021c06388d9235a00dc141819f10622d7a037c06f00460a547ec406f819e01560118fd900f20154a739199006f00dc9564055850a008c7ec807900aa539c8cc4055838601548d792a7056a42f489c881b224a19a4052885705864de492c89291e3a468a02ac3ed0d0e11ca01bc0231fb200dca8c9198806f44e40118fd9069646bc01b800104b6440c85e87b310ae21fc02a8025003601bc8cf863b09b6070c43c87231aea0e7c5b1406fa17a1ecc42b925b07da10ac73e873d014a122c40d949480ab440c0118fd9058651ac72f954d233d00de14580318c7a2092011d1390062008c85e919910aa46ba016c22105461bbc35040238062466485e806f0196008c42f88b90c3e00b421c830b0a4211dc71691ab0cf213e4a808544806300b402a91ad00de37fc018402d80de01548d68081005a2094147963d01fa44940659139217a40ac07c9199006e467c09794eb013a468a01bc0fd224a42f481580f92332020402a91ad00de032c116913902d600dc30e91a3040e46c2016d02b01fa449404d806f019644e485e802d00aa46b431d863d221e440c3c7823e81fb01548d6808100de066c0408089227201548d6806f09a203f432c83b50c8103f6040822500f205c403c867b044a37cc7e14081a0560d348d740558d7644e2018cfd907b2467c02a83b5217a00c489c80cb01fa05ac6af80810bba18648d8881d235e496c20c848d040e468a1dacfd9076a5c8c21983d9233d0ed67ec919900f210bc21d919f2c0246b21cfc6cd043900f600382e0806700fc019403b807a00ecaad410f8b36043a0eed5e703b907de27b81f729ed0e7601c865c872f545c061866a8687087c4aa82e280cb01941a185830b023522032cd4300ca35a21cac62105310e3e0a9838681a7012406992950c210e260ef88d686fb52741ca430f9506131c34540fb861e1e1c86580fb23950c3e82c8789061d0dce31296a1275219721afce6d051d0d361a6913886b305dc0ec8899071d0d561db83b3076a32421a6c481000500de2348036869711e400140f98136187c07c40f581ea2b0a19fc36b2f2d0cd6346800286231e743d18c7282bf09240af417ba86e0b7208dc34b0e66046c5b58e4315b2000c19a8ba2823705ec5cb8ad90696046c5db80031d3a2e8a0bdc37702f60a16001913882f705ec19f8b9682f721d41a5411b97460c445d1834d1706131c52396ed042a046c1a58ba30c9e0d545cb8ad906ca0d345c1872f02c61ccc0018b6b0cca01ec142823315c600040bd8fe486ab0d345c18ba306961ccc001845f148e2b643278311100a58245b583358cca01ec19a434d95b22e8c1a5835f069a2eec00187170c9e1d0c49688ad10ce2e5c402840b2702291a1a6c5cd06210d2e1ea8bbd17760eac22f8a468683262cb76433f97460d4c40d8310867702249c743379f3e) (ReplayFast.packedGroup 6 0x58320fcc20b005a00541468621003607e434887fd00a6075c2e941f9841600b400a828d03f21884a8c8025149653d43de8b630ebe597c0ef84a1050220dc07341f983f2082c012938d0422292c0fa97670f7907e615a802524ee039200ad519002a07e2105c025038507e63328c111496209401687fb0e421d620f7c0d101921a9a03ec7e703f201f20cbc19727e9072e0068017049a254a008c0cf002104de3ba8779026d02361d8808c8383006c72541bd8602041a06ccdbb1bf2036205cc0b9013506861b28022832f37f49cf415f860e045c48c815f008e062445a891e832b165ca4083a72859063e0678acb038506361e48fee8307003424a417f86ee0ca20bec00d05d505be0cf88288117022c000416d8ef6088201fc03f0659059e27e81c0828b000c2ad41418c460fd2062c01b1365009e25c8d56800b17340b3816d000a03143b884c300aa1d542c694152d3a009c1ab956f1b5e01ba013c16d0b9a15bc0b3816f018a130c00287550b1a5054b4e800300aa0b4c1b188a711be05d43858ea9080a009c098852f099a138c29c8d40804f059c2e6816d018a05bc00284c300aa1d542c694152d3a000c1b188a7107a0f6c0138d41289a01ba062c4c3000a17343aa84bd1bcd00160b6801b02de173416980e302ce15bc0c1820d02fe11540028ea90fa6168c06281c5021500160b385cd05a615bc0b680e302fe11540c18263041a05bc00281410ee249242d197710bf603120a0c5cd05a615bc0b3816d01c605fc0b7820d0306001422a81452e0e05020a2c56f0b9a0b4c0b3816d01c605fc0b7814502f905fe92f87d3274905f61068183000a0b4c22a81418282033c0de414593e2162c4eb40c5818a05120b7c5cd02da05f40b74145841a05146fa416f8b9a05bc2c684b70ea905be08d8589131d05b62e681c282cf059c26184bd1a8615dc0e54167897a130c2ba4161a6f20ebca35415b8982306a0a3d7270e5a1ca427a4139984612e4618412589722d5a081c6f30e06235a079c16f164e040c0798003024a5bcc4c593dd004a33ea092c4ad166d03ce2638a2f020a2c7407994a90235041640292d881e7131c517821509fa03cc5a1800327ea0e9c09c8b3d0b361752081c4c7145d03de63396672e4e1cb427a40f382de50cc51784c7164d03ae6bc832881b32e4432b40b185a63aa40e140ab815618946928bd8815734940ab409d813a18a4a73927b1fd50276419809d0c52295c0e180e707f636742b984bb01d61d1204ec8330c52006c0e180e729ce0fec6ce97010d423f0c25d84c50fbe09bc1b9824081371a3413c4099800200441a980251ce6026c04c80c70505026e1a980251ce6040404380ff024a236204cc01106a60c82014c0410156041401280ff010e04040458e73052200a414180991c6a499c45b8b4502ba0d7204cc2390132159c1704099813217d42fe84fb11de02c204cc02908ba30dc754815b058d0046000801101560414011828704ca2b0c12a808b8202089c01b4011852a00040208087013215842e4808b07fa49ec2f9801081170004012808b04b6026c8ad916b19f626ba04dc0250006040c00a80d88133009404580012d8e026404e80f30112026c00180f702071e348cd40f7850e067caa480a48137022c01296c70002026404e80f30d0e44f404d916a81e7036400187b51a7903660f7920508c647ba04ed6c7004a4a5416993810bb61f2c8bb8003014a07bc1d882872365026601284b9000645da045c64b011602640058001052a027410b9641010e03fc2e485610202010406388d9024e371204ec001052a192c0458099010e040404e828701fe2afc67d80a10ec502760438b7f05221584a75821724c218c4b3440998116000412d86b301321aec04d89af2261026e000825b02c226bc8ae40998d66000404c82870d7644d204cc0010c960a4435d816122d9022e0008295267a031c0ca40118022236203bd33d064d00c603a8e3e801f011c160820b008e003c160401397160072007c0770c4200ac021804b008e0264007825b051e5dac31e82970de9003e04c800d0026003c43080770056010c0258665006209ac0f1802d011615cc60f8e750ee2027204cc0770c42010c0238099051e5dac31e82970c42011c29340998056010c025834e80ef0034009800f1ae6011c02580430056044414c8099202601dc5b48c1b013602e452a40998132012c021802b138a010c088802b001a004c0078d73008e0a649ec8b690136316c52a409b808e053204cc04b0056455a03bd0a51f5210ec858402b808e053418a800d0026003c6b988610086012c02381310056026c04c807708420f94137827f28d6058c397841d05363ed408682c10d2620940019531017a206c5c9847e817b040c01780bd017502660238043001a003c0098861062a00ac0258098817b02f406c8b6705ea28ea06cc5951c6102f652882f5180102ce40089fc8133026c160873704fe02cc2f5872d049e1aa404c864881672094a9880b310362f02059c1190c81026e2258b1918aa17a416084d907220a641e0806881335dac4e985df139e08fa03fd5c512bd01de023800f0e6d00ae0068043062a011c0a389cf045a2c64011800d00860c540a38013001e35cc43080470262095c01582f5078e273c0818a3100ee2aec5138a210532196432d82971472)))) (q (q (ReplayFast.packedGroup 6 0x343c37f89630062153202dc05701aa062400480811932089c0a98a8d0402016c66482350fd20e94078809b0d0e03ea078c0e900ae03540c48641014a00242ca858f15d2342c382962302ae5d9c38f865b0711026e3b483a502e203c404d40e980ae190400480e91a1e0cd402b80090c8203a468787e901aa016c2b8856f03122a341138201199203ee722813b0e0a2ba2074c03903d5035602b8641014a02d412282470012006c0748d0b0422035475a821f2cf22f241948299136207cc55e40e980ae00242648a8c81ab27ec15b8103054e35cc194405b80ae190405280b5048e006c06a82892bb204a402d800f0651035602b80a50c82035404696fd1631035602b95d9014902d602b86410a2a015c320837b0441020602b80a50c82090cad4836d0441015e11480b50452273c1798665154e1d14328823300ae29e4516953b0bb62a9202bc36b05e60f8ca128a8910365e5c9808aa51552291425f829b0d7212ca004c2f5078600240be87f70102062402b8a890bf25434aec8b1915522a8c34380b7074e04f202bc3c3010206240be80fb016e015c04d8aa880af03ec1e18081031205dc1d0822702fa190400483b301d20d4c1b6837b2dde29e402b88ab02a60ce40ec82f901aa2212074c105012a1c2437f80e92cf20972082c3230652048401580a7287e00e422040fb8786190400480fb15520b040468039020a0c8c1948441024200ac05340fb878602040c483a1044e1fdc0be87690d72391457480030b2e0ee42a7870506ca01e2040c3c30c82002400d80fb1512020400140fb9632034409440818f322aa434683c302fa190412d83810ed20e8c0408353011a0db41bd8dd31b96015c2b785910dba36e407d40818f322aa41d187690d1a0f0c113817d0c8200240e0802b027e05240538ae90fb216440c380811ba507063cc8aa907461da41e182270fee05f4320800906520c8436e82f90f22372c499836506ae224403c8a7907160a6c407417d8786080c113405785ea006c00483c30c8200ac094807914f2241c5448057148a1e645549233044d015e00d8009078619040158129151201e438b87f7026207f41d080572d9215bc45388a3107a05f40538143044e2ba40a98d7682fb1a5c3e586a905ca2aa44928fa3038104a6152812902fa252a114c3770c89089e58d82f51459088600a828e843b088410e822704e6511a113cdab1fdd088610e801514e209d4a23421d865e43420d8c1b1052508660d9923101124a5413796a90149084e99e925504a5066e046819a84172b3c0ff40db8916036c169897518d507fe298802e83f3019c18440df8d564f02027c08d009e0a6204dc09b0005036606f80d882bb00640ae842483b71894bad41d1853204e201ec7470de6030c1a4803c837b003c2f141b9819e02620d6d43d253a06b20d8c0250666019c147418d90f24eac6ce873483171c3c3d1879d036105ae0ff816a8313291417a8b9482d300fc954414181a60b02099c01500ce02fe311976a8123130440540858e2a2cb2034d6031ac205a419b4067842602343a88133017e0214311865d0c6e18ec033978b0f7a01a4160925503a2096c00d94830312000c0528dcf2bb202440a08570831307e440c94330bfe14fa099c08505a502fe3a883770cc902163a886232f160c6c32e86370c76023415c8d89093101a63a8879900d2188c32e86370c760c7c03f92550162084422985a91792305c5f9931480ff0234160403b8076410a028c63d0cba00c603f86210bde17b4b0a86a300620a2416082b90c22384c5cf9487031100c60c586210f5e15bcb0a80bf00fe18942f6860b0c7a19fc16082b90c22005470982c306460c9c1a98131286a358c077941525a200c40dc87710b4213ac0998b6117ba0634484968d04e6014409c8085045630220dccd63037a0b4a0c5c6210d4601fc2f785ed1c2a2e7c16082b90c22384c1268189ac7e003c48f407f8c42576431e87730bda13acb0a88bd0cca01fc05841638e4a4c2a05fc63d017e189428081eb0cb902fe0b18289017e062412195d904de0aa42a585ef173d062605f816300ff0a24a8b865305820ae43de807f1c2502fe05f8163802a520c736924712ce058c60886650f5e06241d6950102a9062633287fb134d05ee32d8b7482e305dc1ac935702f5010e0718215037233dc021972e82d7062c2244159811a008a082c6ff0e1200b41c885a504b9028e26080e6811b0994046821903b60414b2480a2820b086438581da81f328ec52d858f14bd023613281c280f7189407c40639a7e39e40468d1301e6080c3fb800300f60d4c1e788a7124e018c1bd836d1b060dc4657407b82b212b46b880e300f608540468d1300c627dc40693d5020a04244c5811b00ea017c06383a70312022c9898d8482b312b46b880e3011a344c079820302661a7c03d821500c6000c9c888a310e64f54082810913160ff411987d1018e002c167808b053608e2082c1591315023603d84c7020a2ab203dc4c31b01018e6148d3f00c601ec079406380060eea02ec25100c605aa029c80300a5016e43c86f30439010626d835e802b082c0b88067004a072400a81f5052a0ca458a96a30fa2010401281f52cf20a54046805d00b6084458a833105721ef470941f9a52e206407341718582005600d8015051a07e4310863702e2) (q (ReplayFast.packedGroup 6 0x6c7298023002207e42a38240805300a416940318046004400281f90612053495f8030800b004401a874b0cca00d40a6802300220dbc01b9255000a491c66040058022520c0024037804600d41b780290e8a491c01b82d2806b00a43a440318022220c0024029a866176c0088029000a12e41ff40298022001425c84ad023600a401883a7131635ea018c0111ac900a60118067075609da002c0050062008c1a9804f0fee00d401480430d661a346e380f30756046c4338d472cb2229c0318927021e577c6a0402980520014008898b00a9010e00283ab00a200d40028023011a125c9c084cb0b361f2c02d96f3008612749ee80590aae1bc4595405b800a00d424b859b0996129c027802306a63544b7688db1a9501660278005006a132c83c84970b3615bc00880b700b20e9c1a040598062008c1a9959b114a246c455884900224f9430187bb0dba3e9418487cd00b20782028c0050022262c002804f006a03cc101803100460d4c69e869d1f4a0eac6e3811b13ae03cc10a80111a8e2d5cb2c93d500c6042c2cd887c806b013c014803100460d4c028805500b603cc69e88671156228c4398dc70069016e014805100aa013c01884a71a9a15fc02d8dc72dd901566a984a71a9100d645088491a861d9c079820313b20ecc0188023033e0d4c00880ef00ca046c2ff89210f8205e44cc81a5091e02dc01a811303b2036c0a885d080a301e4002404f800a008c0cf80111a02129c4c58d02805350cc002c2d30022041c0148d450046067c1a98005028900a6011819f2d120d4c018857910ce228c43988ab109212f4406804f18e21a7c3aa80b70062008c0468028809f20343aa80b70062008c04680df009d00a6014804f99ba33141d0847d229d00a63aa80b7002250f42bc82030062008c0cf808d06a60ae414d82cf05a208cc0e781b1032a1d246b687450cfa1dcc03389ee8047008ca3e804f015600a2011c02328fa013cb4e805100aa06840794055a8fa12e4027405189725262027c02300620534b4e808100a2013c6a280050ab5013e01184bd019e1d5402780230e9205d405882d3006244bc1d08cdd01be03dc63881ab05ce01ba027c031002237fc0278dfa80a35c44b4e805500a20d843fd83eb0e910206011814d2e225a7402a80c7019a020c040805106ae07ec0374081810605340088dff04b600c404084fd14e9020e011814d019e020cb4e80550e920d8404084fd089a49542924083ab1612f42ff4081829a033c018802304760592011c14d0102008c111821500224e043e493d5018e179c0d6408180460854008823d10de085405640798022262a011c02300f20eacbc295ed097219ca03cc011051d01c600881f480db004414a403d80da18f401e406d82c60e1202ed4470539016e0fe87c1032e0e9c23a8e8280b31654ae6402980620044b4d40258ce602cc91c4011829a0004063808b005200940088e7300da0c92008c03106a6004485640298062009402d802906a6023400880588053016c00081b3018e4cf40e280ff0202033c0188025037239cc85090b1214a23640368437024e410401490ab2152141c23180630e0a55ba02dc05b05a64e043e483ab042a01fcbc28b0b00620094000810919f64f5404380dd00ba247c345405b8002096cb798031004a2c2c67d805b2c56038c4ee807f1ce60154b4e805d00a20d5cab492f100de0d4410b81e90e4a10fc5a5824b1cda11945c980d90dca0afc041405d80fe008a02dc20d0c0a09f202cd0b10d6642ca02bc7a7058101460288ced00ae0d94a48405780aa014602b805d00b20d940288a2c80b30d9459a896b0ce61a2c1a9805900b62c3a02cc3650d1619cc13d89b50d3e1fcc1a980090746371c83c8ad7079a016445182f905ca2304042405d80ae00245998d6f04060144553956f0d1a017466f83a30ed24f942cb8dc7175d0176345867313da0d4c02dc15f0299015e028943319a50146260956e809703bc0514045808a070c6ce93aa808b18a4bc886950cee5c0404e804b008a070c046805101d60632028c299022212e47424037a93a0172018c0090972000a004c0090062096c01b80a5033e05bc2924037801200c412d80012c5a115c06680c725a20b4ca35937924c252741ae8bc30552460c3ee872f09de1522018c00900ae0224160800900ae02240d980a52762000c018803705b2209c968874901620a241038218806f4ec40d9946b01ea0b4c15592d1040e026446e4031801206cc052803128d601c41554031801206cc0528003019a015c04482a70552006c01893b1006e0b4c02a969d0e9249841ae81dd048a30dc436806f02460d5c10982991bda04bc2b8865300a100de02b800903660294153801b01c2085496883bf1b52075401b832080af00240d980a5271e4de43e5938105a500c607093c101be0a94aa482d3042a2a54ac88da911b1008604a83910ead002602b808100621a2c011800900ae020464c803100f21c5c5468641014a006c04695d9199200845ca87990582343c00180d1031e03242b6821108a634242bf84071a0603b4a359489048a0472010c00900ae020464c822702a6023405295d919920d4c546817700b6343c16080b70ada00846208d0915d215f46bb93832861016e10080b9000500c602b864106f6015c32080a5016a091c00480e900b6) (ReplayFast.packedGroup 6 0x4bc10d807280af1e743d180eb05fe1bfc054938d0f4e10dc02b806d0d6610f2054c6230739028607587a70b3a23e204bc04901d60ff4a5480d2811f244408881d081030844a34407d800e199203cc08d00dd01ce150807480df063c023813e80d31fdc0e340658dfe01a404686a300ca1d4c9d14069833a019637f87fb00de3044034806f0cc601943cc86ff0ff61ebc376807306de0b040a28085025901be37f896313be0234351406580de258c046806480df1bfc3fd8c1100ca01a604686210369019662080ea80b70dd41f34039811a00e202cc08d2b7d015640d80ea806f039c25c8036809f220c004401b8d52006a014c0150335007e30881bc803b2684a228e3a8023007c00e82e9002202340478067000e20ac15c86110566280c070836b0bb60334014801d01be038c08482ef00fa0192017d63f261500a60478007041e20ac008808d057222ec0d38001011e176c6608748803f007c008c01d05de00740038029027201e404783c30bb60f4cbcb93010022037c07c87c90f8e0194071811f021257740b580f0805704fc160402985d20072008c0112f2e016a011c0a30581007600e808f0bb6008c179804e804700741798007019a023c00e8023005601544b0801d000e0334011802b00aa023c014833f019d00ae328866d04ce4a12014c0590046081400380cd003a0d9c32887f1011e0b2c2c788f511e203d42d588910f721c5402a802906d6112c460808105f205dc1d2838c803b00745f584c900dd00762ed808e800f001c4e7808e800f0074046802b000e063c160400780d2001c4e7802f003a0dbc19394f7041501a64e7801d011a048a003c9cf003a0234091801d00ce00ac3cc802f011a0dbc05082c1063e2b3437987050636052c06882b9000e491c154814f03260b8c36b81ed036e184c3c98492805700ac03489cf003a0234aec80a106de00bc39982b91fc2025c15480671b1e43148e796a91379025e193944129ee07fa034c01d011a57641b7802b139e00bc06e87fb0dfe113c4f986a32c2a264c3b683270152059c04b9352805700bc00e808d005601a2054d2470c7651acb3582e280d304fc0aa402f805e00740468b08805f273c00e802f011a113c05d873300020234aca955900061a348fd84af243100be1ec801d003f0234b58401d80020074a9880a90e4a00bc3798703000e072c00f8069003a0fc44e780b512c600049f989f901ba03640f78fea815301a40178703003a02a492380b128d61d1440092fe816355a43ae8b7105520662054c01d0002052c692802e80d30074978402f82ae007600e802f005604840348ce113220ae2034c01d005e0c7415382a5037a060c0f18b9e807b045409f402f803a273c01e80a905520a9419487050186363c01781f7001253cc00080b50c7601a2054c03d000249541378148807b0ca458c89cf0c461bcc37f80070582274c00081bb01ba27e405a401d864202f44e7802b01520c8c31186f3007a001c062825f03ce0074094829b000202c205ec6ff064502a658c89cf01520b02058c1310032050c11880bc815300ac09886211322274c08586d700020b7c13580b102860a6c05e409788f600ba025cd2708f2119c883401f801e24f400f829e807f0b5c46b403b811a03ac9c6810f01d64e3405187fd0e164afc37f86f70e120084033926b1106174c0ef818b01aa00da010c799004100ce019803f007500de02580e7094e00da010c08d057203ec05186ff0dee1c24033808d015207c4010879d0f460c440b9872f0552054418980ea804302a407480fb06361bfc37b870900ce023409e87c728061dc401085db023a0a4c3e14021a82202a438486f703e2025c169810d0042058209ec08d0f5a1ff4075411d821a00841bf40fb8e160c6c37b870900ce4c4c3b9899b128e05b40f280fb027a276c31f855d05a5025e36d8311023a025c20e82d282a3043c30882b908460a4a0a6d4470a42455a0a5c11900110526a41800880bb019c3a5401b803626da002c00500b901160028044828b00143374141800a050209fc005287d014e00d805281f3001407c4137803604da09ec01b04d902f600280bc827700140a540d3800a034a097c005061d04a600d8342824f00140e44123800a0caa08ec01b037d044e00d82d4821f00141de40e5800a0392085c00507b9025e00d809681cf00140734109800a11ba05dc0050175041e0029476820b00143bb4103800a0ea2080c00507ad03fe002818481f7006c21640f7800a0e6a07ac005041103c6002873081df006c21440ed800a0b6a075c005038503a6002970a81c7001459040e1800a146206fc005165d009e002802681bb001452040db800a33ca06cc0051a75035600d8e52819f001453940cd800a282a063c01b186d02e600293c2816b001455d40b3800a37c2058c01b12a902b600288ce814b001462640a3800a49da04ec00505f5026e00d85e681330014b3c4095800a488a045c01b12850226002929a810f0014a324085800a08ba041c01b10d902060028a6280f300144a7406f800a2932032c0051475016e0028a5280b3001451e4055800a2982028c00514d1013e0028a6e8087001452a4037800a2a7a01ac00514cd00c60028ab4805300145364023800a2892008ca5f000b004408380cf006200a4071802300220014184870d0df2))) (q (ReplayFast.packedGroup 6 0x8940204033919a520a012c0150043008414c80ed0112017c0808105020e039416087030de60c8401280eb0b8e0e4c4008236800f001c00840218522008200bc2c3002d00be16184f2805b016c01a401b803600d2015c093006900a61f28034804f51ac01a4023abb200d2000c0012a69007e9308034803b0b5c01a4019855200d2008c0012159003600090d0800b1aac01a4003a1ce0006006800101d6000c2b98001011a00dc0888010800300340008005006e032a002c011000a00dc018805d064d0046000800d801a001400c8011005a0c8a00cc00d00320b0401b828f008e00f200cc00d000a0c82008c00d006e0a62006c08d006200440469179001a00dc00e8067009d004600c80790021006600c847904b600dc00680332ac6217c45c8019003a019c44194e28033003401b8fef0032096c01b800d0066558c42f88b908f21864185401d800a0c9a00cc0050032019c1934019801a479400686b522ad00460aa800d811a00c4002807700fd00160028097001a0014009803700fe0444000400d800a025c0028013006e01fc14c4005803e0034008801906360c6404695d929ee14c400e800d0022006418d8319043a00dc046861b02d22174486825b00fa001407e803a803f007400680110032096c1b78664803b0034008801906360c6412d80370e8a00ac95b814a8033096c01b811104d618f400e88250c220b0415c80190186197a00cc0b906510046000801f0636023430d800d00220a241b6837b06325764a7b8acf001a51ac161803705460c5c00c8e5500a2520ca14401f8022003401b828f048e007c3678623005a2af471d401f80220ca4090800d006e0a3c122800f003e029c00d80288023000401b8299011a0034aec803705320c6418d800d1d6253dc5678531011a18340b4885d121a18b414982b9007e1afc03180272d521eac9388b54801b0034046803706360c6430d816910ba24340118011288e00ac017803b811a45e401b91490cca000439982c904c100aea238037138a00dca1481af0001008e006831b0632096c01180090299008e006837b06ee0db417c80370046192c00b8044804700dc1208118802f027404a80a50fde3d6a006c00d002e007601b805500020ca4135811110de209408a4017801a005c01b828f053204540758ac10051005e01b8299065200b4311828f0c7a0034026801700ae02bc15c4017868e0d1404d80ef01920aba006c00d0022005c18e801d0cca00dc047401d801a005c18e806502ae15cc00b8023003d005e00680550651003601b800d063a0a64147863d0d9e188c71d802d057200ec05f400d806e0a64147863d009609640068017005200aa00bc037051e0a6431e8259065204840bd8017003a028c15b401d815e007417e404b865200dc1478299060a09240258029003d015e12c801d00325d5202ac0370002044443786230cc1009e00480eb22f2000c0134043800e049201bc03700865cf40184043806e0054083812700be05542d2403780860234075803700fe026415c806d00e20184040837c80a702641604051adce2194ac7404381d6000c00a8615000203b404485a50202017c0128117163204ac12c402585821cdc02c975480431d14000c7490bb600042608001098e306a000c0430002008400380448043014409c805300aa1994021802500ae008406c91ce80af04e402880530086009433280db239d01560298011000201140214053898e056a028c0030e9100d601a8051098e31aa028c051006b130425c80348077176419440398bb20ae2009d5190026019c05580be8027004ca8783288027004c92a8102804f1a340134013aa1e004c033837902fe1992009c0130c4a546401d976b051e00e201dc52301d5004ea878813065200ec73694eb0c4a274c0ed8813072e004c94586cf0a3a022c36c81371af100ee31289d3007600b40ed88130c7a54640c88dff057500ee40981db2a1e0c94a8c862513a600ec182804b96c603aa01dc81303b630e431e8565006d00e66088052806301bc16040258e660492010c18129161f4c92b830d054a231c67080d113f50016033807d094a0012001c00300ca023402a85990b4e323c0ac803903ae009425c95ec80071664025879d0b4e0084031938d023601942b785430ffa03cc05685db0062015c00181472bba00ec03f400382761fdc03180f3026a000c651838f196d015e09d81350e121bdc36e800306ca027c3f98dd71156228c06083870e221efc424887303a6073463981a30116249405b82bd0536551c16895a318a100c608d8135000600c2025c5990b4e00840318003271a046c032856f0a8622f407981350bb600c609d8075081200c4255806880434e3401080570282012a02bc7fd0f521dbc2a18e350b9d012e3fe80210f5216642d3938d206202140a28ac90c360c9c1949353067a183c0258da509720242010c599004200da013c0271a91011602b89c5008a588202bd69b00ae01ec039969b00ae0dec1ec4073ad361894055976a80af45842198fc8804300842d380ea804302843d380eb0042015c17f80091031015e9c6859d0dfe15bc36e80631a8e350c08d87ef01e604d40608ca52caa350439781130621008607587a700ae0b0437f87a30f3a02a48e782ff00160e0c9c680a10f4e028c2138021028a01b440d8d330fc6) (q (ReplayFast.packedGroup 3 0x54000c001000a0a64046803080030044004800501ee0002002c005000e04cc00283290512001c005819b0546004c325817f06da00440049483064e0be400b8023004e00a4a7b815d062d002e00a800580220024005829905260db444196b7005e01ac73694eb0cd6001400e80190056007c03f80490166020c1fe80c703524ffc8c1400b801600440048b0b000610dc006400b8022002400580ff0001002e008800900160184194808d00a5001e003801b0012004200dc37b0042004c019801b005a03ac0128035051d00ce010865b0cb2004c04382c51c7600cc4008725060600e45b14033802a00cc1474035a906) (ReplayFast.packedGroup 1 0x5000e00043328002800b0004008804300110006000801300220024002800f000e002c0cd94830582184406b813e8017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37978 : (runProg 6 (evenMask 217) (s37978,get4 s37978 0) p37978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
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
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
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
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h40 h44 h56 h76 h82 h86 h88 h90 h94 h100 h102 h108 h120
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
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
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u104 := (R u40 Z2030 40)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37978 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3296 127),Z6873,(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z4622,(R (R Z7809 u44 44) u108 108),(R u15 Z763 15)⟩,⟨(R Z1762 u100 100),Z5247,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2536 113),Z6018,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z164,Z3559,(R (R Z7165 u44 44) u108 108),Z164⟩,⟨Z989,Z4834,Z989,Z989⟩,⟨(R u40 Z1940 40),(R Z5480 u102 102),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2743 113),(R Z6223 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z390,Z3773,(R Z7321 u94 94),Z390⟩,⟨(R Z1257 u26 26),(R Z4980 u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2142,(R (R Z5708 u100 100) u102 102),Z2142,Z2142⟩,⟨Z3005,(R Z6519 u94 94),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z647 79),(R Z4153 u102 102),(R Z7564 u88 88),(R u79 Z647 79)⟩,⟨Z1447,Z5115,Z1447,Z1447⟩,⟨Z2357,(R Z5798 u102 102),Z2357,Z2357⟩,⟨Z3177,Z6694,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3355,(R (R Z6948 u88 88) u94 94),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4733 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5273 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2568 113),Z6078,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3613,(R (R Z7203 u82 82) u88 88),(R u1 Z207 1)⟩,⟨(R Z1046 u22 22),(R Z4861 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2029,Z5604,Z2029,Z2029⟩,⟨(R u63 Z2826 63),Z6314,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R Z7407 u88 88),(R u65 Z440 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5007 u76 76),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2172,Z5726,Z2172,Z2172⟩,⟨(R u127 Z3049 127),Z6566,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z692,(R Z4330 u100 100),Z7657,Z692⟩,⟨Z1503,Z5147,Z1503,Z1503⟩,⟨Z2380,Z5826,Z2380,Z2380⟩,⟨Z3214,Z6745,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3439,(R (R Z7039 u82 82) u88 88),(R u65 Z62 65)⟩,⟨Z941,Z4756,Z941,Z941⟩,⟨Z1874,Z5296,Z1874,Z1874⟩,⟨(R u113 Z2633 113),Z6134,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3661,(R (R Z7238 u82 82) u94 94),(R Z272 u22 22)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),Z4881,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨(R u56 (R u40 Z2046 40) 56),Z5639,(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R u49 Z2920 49),(R Z6386 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z492,Z3881,(R Z7511 u88 88),Z492⟩,⟨Z1375,(R (R Z5027 u76 76) u102 102),Z1375,Z1375⟩,⟨Z2230,(R (R Z5755 u100 100) u102 102),Z2230,Z2230⟩,⟨(R Z3095 u44 44),(R (R Z6611 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z721 u94 94),Z4511,(R Z7696 u94 94),(R Z721 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5166,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5864,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),Z6790,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,Z7131,(R u65 Z118 65)⟩,⟨Z973,Z4800,Z973,Z973⟩,⟨Z1923,Z5457,Z1923,Z1923⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z6184 u82 82),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z334 79),Z3724,(R Z7270 u82 82),(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),(R Z4920 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2109,(R Z5671 u100 100),Z2109,Z2109⟩,⟨Z2977,Z6442,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z556 79),Z4020,(R (R (R Z7534 u44 44) u88 88) u108 108),(R u79 Z556 79)⟩,⟨Z1411,Z5058,Z1411,Z1411⟩,⟨Z2338,(R Z5775 u100 100),Z2338,Z2338⟩,⟨Z3124,Z6667,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z745 79),(R Z4564 u100 100),Z7758,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5210,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2511 49),(R Z5974 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3317,(R (R Z6877 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z767 15),Z4636,(R (R Z7834 u44 44) u108 108),(R u15 Z767 15)⟩,⟨Z1771,Z5254,Z1771,Z1771⟩,⟨(R u113 Z2540 113),Z6026,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z179,Z3575,Z7170,Z179⟩,⟨Z1005,(R Z4839 u100 100),Z1005,Z1005⟩,⟨Z1944,Z5492,Z1944,Z1944⟩,⟨(R u56 Z2756 56),(R Z6230 u82 82),(R u56 Z2756 56),(R u56 Z2756 56)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3810,(R (R Z7357 u44 44) u108 108),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1264 90),(R Z4986 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2146,(R Z5712 u100 100),Z2146,Z2146⟩,⟨(R u90 Z3009 90),Z6538,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z658 79),Z4164,(R (R Z7623 u44 44) u108 108),(R u79 Z658 79)⟩,⟨Z1468,Z5127,Z1468,Z1468⟩,⟨Z2361,(R Z5803 u102 102),Z2361,Z2361⟩,⟨Z3195,Z6703,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,(R Z6955 u88 88),(R u65 Z34 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4739 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1817,(R Z5278 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2573 113),(R (R Z6084 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3617,(R (R Z7207 u82 82) u88 88),(R u65 Z226 65)⟩,⟨(R u86 Z1053 86),(R Z4867 u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u40 Z2034 40),(R Z5612 u100 100),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z2850 127),Z6343,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3861,(R (R Z7490 u88 88) u94 94),(R u65 Z449 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R Z5013 u76 76) u100 100),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2182,Z5734,Z2182,Z2182⟩,⟨(R u127 Z3057 127),(R (R Z6582 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z696,Z4350,(R (R Z7673 u44 44) u108 108),Z696⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5151 u100 100),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2387,Z5831,Z2387,Z2387⟩,⟨(R Z3225 u94 94),(R (R Z6750 u82 82) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3456,(R Z7085 u88 88),(R u65 Z68 65)⟩,⟨Z951,Z4760,Z951,Z951⟩,⟨Z1892,Z5308,Z1892,Z1892⟩,⟨Z2645,(R (R Z6150 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u86 Z281 86),Z3670,(R (R Z7245 u82 82) u94 94),(R u86 Z281 86)⟩,⟨Z1135,Z4889,Z1135,Z1135⟩,⟨(R u56 (R u40 Z2050 40) 56),(R Z5653 u100 100),(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨(R u113 Z2940 113),(R Z6398 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z504 90),Z3886,(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R u90 Z504 90)⟩,⟨Z1388,(R Z5032 u76 76),Z1388,Z1388⟩,⟨(R Z2238 u108 108),(R (R Z5760 u100 100) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3101,Z6619,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z727 15),(R Z4518 u102 102),(R (R (R Z7718 u44 44) u94 94) u108 108),(R u15 Z727 15)⟩,⟨Z1628,Z5173,Z1628,Z1628⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5899 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3517,Z7135,(R u65 Z129 65)⟩,⟨Z977,(R Z4804 u102 102),Z977,Z977⟩,⟨(R u40 Z1928 40),Z5463,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2700,(R Z6198 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z343 79),Z3739,(R (R (R Z7285 u44 44) u82 82) u108 108),(R u79 Z343 79)⟩,⟨(R u56 Z1189 56),(R Z4926 u76 76),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2116,(R Z5676 u102 102),Z2116,Z2116⟩,⟨(R Z2989 u26 26),(R (R Z6473 u44 44) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z579,(R Z4062 u76 76),(R Z7542 u88 88),Z579⟩,⟨(R Z1416 u26 26),(R Z5063 u100 100),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2344,(R Z5782 u100 100),Z2344,Z2344⟩,⟨(R u63 Z3128 63),(R (R Z6675 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4574 u100 100),(R (R Z7762 u44 44) u108 108),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5215,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z5990,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 (R u56 Z3266 56) 63),(R Z6838 u94 94),(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,(R Z6901 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),Z4659,Z7840,(R u79 Z788 79)⟩,⟨Z1775,Z5260,Z1775,Z1775⟩,⟨(R u49 Z2544 49),Z6042,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3589,(R (R (R Z7183 u44 44) u82 82) u108 108),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4852,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2015,Z5587,Z2015,Z2015⟩,⟨(R u86 Z2788 86),Z6264,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u1 Z414 1),Z3828,Z7374,(R u1 Z414 1)⟩,⟨(R u90 Z1271 90),(R (R Z4993 u76 76) u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2156,(R Z5717 u102 102),Z2156,Z2156⟩,⟨Z3018,(R (R Z6550 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z671,(R Z4214 u100 100),(R Z7640 u94 94),Z671⟩,⟨Z1490,Z5134,Z1490,Z1490⟩,⟨Z2365,(R Z5809 u102 102),Z2365,Z2365⟩,⟨Z3199,Z6721,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3412,Z6993,(R u1 Z38 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4744 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u40 Z1824 40),(R Z5283 u102 102),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2597 49),Z6096,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3632,(R (R Z7212 u82 82) u88 88),(R u65 Z238 65)⟩,⟨Z1063,(R Z4871 u102 102),Z1063,Z1063⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z5619 u102 102),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u56 Z2863 56),(R Z6362 u88 88),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z459,Z3868,(R Z7502 u88 88),Z459⟩,⟨Z1355,(R (R Z5017 u76 76) u100 100),Z1355,Z1355⟩,⟨(R Z2186 u108 108),Z5739,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3068,Z6590,Z3068,Z3068⟩⟩,⟨⟨Z706,(R Z4432 u100 100),(R (R Z7681 u44 44) u108 108),Z706⟩,⟨Z1553,(R Z5156 u100 100),Z1553,Z1553⟩,⟨(R Z2396 u102 102),Z5849,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R Z3229 u94 94),(R (R (R Z6759 u44 44) u82 82) u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3463,(R (R Z7113 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z964,Z4772,Z964,Z964⟩,⟨Z1897,(R Z5434 u102 102),Z1897,Z1897⟩,⟨(R u56 Z2665 56),Z6158,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u86 Z290 86),Z3697,(R (R (R Z7252 u44 44) u82 82) u108 108),(R u86 Z290 86)⟩,⟨Z1153,Z4894,Z1153,Z1153⟩,⟨Z2086,Z5659,Z2086,Z2086⟩,⟨(R u113 Z2952 113),Z6414,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3990,(R Z7522 u88 88),(R u15 Z517 15)⟩,⟨Z1393,(R Z5040 u76 76),Z1393,Z1393⟩,⟨Z2300,(R Z5766 u100 100),Z2300,Z2300⟩,⟨Z3112,Z6628,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z734 15),Z4524,(R (R (R Z7725 u44 44) u94 94) u108 108),(R u15 Z734 15)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5178,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2496,Z5943,Z2496,Z2496⟩,⟨(R u127 Z3253 127),Z6815,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z150,Z3525,(R (R Z7147 u44 44) u108 108),Z150⟩,⟨Z981,Z4811,Z981,Z981⟩,⟨Z1932,(R Z5469 u100 100),Z1932,Z1932⟩,⟨(R u49 Z2718 49),(R Z6204 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z356,Z3758,(R Z7292 u82 82),Z356⟩,⟨(R u56 Z1200 56),(R Z4930 u76 76),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2125,Z5691,Z2125,Z2125⟩,⟨Z2994,Z6478,Z2994,Z2994⟩⟩,⟨⟨(R Z589 u44 44),(R Z4090 u76 76),(R Z7553 u88 88),(R Z589 u44 44)⟩,⟨Z1425,Z5071,Z1425,Z1425⟩,⟨Z2349,(R Z5789 u102 102),Z2349,Z2349⟩,⟨(R u127 Z3153 127),(R (R Z6680 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4586 u100 100),Z7767,(R u79 Z754 79)⟩,⟨Z1733,Z5235,Z1733,Z1733⟩,⟨(R u113 Z2528 113),Z5999,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),Z6845,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3333,(R Z6909 u82 82),(R u65 Z25 65)⟩,⟨(R Z810 u76 76),Z4680,(R (R Z7846 u44 44) u108 108),(R Z810 u76 76)⟩,⟨Z1788,Z5267,Z1788,Z1788⟩,⟨(R u49 Z2548 49),Z6062,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3595,(R (R Z7188 u82 82) u88 88),(R u1 Z195 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4857,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2024 u104 104),(R Z5598 u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 (R u56 Z2808 56) 63),(R Z6294 u88 88),(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3842,(R (R Z7390 u44 44) u108 108),(R u1 Z424 1)⟩,⟨(R u90 Z1317 90),(R Z5001 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2168,(R Z5721 u102 102),Z2168,Z2168⟩,⟨(R u63 Z3031 63),Z6558,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z688,Z4318,(R (R Z7647 u44 44) u108 108),Z688⟩,⟨(R Z1495 u94 94),Z5141,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2369,(R Z5816 u102 102),Z2369,Z2369⟩,⟨Z3203,Z6738,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3432,(R (R Z7027 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z926,(R Z4750 u76 76),Z926,Z926⟩,⟨(R u40 Z1831 40),Z5288,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2622 113),(R Z6114 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z262,Z3639,(R (R (R Z7222 u44 44) u82 82) u108 108),Z262⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),Z4876,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5624 u102 102),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u56 (R u40 Z2875 40) 56),(R Z6378 u88 88),(R u56 (R u40 Z2875 40) 56),(R u56 (R u40 Z2875 40) 56)⟩⟩,⟨⟨(R Z483 u26 26),Z3876,(R (R (R Z7507 u44 44) u88 88) u108 108),(R Z483 u26 26)⟩,⟨Z1364,(R (R Z5022 u76 76) u102 102),Z1364,Z1364⟩,⟨(R Z2211 u44 44),Z5749,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3086,Z6598,Z3086,Z3086⟩⟩,⟨⟨Z715,Z4454,(R (R (R Z7692 u44 44) u94 94) u108 108),Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5160 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2400 u102 102),Z5856,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3237 63),Z6775,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3489,(R (R (R Z7123 u44 44) u94 94) u108 108),(R u1 Z104 1)⟩,⟨Z969,Z4777,Z969,Z969⟩,⟨(R Z1918 u102 102),(R Z5445 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2682,(R Z6174 u82 82),Z2682,Z2682⟩⟩,⟨⟨(R u15 Z309 15),Z3708,(R Z7256 u82 82),(R u15 Z309 15)⟩,⟨Z1168,(R (R Z4912 u76 76) u102 102),Z1168,Z1168⟩,⟨Z2093,(R Z5664 u100 100),Z2093,Z2093⟩,⟨(R u113 Z2958 113),(R (R Z6431 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4012 u100 100),(R Z7527 u88 88),(R u15 Z531 15)⟩,⟨Z1401,(R Z5049 u76 76),Z1401,Z1401⟩,⟨Z2327,(R Z5770 u100 100),Z2327,Z2327⟩,⟨(R Z3120 u108 108),Z6658,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4555 u100 100) u102 102),(R (R Z7736 u44 44) u108 108),(R u15 Z741 15)⟩,⟨(R Z1657 u88 88),Z5188,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2504 u104 104),Z5959,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3257 127),(R (R Z6824 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z160,Z3547,Z7159,Z160⟩,⟨Z985,(R Z4828 u100 100),Z985,Z985⟩,⟨(R u40 Z1936 40),(R Z5475 u102 102),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2732 113),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u40 Z366 40),Z3763,(R (R (R Z7315 u44 44) u88 88) u108 108),(R u40 Z366 40)⟩,⟨Z1235,(R Z4955 u76 76),Z1235,Z1235⟩,⟨Z2134,Z5700,Z2134,Z2134⟩,⟨(R u90 Z3001 90),(R Z6494 u94 94),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z622 15),Z4130,(R (R (R Z7559 u44 44) u88 88) u108 108),(R u15 Z622 15)⟩,⟨(R u90 Z1433 90),(R Z5092 u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2353,(R Z5794 u102 102),Z2353,Z2353⟩,⟨(R u127 Z3164 127),(R (R Z6686 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4596 u102 102),(R (R Z7788 u44 44) u108 108),(R u15 Z759 15)⟩,⟨Z1737,Z5239,Z1737,Z1737⟩,⟨(R u113 Z2532 113),(R (R Z6011 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3274 63),Z6853,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3297 127),(R (R Z6874 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z4626,(R (R Z7810 u44 44) u108 108),(R u15 Z764 15)⟩,⟨(R Z1763 u102 102),(R Z5248 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2537 113),Z6019,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z165,Z3560,(R (R Z7166 u44 44) u108 108),Z165⟩,⟨Z990,Z4836,Z990,Z990⟩,⟨Z1941,Z5481,Z1941,Z1941⟩,⟨(R u113 Z2744 113),(R Z6226 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3774,(R (R Z7338 u44 44) u108 108),(R Z400 u88 88)⟩,⟨(R Z1259 u26 26),(R (R Z4981 u76 76) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2143,(R Z5709 u100 100),Z2143,Z2143⟩,⟨(R u90 Z3006 90),(R Z6522 u94 94),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4154 u102 102),(R (R Z7573 u44 44) u108 108),(R u79 Z648 79)⟩,⟨Z1452,(R Z5118 u102 102),Z1452,Z1452⟩,⟨Z2358,(R Z5800 u102 102),Z2358,Z2358⟩,⟨Z3188,Z6695,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3357,(R Z6949 u88 88),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4734 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1813 u100 100),(R Z5275 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2569 113),Z6080,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3614,(R (R (R Z7204 u82 82) u88 88) u94 94),(R u1 Z213 1)⟩,⟨(R Z1048 u22 22),(R Z4863 u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 Z2031 40),Z5606,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u127 Z2846 127),Z6328,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3858,(R Z7412 u94 94),(R u65 Z441 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5008 u76 76),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2179,Z5727,Z2179,Z2179⟩,⟨(R u127 Z3050 127),Z6570,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z693,(R Z4332 u100 100),(R (R Z7662 u44 44) u108 108),Z693⟩,⟨Z1504,(R (R Z5148 u100 100) u102 102),Z1504,Z1504⟩,⟨Z2381,Z5827,Z2381,Z2381⟩,⟨Z3215,Z6747,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,(R Z7043 u82 82),(R u65 Z63 65)⟩,⟨Z948,Z4757,Z948,Z948⟩,⟨Z1879,Z5297,Z1879,Z1879⟩,⟨(R u113 Z2634 113),Z6138,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3663,(R (R Z7240 u82 82) u94 94),(R Z273 u22 22)⟩,⟨Z1129,Z4882,Z1129,Z1129⟩,⟨(R u56 (R u40 Z2047 40) 56),Z5645,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u49 Z2921 49),(R Z6387 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u90 Z495 90),Z3882,(R (R Z7512 u88 88) u94 94),(R u90 Z495 90)⟩,⟨Z1376,(R (R Z5028 u76 76) u102 102),Z1376,Z1376⟩,⟨Z2235,(R (R Z5756 u100 100) u102 102),Z2235,Z2235⟩,⟨(R Z3096 u44 44),(R (R Z6612 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4514 u100 100),(R (R (R Z7700 u44 44) u94 94) u108 108),(R Z722 u94 94)⟩,⟨Z1606,Z5167,Z1606,Z1606⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5865,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),(R Z6794 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3498,(R (R Z7132 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z974,Z4801,Z974,Z974⟩,⟨(R u40 Z1925 40),Z5458,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2697 u100 100),(R Z6186 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u79 Z335 79),Z3733,(R (R (R Z7278 u44 44) u82 82) u108 108),(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),(R Z4922 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2110,(R Z5673 u102 102),Z2110,Z2110⟩,⟨Z2979,Z6444,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z557 79),Z4022,(R Z7535 u88 88),(R u79 Z557 79)⟩,⟨Z1412,Z5060,Z1412,Z1412⟩,⟨Z2339,(R Z5778 u100 100),Z2339,Z2339⟩,⟨(R u63 Z3125 63),Z6668,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4568 u100 100),(R (R Z7759 u44 44) u108 108),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5211,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2514 49),Z5978,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),(R Z6835 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3318,Z6878,(R u1 Z18 1)⟩,⟨(R u15 Z768 15),Z4646,(R (R Z7835 u44 44) u108 108),(R u15 Z768 15)⟩,⟨Z1772,Z5257,Z1772,Z1772⟩,⟨Z2541,Z6030,Z2541,Z2541⟩⟩,⟨⟨(R Z188 u76 76),Z3578,(R (R Z7174 u82 82) u88 88),(R Z188 u76 76)⟩,⟨Z1006,(R Z4840 u102 102),Z1006,Z1006⟩,⟨Z1977,Z5501,Z1977,Z1977⟩,⟨Z2761,Z6236,Z2761,Z2761⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3813,Z7359,(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1265 90),(R Z4987 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2153,(R Z5713 u100 100),Z2153,Z2153⟩,⟨(R u90 Z3010 90),Z6539,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z659 79),Z4174,(R (R Z7624 u44 44) u108 108),(R u79 Z659 79)⟩,⟨Z1469,(R Z5128 u100 100),Z1469,Z1469⟩,⟨Z2362,(R Z5805 u102 102),Z2362,Z2362⟩,⟨Z3196,Z6706,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z35,Z3376,(R (R Z6977 u44 44) u108 108),Z35⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4740 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u40 Z1819 40),(R Z5279 u102 102),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2575 113),Z6090,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3618,(R (R Z7209 u82 82) u88 88),(R u65 Z227 65)⟩,⟨(R u86 Z1057 86),(R Z4868 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 Z2035 40),(R Z5613 u100 100),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u127 Z2852 127),(R Z6350 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3863,(R Z7491 u88 88),(R u65 Z450 65)⟩,⟨Z1341,(R (R Z5014 u76 76) u100 100),Z1341,Z1341⟩,⟨(R Z2183 u108 108),Z5736,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z6583 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z697,Z4354,(R (R Z7678 u44 44) u108 108),Z697⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5152 u100 100),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2390,Z5833,Z2390,Z2390⟩,⟨(R Z3226 u94 94),(R Z6752 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,(R (R (R Z7090 u44 44) u88 88) u108 108),(R u65 Z70 65)⟩,⟨Z952,Z4762,Z952,Z952⟩,⟨Z1893,Z5309,Z1893,Z1893⟩,⟨Z2647,(R (R Z6151 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨Z284,Z3689,(R (R Z7246 u82 82) u94 94),Z284⟩,⟨Z1141,Z4890,Z1141,Z1141⟩,⟨(R u40 Z2052 40),(R Z5654 u102 102),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u113 Z2943 113),(R Z6406 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3978,(R (R Z7518 u88 88) u94 94),(R u90 Z505 90)⟩,⟨Z1389,(R Z5034 u76 76),Z1389,Z1389⟩,⟨(R Z2240 u108 108),(R Z5761 u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3106,Z6622,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z730 15),(R Z4519 u102 102),(R Z7721 u94 94),(R u15 Z730 15)⟩,⟨Z1629,Z5174,Z1629,Z1629⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5915,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6803 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,Z7136,(R u65 Z130 65)⟩,⟨Z978,Z4806,Z978,Z978⟩,⟨Z1929,(R (R Z5464 u100 100) u102 102),Z1929,Z1929⟩,⟨(R u49 Z2706 49),(R Z6199 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3741,(R (R (R Z7286 u44 44) u82 82) u108 108),(R u79 Z344 79)⟩,⟨Z1190,(R (R Z4927 u76 76) u100 100),Z1190,Z1190⟩,⟨Z2119,(R Z5678 u102 102),Z2119,Z2119⟩,⟨(R Z2990 u26 26),(R (R Z6474 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z586,(R (R Z4082 u76 76) u100 100),(R Z7543 u88 88),Z586⟩,⟨(R u90 Z1421 90),(R Z5064 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2345,(R Z5784 u100 100),Z2345,Z2345⟩,⟨(R u63 Z3140 63),(R (R Z6676 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4576 u100 100),Z7763,(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5218,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),Z5991,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),Z6839,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R (R Z6903 u82 82) u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z792 79),Z4660,(R (R Z7843 u44 44) u108 108),(R u79 Z792 79)⟩,⟨Z1785,Z5261,Z1785,Z1785⟩,⟨(R u49 Z2545 49),(R Z6046 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3591,(R Z7184 u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4853,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2016,(R Z5589 u102 102),Z2016,Z2016⟩,⟨(R u86 Z2797 86),Z6272,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u1 Z415 1),Z3829,Z7375,(R u1 Z415 1)⟩,⟨Z1273,(R Z4995 u76 76),Z1273,Z1273⟩,⟨(R Z2159 u44 44),(R Z5718 u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3023 63),(R (R Z6551 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z676,(R Z4216 u100 100),(R Z7641 u94 94),Z676⟩,⟨Z1491,Z5136,Z1491,Z1491⟩,⟨Z2366,(R Z5810 u102 102),Z2366,Z2366⟩,⟨Z3200,(R (R Z6726 u44 44) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R (R Z6996 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z917,(R Z4746 u76 76),Z917,Z917⟩,⟨(R u40 Z1825 40),(R Z5284 u102 102),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2598 49),Z6098,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3633,(R (R Z7213 u82 82) u88 88),(R u65 Z239 65)⟩,⟨Z1075,(R Z4872 u102 102),Z1075,Z1075⟩,⟨(R u40 Z2039 40),(R Z5620 u102 102),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u56 (R u40 Z2871 40) 56),(R Z6363 u88 88),(R u56 (R u40 Z2871 40) 56),(R u56 (R u40 Z2871 40) 56)⟩⟩,⟨⟨Z460,Z3873,(R Z7503 u88 88),Z460⟩,⟨Z1356,(R (R Z5019 u76 76) u100 100),Z1356,Z1356⟩,⟨Z2187,Z5745,Z2187,Z2187⟩,⟨Z3071,Z6591,Z3071,Z3071⟩⟩,⟨⟨Z708,(R Z4434 u102 102),Z7685,Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5157 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2397,Z5852,Z2397,Z2397⟩,⟨(R u63 Z3232 63),(R Z6760 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,Z7114,(R u1 Z91 1)⟩,⟨Z965,Z4773,Z965,Z965⟩,⟨Z1911,Z5439,Z1911,Z1911⟩,⟨(R u56 Z2666 56),Z6159,(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨(R Z295 u102 102),Z3699,(R Z7253 u82 82),(R Z295 u102 102)⟩,⟨Z1154,(R Z4906 u76 76),Z1154,Z1154⟩,⟨Z2087,Z5661,Z2087,Z2087⟩,⟨(R u113 Z2953 113),Z6416,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3992,(R Z7523 u88 88),(R u15 Z518 15)⟩,⟨Z1394,(R Z5041 u76 76),Z1394,Z1394⟩,⟨Z2318,(R Z5767 u100 100),Z2318,Z2318⟩,⟨Z3115,(R (R Z6654 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z735 15),Z4538,(R (R (R Z7726 u44 44) u94 94) u108 108),(R u15 Z735 15)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5179,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R (R Z2501 u104 104) u108 108),Z5947,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3254 127),(R Z6818 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z156,Z3536,Z7148,Z156⟩,⟨Z982,Z4812,Z982,Z982⟩,⟨Z1933,(R Z5471 u100 100),Z1933,Z1933⟩,⟨(R u49 Z2719 49),(R Z6210 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z359,Z3759,(R Z7308 u88 88),Z359⟩,⟨(R u56 Z1201 56),(R Z4933 u76 76),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2130,Z5692,Z2130,Z2130⟩,⟨(R u90 Z2995 90),Z6482,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4095 u76 76),(R Z7556 u88 88),(R Z590 u44 44)⟩,⟨Z1427,Z5072,Z1427,Z1427⟩,⟨Z2350,(R Z5790 u102 102),Z2350,Z2350⟩,⟨(R u127 Z3154 127),(R (R Z6682 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4588 u100 100),Z7768,(R u79 Z755 79)⟩,⟨Z1734,Z5236,Z1734,Z1734⟩,⟨(R u113 Z2529 113),Z6006,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),Z6846,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,(R (R (R Z6912 u44 44) u82 82) u108 108),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4694,(R (R Z7847 u44 44) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1791,(R (R Z5268 u100 100) u102 102),Z1791,Z1791⟩,⟨(R u49 Z2549 49),Z6066,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3596,(R Z7192 u82 82),(R u1 Z200 1)⟩,⟨Z1023,Z4858,Z1023,Z1023⟩,⟨(R Z2025 u104 104),(R Z5599 u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 (R u56 Z2811 56) 63),Z6300,(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3847,Z7395,(R u1 Z426 1)⟩,⟨(R u90 Z1318 90),(R (R Z5002 u76 76) u100 100),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2169,(R Z5723 u102 102),Z2169,Z2169⟩,⟨(R u63 Z3036 63),Z6559,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z689,Z4322,Z7649,Z689⟩,⟨(R Z1496 u94 94),Z5143,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2375,Z5817,Z2375,Z2375⟩,⟨Z3208,Z6739,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3433,(R (R Z7028 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z934,Z4751,Z934,Z934⟩,⟨Z1834,Z5290,Z1834,Z1834⟩,⟨(R u113 Z2623 113),(R Z6115 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3641,(R (R Z7227 u82 82) u94 94),(R Z268 u22 22)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4877,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u40 Z2043 40),Z5634,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u56 (R u40 Z2878 40) 56),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u56 (R u40 Z2878 40) 56),(R u56 (R u40 Z2878 40) 56)⟩⟩,⟨⟨(R Z484 u26 26),Z3878,(R Z7508 u88 88),(R Z484 u26 26)⟩,⟨Z1366,(R (R Z5023 u76 76) u102 102),Z1366,Z1366⟩,⟨(R Z2212 u44 44),Z5752,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3092 u44 44),Z6607,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4476 u100 100),(R Z7693 u94 94),(R Z718 u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5161 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2401,Z5858,Z2401,Z2401⟩,⟨(R u63 Z3238 63),Z6776,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,(R Z7124 u94 94),(R u65 Z115 65)⟩,⟨Z970,Z4780,Z970,Z970⟩,⟨(R Z1919 u102 102),Z5453,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2688,(R (R Z6178 u82 82) u88 88),Z2688,Z2688⟩⟩,⟨⟨(R u15 Z320 15),Z3716,(R (R (R Z7260 u44 44) u82 82) u108 108),(R u15 Z320 15)⟩,⟨Z1171,(R Z4914 u76 76),Z1171,Z1171⟩,⟨Z2104,(R Z5665 u100 100),Z2104,Z2104⟩,⟨Z2961,(R (R Z6432 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z550 79),(R Z4014 u102 102),(R Z7528 u88 88),(R u79 Z550 79)⟩,⟨Z1402,(R Z5052 u76 76),Z1402,Z1402⟩,⟨Z2328,(R Z5772 u100 100),Z2328,Z2328⟩,⟨(R Z3121 u108 108),Z6662,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4556 u100 100) u102 102),(R (R Z7743 u44 44) u108 108),(R u79 Z742 79)⟩,⟨Z1659,Z5189,Z1659,Z1659⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5962 u82 82),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3258 127),Z6826,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z161,Z3550,Z7162,Z161⟩,⟨Z986,(R Z4829 u102 102),Z986,Z986⟩,⟨(R u40 Z1937 40),(R Z5476 u102 102),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2733 113),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u40 Z369 40),Z3764,(R Z7316 u88 88),(R u40 Z369 40)⟩,⟨Z1251,(R (R Z4956 u76 76) u100 100),Z1251,Z1251⟩,⟨Z2135,Z5703,Z2135,Z2135⟩,⟨Z3002,(R Z6498 u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z634 15),Z4146,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u15 Z634 15)⟩,⟨(R u90 Z1435 90),(R Z5093 u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2354,(R Z5795 u102 102),Z2354,Z2354⟩,⟨(R u127 Z3165 127),(R (R Z6687 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4606 u102 102),(R (R Z7789 u44 44) u108 108),(R u15 Z760 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5243,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2533 113),(R (R Z6012 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3291 127),(R (R Z6858 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3300 127),(R (R Z6875 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),Z4628,Z7815,(R u15 Z765 15)⟩,⟨Z1765,(R Z5249 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2538 113),Z6022,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z167,Z3561,Z7168,Z167⟩,⟨Z995,Z4837,Z995,Z995⟩,⟨Z1942,Z5484,Z1942,Z1942⟩,⟨(R u113 Z2745 113),(R Z6227 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3794,Z7340,(R Z401 u104 104)⟩,⟨(R Z1260 u26 26),(R (R Z4982 u76 76) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2144,(R Z5710 u100 100),Z2144,Z2144⟩,⟨(R u90 Z3007 90),Z6534,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4155 u102 102),(R Z7578 u94 94),(R u79 Z656 79)⟩,⟨Z1464,Z5120,Z1464,Z1464⟩,⟨Z2359,(R Z5801 u102 102),Z2359,Z2359⟩,⟨Z3190,Z6698,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,(R Z6951 u88 88),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4736 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1814 u100 100),(R Z5276 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2570 113),(R (R Z6082 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3615,(R (R Z7205 u82 82) u88 88),(R u65 Z221 65)⟩,⟨(R u86 Z1051 86),(R Z4864 u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u40 Z2032 40),(R (R Z5608 u100 100) u102 102),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u127 Z2847 127),(R (R Z6330 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3859,(R (R Z7429 u44 44) u108 108),(R u65 Z446 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5010 u76 76),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2180,Z5728,Z2180,Z2180⟩,⟨(R u127 Z3051 127),Z6578,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z694,(R Z4334 u102 102),Z7664,Z694⟩,⟨Z1510,(R Z5149 u100 100),Z1510,Z1510⟩,⟨Z2384,Z5828,Z2384,Z2384⟩,⟨Z3217,(R Z6748 u82 82),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3452,(R (R (R Z7048 u44 44) u82 82) u108 108),(R u65 Z65 65)⟩,⟨Z949,(R Z4758 u100 100),Z949,Z949⟩,⟨Z1880,Z5299,Z1880,Z1880⟩,⟨(R u113 Z2635 113),Z6139,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z275,Z3666,(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),Z275⟩,⟨Z1130,Z4883,Z1130,Z1130⟩,⟨(R u40 Z2048 40),Z5648,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u49 Z2930 49),(R Z6390 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u90 Z502 90),Z3883,(R (R Z7513 u88 88) u94 94),(R u90 Z502 90)⟩,⟨Z1381,(R Z5030 u76 76),Z1381,Z1381⟩,⟨(R Z2236 u108 108),(R (R Z5757 u100 100) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3097 u44 44),Z6615,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4516 u100 100),(R Z7702 u94 94),(R Z723 u94 94)⟩,⟨Z1617,Z5168,Z1617,Z1617⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5868,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),(R (R Z6795 u88 88) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3500,Z7133,(R u65 Z127 65)⟩,⟨Z975,Z4802,Z975,Z975⟩,⟨(R u40 Z1926 40),Z5460,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R Z6190 u82 82) u94 94),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z340 79),Z3735,(R (R (R Z7283 u44 44) u82 82) u108 108),(R u79 Z340 79)⟩,⟨Z1181,(R Z4924 u76 76),Z1181,Z1181⟩,⟨Z2112,(R Z5674 u102 102),Z2112,Z2112⟩,⟨(R Z2987 u26 26),Z6454,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z562 u76 76),Z4024,(R Z7536 u88 88),(R Z562 u76 76)⟩,⟨Z1413,Z5061,Z1413,Z1413⟩,⟨Z2342,(R Z5779 u100 100),Z2342,Z2342⟩,⟨(R u63 Z3126 63),Z6670,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4570 u100 100),(R (R Z7760 u44 44) u108 108),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5212 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2515 49),Z5982,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R Z6836 u94 94),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,Z6881,(R u65 Z19 65)⟩,⟨(R u79 Z786 79),Z4656,(R (R Z7836 u44 44) u108 108),(R u79 Z786 79)⟩,⟨Z1773,(R Z5258 u100 100),Z1773,Z1773⟩,⟨(R u49 Z2542 49),(R Z6034 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3579,(R Z7178 u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨Z1016,(R Z4849 u100 100),Z1016,Z1016⟩,⟨(R u40 Z1978 40),Z5504,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u56 Z2767 56),Z6244,(R u56 Z2767 56),(R u56 Z2767 56)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3823,Z7360,(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1267 90),(R Z4989 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2154,(R Z5715 u100 100),Z2154,Z2154⟩,⟨(R u90 Z3011 90),Z6546,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z660 79),Z4176,(R Z7633 u94 94),(R u79 Z660 79)⟩,⟨Z1470,(R Z5129 u102 102),Z1470,Z1470⟩,⟨Z2363,(R Z5806 u102 102),Z2363,Z2363⟩,⟨Z3197,Z6710,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,(R Z6982 u94 94),(R u1 Z36 1)⟩,⟨(R Z887 u22 22),(R (R Z4741 u76 76) u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1821,(R Z5280 u102 102),Z1821,Z1821⟩,⟨(R Z2593 u82 82),Z6091,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u65 Z232 65),Z3619,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u65 Z232 65)⟩,⟨(R u86 Z1058 86),(R Z4869 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z5615 u100 100),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R Z2855 u120 120),(R Z6354 u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z452 65),Z3864,(R (R (R Z7496 u44 44) u88 88) u108 108),(R u65 Z452 65)⟩,⟨Z1343,(R (R Z5015 u76 76) u100 100),Z1343,Z1343⟩,⟨(R Z2184 u108 108),Z5737,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z6584 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z702,Z4362,(R (R Z7679 u44 44) u108 108),Z702⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5153 u100 100),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2393,Z5842,Z2393,Z2393⟩,⟨(R Z3227 u94 94),(R (R Z6753 u82 82) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3460,(R Z7091 u88 88),(R Z87 u82 82)⟩,⟨Z960,Z4769,Z960,Z960⟩,⟨Z1894,Z5432,Z1894,Z1894⟩,⟨(R u56 Z2658 56),(R (R Z6152 u44 44) u108 108),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u86 Z285 86),Z3690,(R (R Z7247 u82 82) u94 94),(R u86 Z285 86)⟩,⟨Z1142,Z4892,Z1142,Z1142⟩,⟨Z2083,Z5656,Z2083,Z2083⟩,⟨(R u113 Z2946 113),(R Z6408 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3982,(R (R Z7519 u88 88) u94 94),(R Z507 u76 76)⟩,⟨Z1390,(R Z5036 u76 76),Z1390,Z1390⟩,⟨Z2241,(R Z5763 u100 100),Z2241,Z2241⟩,⟨Z3108,Z6623,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z731 15),(R Z4520 u102 102),(R (R (R Z7723 u44 44) u94 94) u108 108),(R u15 Z731 15)⟩,⟨Z1630,Z5176,Z1630,Z1630⟩,⟨Z2454,Z5919,Z2454,Z2454⟩,⟨(R u127 Z3251 127),(R Z6805 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z139,Z3521,(R (R Z7140 u44 44) u108 108),Z139⟩,⟨Z979,Z4807,Z979,Z979⟩,⟨Z1930,(R Z5466 u100 100),Z1930,Z1930⟩,⟨(R u49 Z2707 49),(R Z6202 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3746,(R Z7287 u82 82),(R u79 Z346 79)⟩,⟨(R u56 Z1191 56),(R (R Z4928 u76 76) u102 102),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2121,(R Z5679 u102 102),Z2121,Z2121⟩,⟨(R Z2991 u26 26),(R (R Z6475 u44 44) u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4084 u76 76) u100 100),(R Z7544 u88 88),(R Z587 u44 44)⟩,⟨(R u90 Z1422 90),Z5066,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2347,(R Z5785 u100 100),Z2347,Z2347⟩,⟨(R u127 Z3151 127),(R (R Z6678 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4582 u100 100),Z7765,(R u79 Z751 79)⟩,⟨Z1712,Z5220,Z1712,Z1712⟩,⟨(R u113 Z2526 113),Z5994,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),Z6842,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,(R (R Z6906 u82 82) u94 94),(R u65 Z23 65)⟩,⟨(R u79 Z793 79),Z4672,(R (R Z7844 u44 44) u108 108),(R u79 Z793 79)⟩,⟨Z1786,Z5264,Z1786,Z1786⟩,⟨(R u49 Z2546 49),Z6050,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3593,(R Z7185 u82 82),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1020 u82 82),Z4854,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2019,Z5591,Z2019,Z2019⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6274 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z420 1),Z3830,(R (R Z7388 u44 44) u108 108),(R u1 Z420 1)⟩,⟨Z1280,(R Z4998 u76 76),Z1280,Z1280⟩,⟨(R Z2162 u44 44),(R Z5719 u102 102),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3024 63),(R (R Z6552 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z682,(R Z4219 u102 102),Z7643,Z682⟩,⟨Z1493,(R Z5138 u100 100),Z1493,Z1493⟩,⟨Z2367,(R Z5812 u102 102),Z2367,Z2367⟩,⟨Z3201,Z6730,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3418,(R (R Z7004 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z922,(R Z4747 u76 76),Z922,Z922⟩,⟨Z1828,Z5285,Z1828,Z1828⟩,⟨(R u49 Z2610 49),(R Z6102 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z244,Z3635,(R (R Z7214 u82 82) u88 88),Z244⟩,⟨(R u86 Z1112 86),(R Z4874 u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u56 (R u40 Z2040 40) 56),(R Z5621 u102 102),(R u56 (R u40 Z2040 40) 56),(R u56 (R u40 Z2040 40) 56)⟩,⟨(R u56 Z2872 56),(R Z6366 u88 88),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z472,Z3874,(R Z7504 u88 88),Z472⟩,⟨Z1362,(R (R Z5020 u76 76) u100 100),Z1362,Z1362⟩,⟨(R Z2188 u108 108),Z5746,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3073,Z6594,Z3073,Z3073⟩⟩,⟨⟨Z710,Z4444,(R Z7688 u94 94),Z710⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5158 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2398 u102 102),Z5853,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3233 63),(R Z6761 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,Z7115,(R u1 Z92 1)⟩,⟨Z966,(R Z4774 u100 100),Z966,Z966⟩,⟨Z1912,Z5441,Z1912,Z1912⟩,⟨Z2667,Z6162,Z2667,Z2667⟩⟩,⟨⟨Z300,Z3703,(R Z7254 u82 82),Z300⟩,⟨Z1155,(R Z4910 u76 76),Z1155,Z1155⟩,⟨Z2089,Z5662,Z2089,Z2089⟩,⟨(R u113 Z2955 113),Z6420,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4008,(R Z7525 u88 88),(R u15 Z519 15)⟩,⟨Z1399,(R Z5042 u76 76),Z1399,Z1399⟩,⟨Z2319,(R Z5768 u100 100),Z2319,Z2319⟩,⟨(R Z3118 u108 108),(R (R Z6655 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z737 15),Z4546,(R Z7727 u94 94),(R u15 Z737 15)⟩,⟨(R Z1655 u94 94),Z5183,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2502 u104 104) u108 108),Z5954,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3255 127),Z6819,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z158,Z3540,Z7150,Z158⟩,⟨Z983,Z4826,Z983,Z983⟩,⟨Z1934,(R Z5472 u100 100),Z1934,Z1934⟩,⟨(R u113 Z2727 113),(R Z6211 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u40 Z360 40),Z3760,(R (R Z7309 u88 88) u94 94),(R u40 Z360 40)⟩,⟨(R u56 Z1202 56),(R Z4935 u76 76),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2131,Z5693,Z2131,Z2131⟩,⟨Z2997,Z6486,Z2997,Z2997⟩⟩,⟨⟨(R Z591 u44 44),(R Z4114 u76 76),(R (R (R Z7557 u44 44) u88 88) u108 108),(R Z591 u44 44)⟩,⟨Z1429,Z5090,Z1429,Z1429⟩,⟨Z2351,(R Z5791 u102 102),Z2351,Z2351⟩,⟨(R u127 Z3162 127),(R (R Z6683 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4592 u102 102),(R (R Z7782 u44 44) u108 108),(R u79 Z757 79)⟩,⟨Z1735,(R Z5237 u100 100),Z1735,Z1735⟩,⟨(R u113 Z2530 113),Z6007,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u56 Z3272 56) 63),Z6847,(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R Z6914 u82 82),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4696,Z7849,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,(R Z5269 u100 100),Z1808,Z1808⟩,⟨(R u49 Z2550 49),Z6070,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3602,(R (R (R Z7197 u44 44) u82 82) u108 108),(R u1 Z201 1)⟩,⟨(R Z1044 u22 22),(R (R Z4859 u100 100) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2027 u104 104),Z5601,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 (R u56 Z2814 56) 63),Z6310,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3848,(R (R Z7400 u88 88) u94 94),(R u65 Z434 65)⟩,⟨(R u90 Z1324 90),(R (R Z5003 u76 76) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2170,(R Z5724 u102 102),Z2170,Z2170⟩,⟨(R u63 Z3037 63),Z6562,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z690,Z4326,Z7650,Z690⟩,⟨(R Z1497 u94 94),Z5144,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2377,Z5818,Z2377,Z2377⟩,⟨Z3209,Z6742,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,(R (R Z7029 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z935,Z4753,Z935,Z935⟩,⟨(R u40 Z1837 40),Z5293,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2624 113),Z6130,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3642,(R (R (R Z7233 u44 44) u82 82) u108 108),(R Z270 u22 22)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z4878,(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z5636,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u56 Z2881 56),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R Z485 u26 26),Z3879,(R Z7509 u88 88),(R Z485 u26 26)⟩,⟨Z1369,(R (R Z5024 u76 76) u102 102),Z1369,Z1369⟩,⟨(R Z2214 u44 44),(R (R Z5753 u100 100) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3093,Z6608,Z3093,Z3093⟩⟩,⟨⟨Z719,(R Z4478 u102 102),(R Z7694 u94 94),Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5163 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5859,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),(R Z6779 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3493,Z7128,(R u65 Z116 65)⟩,⟨Z971,Z4782,Z971,Z971⟩,⟨(R Z1920 u102 102),(R Z5454 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z6179 u82 82) u88 88),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z328 79),Z3718,(R (R (R Z7267 u44 44) u82 82) u108 108),(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),(R Z4917 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2107,(R Z5668 u100 100),Z2107,Z2107⟩,⟨Z2965,Z6434,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z551 79),(R Z4015 u102 102),(R Z7529 u88 88),(R u79 Z551 79)⟩,⟨Z1403,(R Z5053 u76 76),Z1403,Z1403⟩,⟨Z2329,(R Z5773 u100 100),Z2329,Z2329⟩,⟨(R Z3122 u108 108),Z6663,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4560 u100 100),(R (R Z7754 u44 44) u108 108),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5192,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2509 49),(R Z5963 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),(R Z6829 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z162,Z3553,(R (R Z7163 u44 44) u108 108),Z162⟩,⟨Z987,Z4831,Z987,Z987⟩,⟨(R u40 Z1938 40),(R Z5477 u102 102),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2738 113),(R Z6218 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u40 Z372 40),Z3765,(R Z7317 u88 88),(R u40 Z372 40)⟩,⟨Z1254,(R (R Z4957 u76 76) u102 102),Z1254,Z1254⟩,⟨Z2136,Z5704,Z2136,Z2136⟩,⟨Z3003,(R Z6512 u94 94),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z645 79),(R Z4150 u100 100),(R Z7562 u88 88),(R u79 Z645 79)⟩,⟨Z1438,Z5098,Z1438,Z1438⟩,⟨Z2355,(R Z5796 u102 102),Z2355,Z2355⟩,⟨(R u127 Z3166 127),(R (R Z6688 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4608 u102 102),(R (R Z7803 u44 44) u108 108),(R u15 Z761 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5245,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2534 113),Z6014,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),Z6861,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3316 u120 120),(R (R Z6876 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z4634,(R (R Z7833 u44 44) u108 108),(R u15 Z766 15)⟩,⟨Z1770,Z5251,Z1770,Z1770⟩,⟨(R u113 Z2539 113),Z6023,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z173,Z3572,Z7169,Z173⟩,⟨Z1004,Z4838,Z1004,Z1004⟩,⟨Z1943,Z5490,Z1943,Z1943⟩,⟨Z2753,(R Z6228 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3800,Z7354,(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1262 90),(R Z4984 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2145,(R Z5711 u100 100),Z2145,Z2145⟩,⟨Z3008,Z6535,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z657 79),Z4158,(R (R Z7592 u44 44) u108 108),(R u79 Z657 79)⟩,⟨Z1465,Z5123,Z1465,Z1465⟩,⟨Z2360,(R Z5802 u102 102),Z2360,Z2360⟩,⟨Z3194,Z6702,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3372,(R (R (R Z6954 u44 44) u88 88) u108 108),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4738 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1815 u100 100),(R Z5277 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2572 113),(R (R Z6083 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3616,(R (R Z7206 u82 82) u88 88),(R u65 Z225 65)⟩,⟨(R u86 Z1052 86),(R Z4866 u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u56 (R u40 Z2033 40) 56),(R Z5610 u100 100),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R u127 Z2849 127),Z6334,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3860,(R (R Z7448 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R (R Z5012 u76 76) u100 100) u102 102),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2181,Z5732,Z2181,Z2181⟩,⟨(R u127 Z3056 127),Z6580,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z695,Z4342,Z7665,Z695⟩,⟨Z1516,(R Z5150 u100 100),Z1516,Z1516⟩,⟨Z2386,Z5830,Z2386,Z2386⟩,⟨Z3220,(R Z6749 u82 82),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3454,(R (R Z7084 u88 88) u94 94),(R u65 Z66 65)⟩,⟨Z950,(R Z4759 u102 102),Z950,Z950⟩,⟨Z1891,Z5305,Z1891,Z1891⟩,⟨(R u113 Z2636 113),Z6147,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3668,(R (R Z7244 u82 82) u94 94),(R u86 Z276 86)⟩,⟨Z1132,Z4884,Z1132,Z1132⟩,⟨(R u56 (R u40 Z2049 40) 56),Z5649,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R u49 Z2932 49),(R Z6395 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z503,Z3885,(R (R Z7514 u88 88) u94 94),Z503⟩,⟨Z1382,(R Z5031 u76 76),Z1382,Z1382⟩,⟨(R Z2237 u108 108),(R (R Z5759 u100 100) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3099,Z6618,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z726 15),(R Z4517 u102 102),(R (R (R Z7707 u44 44) u94 94) u108 108),(R u15 Z726 15)⟩,⟨Z1624,Z5172,Z1624,Z1624⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5871,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),(R Z6796 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3510,Z7134,(R u65 Z128 65)⟩,⟨Z976,(R Z4803 u100 100),Z976,Z976⟩,⟨(R u40 Z1927 40),Z5462,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6194 u82 82),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z341 79),Z3737,(R (R (R Z7284 u44 44) u82 82) u108 108),(R u79 Z341 79)⟩,⟨Z1187,(R Z4925 u76 76),Z1187,Z1187⟩,⟨Z2113,(R Z5675 u102 102),Z2113,Z2113⟩,⟨(R Z2988 u26 26),Z6462,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z573,Z4034,(R (R (R Z7541 u44 44) u88 88) u108 108),Z573⟩,⟨Z1414,Z5062,Z1414,Z1414⟩,⟨Z2343,(R Z5781 u100 100),Z2343,Z2343⟩,⟨(R u63 Z3127 63),(R (R Z6674 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4572 u100 100),(R (R Z7761 u44 44) u108 108),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5213 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2518 49),(R Z5987 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R Z6837 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3322,(R Z6887 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z787 79),Z4658,Z7839,(R u79 Z787 79)⟩,⟨Z1774,(R Z5259 u102 102),Z1774,Z1774⟩,⟨(R u49 Z2543 49),(R Z6035 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3585,(R Z7180 u82 82),(R Z190 u100 100)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4850 u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u40 Z1981 40),Z5505,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R Z2778 u22 22),Z6255,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z406,Z3826,(R (R Z7365 u44 44) u108 108),Z406⟩,⟨(R u90 Z1268 90),(R (R Z4992 u76 76) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2155,(R Z5716 u100 100),Z2155,Z2155⟩,⟨Z3012,Z6547,Z3012,Z3012⟩⟩,⟨⟨Z669,Z4194,(R (R (R Z7638 u44 44) u94 94) u108 108),Z669⟩,⟨Z1471,Z5131,Z1471,Z1471⟩,⟨Z2364,(R Z5807 u102 102),Z2364,Z2364⟩,⟨Z3198,(R Z6714 u82 82),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,(R (R (R Z6987 u44 44) u94 94) u108 108),(R u1 Z37 1)⟩,⟨(R Z888 u26 26),(R (R Z4742 u76 76) u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1822,(R Z5281 u102 102),Z1822,Z1822⟩,⟨Z2594,Z6095,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z237 65),Z3620,(R (R Z7211 u82 82) u88 88),(R u65 Z237 65)⟩,⟨(R u86 Z1059 86),(R Z4870 u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u40 Z2037 40),(R Z5618 u102 102),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u56 (R u40 Z2862 40) 56),(R (R Z6358 u88 88) u94 94),(R u56 (R u40 Z2862 40) 56),(R u56 (R u40 Z2862 40) 56)⟩⟩,⟨⟨Z455,Z3866,(R (R Z7501 u88 88) u94 94),Z455⟩,⟨Z1345,(R (R Z5016 u76 76) u100 100),Z1345,Z1345⟩,⟨(R Z2185 u108 108),Z5738,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3063 127),Z6586,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z704,Z4366,(R (R Z7680 u44 44) u108 108),Z704⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5155 u100 100),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2395 u102 102),Z5843,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R Z3228 u94 94),(R Z6754 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨Z88,Z3462,(R Z7094 u88 88),Z88⟩,⟨Z961,Z4771,Z961,Z961⟩,⟨Z1896,(R Z5433 u100 100),Z1896,Z1896⟩,⟨(R u56 Z2664 56),Z6155,(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨(R u86 Z287 86),Z3691,(R Z7249 u82 82),(R u86 Z287 86)⟩,⟨Z1151,Z4893,Z1151,Z1151⟩,⟨Z2084,Z5658,Z2084,Z2084⟩,⟨(R u113 Z2947 113),Z6410,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z512,Z3983,(R (R Z7520 u88 88) u94 94),Z512⟩,⟨Z1392,(R Z5038 u76 76),Z1392,Z1392⟩,⟨Z2295,(R Z5764 u100 100),Z2295,Z2295⟩,⟨Z3110,Z6624,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z732 15),Z4522,(R (R (R Z7724 u44 44) u94 94) u108 108),(R u15 Z732 15)⟩,⟨Z1631,Z5177,Z1631,Z1631⟩,⟨(R Z2477 u44 44),(R (R Z5935 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3252 127),(R (R Z6813 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z141,Z3522,Z7142,Z141⟩,⟨Z980,Z4809,Z980,Z980⟩,⟨Z1931,(R Z5467 u100 100),Z1931,Z1931⟩,⟨(R u49 Z2713 49),(R Z6203 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z353,Z3756,(R Z7290 u82 82),Z353⟩,⟨(R u56 Z1192 56),(R Z4929 u76 76),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2122,Z5689,Z2122,Z2122⟩,⟨Z2992,(R (R Z6476 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4087 u76 76) u102 102),(R (R (R Z7552 u44 44) u88 88) u108 108),(R Z588 u44 44)⟩,⟨(R u90 Z1424 90),Z5069,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2348,(R Z5788 u100 100),Z2348,Z2348⟩,⟨(R u127 Z3152 127),(R (R Z6679 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4584 u100 100),Z7766,(R u79 Z752 79)⟩,⟨Z1723,Z5221,Z1723,Z1723⟩,⟨(R u113 Z2527 113),Z5998,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u56 Z3269 56) 63),(R (R Z6843 u44 44) u108 108),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,(R Z6907 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z794 79),Z4678,(R (R Z7845 u44 44) u108 108),(R u79 Z794 79)⟩,⟨Z1787,Z5266,Z1787,Z1787⟩,⟨(R u49 Z2547 49),Z6052,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z194,Z3594,(R Z7186 u82 82),Z194⟩,⟨(R Z1021 u88 88),Z4855,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2022,Z5594,Z2022,Z2022⟩,⟨Z2806,(R (R Z6276 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z423 1),Z3832,(R (R Z7389 u44 44) u108 108),(R u1 Z423 1)⟩,⟨Z1287,(R Z5000 u76 76),Z1287,Z1287⟩,⟨Z2167,(R Z5720 u102 102),Z2167,Z2167⟩,⟨(R u63 Z3025 63),Z6555,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z685,Z4238,Z7644,Z685⟩,⟨(R Z1494 u94 94),(R Z5139 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2368,(R Z5813 u102 102),Z2368,Z2368⟩,⟨Z3202,(R Z6731 u82 82),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3420,(R (R Z7011 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z925,(R Z4749 u76 76),Z925,Z925⟩,⟨(R u40 Z1830 40),Z5286,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2621 113),Z6110,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z247,Z3637,(R (R Z7216 u82 82) u94 94),Z247⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R Z4875 u102 102),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R u40 Z2041 40),(R Z5623 u102 102),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u56 (R u40 Z2873 40) 56),(R Z6370 u88 88),(R u56 (R u40 Z2873 40) 56),(R u56 (R u40 Z2873 40) 56)⟩⟩,⟨⟨(R Z480 u26 26),Z3875,(R Z7506 u88 88),(R Z480 u26 26)⟩,⟨Z1363,(R (R Z5021 u76 76) u102 102),Z1363,Z1363⟩,⟨Z2189,Z5748,Z2189,Z2189⟩,⟨Z3082,Z6595,Z3082,Z3082⟩⟩,⟨⟨Z712,Z4448,(R Z7689 u94 94),Z712⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5159 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2399 u102 102),Z5855,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3235 63),(R (R Z6774 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3488,Z7116,(R u1 Z100 1)⟩,⟨Z967,(R Z4775 u102 102),Z967,Z967⟩,⟨Z1913,Z5443,Z1913,Z1913⟩,⟨Z2671,Z6163,Z2671,Z2671⟩⟩,⟨⟨(R u15 Z308 15),Z3706,(R Z7255 u82 82),(R u15 Z308 15)⟩,⟨Z1167,(R (R Z4911 u76 76) u100 100),Z1167,Z1167⟩,⟨Z2090,(R (R Z5663 u100 100) u102 102),Z2090,Z2090⟩,⟨(R u113 Z2956 113),(R (R Z6430 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4010 u100 100),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u15 Z525 15)⟩,⟨Z1400,(R Z5043 u76 76),Z1400,Z1400⟩,⟨Z2326,(R Z5769 u100 100),Z2326,Z2326⟩,⟨Z3119,(R (R Z6656 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4554 u100 100) u102 102),(R Z7730 u94 94),(R u15 Z739 15)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5186,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2503 u108 108),Z5958,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3256 127),Z6820,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z159,Z3546,(R (R Z7158 u44 44) u108 108),Z159⟩,⟨Z984,Z4827,Z984,Z984⟩,⟨(R u40 Z1935 40),(R Z5474 u102 102),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2731 113),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z365,Z3762,(R Z7310 u88 88),Z365⟩,⟨(R Z1203 u22 22),(R Z4936 u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2133,Z5694,Z2133,Z2133⟩,⟨(R u90 Z2998 90),Z6487,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4116 u76 76),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u15 Z621 15)⟩,⟨(R u90 Z1431 90),Z5091,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2352,(R Z5792 u102 102),Z2352,Z2352⟩,⟨(R u127 Z3163 127),(R (R Z6684 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z758,(R Z4594 u102 102),(R (R Z7787 u44 44) u108 108),Z758⟩,⟨Z1736,(R Z5238 u102 102),Z1736,Z1736⟩,⟨(R u113 Z2531 113),(R (R Z6010 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u56 Z3273 56) 63),(R (R Z6851 u44 44) u108 108),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3352,Z6929,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4714,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,(R Z5270 u100 100),Z1809,Z1809⟩,⟨(R u49 Z2551 49),Z6071,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3604,(R (R Z7202 u82 82) u88 88),(R u1 Z206 1)⟩,⟨(R Z1045 u22 22),(R Z4860 u100 100),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2028 u104 104),Z5603,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 (R u56 Z2815 56) 63),Z6311,(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3849,(R Z7401 u88 88),(R u65 Z437 65)⟩,⟨(R u90 Z1330 90),(R Z5005 u76 76),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2171,Z5725,Z2171,Z2171⟩,⟨(R u127 Z3045 127),Z6563,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z691,Z4328,(R (R Z7655 u44 44) u108 108),Z691⟩,⟨Z1499,Z5146,Z1499,Z1499⟩,⟨Z2378,Z5824,Z2378,Z2378⟩,⟨Z3211,(R (R Z6743 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3437,(R (R Z7030 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z940,Z4755,Z940,Z940⟩,⟨Z1873,Z5294,Z1873,Z1873⟩,⟨(R u113 Z2632 113),Z6131,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3644,(R Z7235 u82 82),(R Z271 u22 22)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4879,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u40 Z2045 40),Z5637,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2912,(R (R (R Z6384 u44 44) u88 88) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u90 Z491 90),Z3880,(R Z7510 u88 88),(R u90 Z491 90)⟩,⟨Z1371,(R (R Z5025 u76 76) u102 102),Z1371,Z1371⟩,⟨Z2229,(R (R Z5754 u100 100) u102 102),Z2229,Z2229⟩,⟨(R Z3094 u44 44),(R (R Z6610 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z720 u94 94),Z4498,(R Z7695 u94 94),(R Z720 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5164 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5862,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),(R (R Z6788 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,Z7129,(R u65 Z117 65)⟩,⟨Z972,Z4783,Z972,Z972⟩,⟨(R Z1922 u102 102),(R Z5455 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2695 u120 120),(R Z6182 u82 82),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u79 Z331 79),Z3719,(R Z7269 u82 82),(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),(R Z4919 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2108,(R Z5670 u100 100),Z2108,Z2108⟩,⟨Z2968,Z6438,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z555 79),Z4018,(R Z7530 u88 88),(R u79 Z555 79)⟩,⟨Z1404,(R Z5056 u76 76),Z1404,Z1404⟩,⟨Z2330,(R Z5774 u100 100),Z2330,Z2330⟩,⟨(R Z3123 u108 108),Z6666,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4562 u100 100),Z7755,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5209,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2510 49),Z5970,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R Z6830 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z163,Z3557,(R (R Z7164 u44 44) u108 108),Z163⟩,⟨Z988,Z4833,Z988,Z988⟩,⟨(R u40 Z1939 40),(R Z5479 u102 102),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u113 Z2739 113),(R Z6222 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z380,Z3767,(R Z7319 u88 88),Z380⟩,⟨(R Z1256 u26 26),(R Z4962 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2141,Z5707,Z2141,Z2141⟩,⟨(R u90 Z3004 90),(R (R (R Z6514 u44 44) u94 94) u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4152 u100 100),(R Z7563 u88 88),(R u79 Z646 79)⟩,⟨(R Z1445 u76 76),Z5100,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2356,(R Z5797 u102 102),Z2356,Z2356⟩,⟨Z3175,Z6691,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z762 15),(R Z4615 u102 102),(R (R Z7808 u44 44) u108 108),(R u15 Z762 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5246,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2535 113),Z6015,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),(R (R Z6869 u44 44) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37978 ok37978)
