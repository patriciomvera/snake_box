import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s21924 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 57349) (lf 57349)) (node (lf 128105521160329) (lf 8043645186436697161744) (lf 128105521160329) (lf 128105521160329)) (node (lf 16174932113) (lf 1080981566367072342) (lf 16174932113) (lf 16174932113)) (node (lf 16443662547) (lf 97859890708516) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624500363) (lf 138549404860440) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 14362001432) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 6376095804) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298289549712696230074) (lf 972870983906361386) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642899) (lf 1135007172595253302) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542185) (lf 819747494782468136) (lf 35737953542185) (lf 35737953542185)) (node (lf 17248821465) (lf 81366276538380) (lf 17248821465) (lf 17248821465)) (node (lf 3440913) (lf 1098976173398392882) (lf 3440913) (lf 3440913))) (node (node (lf 2214830097) (lf 981863889643962384) (lf 2214830097) (lf 2214830097)) (node (lf 106115624272032) (lf 1008922871206674484) (lf 106115624272032) (lf 106115624272032)) (node (lf 1080992019110461608) (lf 81367081975828) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3260741))) (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 4094042155) (lf 9298113855443775946768) (lf 4094042155) (lf 4094042155)) (node (lf 8929206034056162730178) (lf 97862910623756) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676543674628493180980) (lf 1098976173398310948) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892968591) (lf 1080971123422527516) (lf 13892968591) (lf 13892968591)) (node (lf 33538661834773) (lf 8855193845887406506012) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332287332377) (lf 1062964968028889170) (lf 53332287332377) (lf 53332287332377)) (node (lf 139105000128748) (lf 101159096746032) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 6107389979) (lf 14362894422) (lf 6107389979) (lf 6107389979)) (node (lf 33539064487979) (lf 8855446054063609479208) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 6174310412) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 108857825738812) (lf 3522845) (lf 3522845))) (node (node (lf 303139) (lf 8855139796094808195088) (lf 303139) (lf 303139)) (node (lf 1459212463387459588) (lf 138550948364346) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9224444023324234301610) (lf 801722100888240148) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195219))) (node (node (node (lf 13221666949) (lf 878307490117713936) (lf 13221666949) (lf 13221666949)) (node (lf 7315365925) (lf 1008892084880637976) (lf 7315365925) (lf 7315365925)) (node (lf 51133264076869) (lf 81370236289044) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880279) (lf 1044942872669356068) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 963877534318641198) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 100066027552796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1126021967331868826) (lf 801715503818375176) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2023663) (lf 134148203708464) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569869) (lf 963886881576763476) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124085) (lf 8855301942174068244526) (lf 4094124085) (lf 4094124085)) (node (lf 7852564517) (lf 118753161773068) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 1098986069003305028) (lf 3359023) (lf 3359023))) (node (node (lf 127005338443943) (lf 95667175669776) (lf 127005338443943) (lf 127005338443943)) (node (lf 963883583311200390) (lf 131955220676686) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449731119) (lf 828743701471100948) (lf 7449731119) (lf 7449731119)) (lf 3244381))) (node (node (node (lf 22541666230281) (lf 13086654488) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664227982) (lf 1135002771930857496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319253) (lf 860288695038050342) (lf 134704470319253) (lf 134704470319253)) (node (lf 2056315) (lf 1062977062656868388) (lf 2056315) (lf 2056315))) (node (node (lf 117108525670547) (lf 119857706909748) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 8265069172313467502620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492372788973043740) (lf 882780298319101960) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249050817) (lf 115454895603760) (lf 17249050817) (lf 17249050817))) (node (node (lf 221207) (lf 1135030264486920288) (lf 221207) (lf 221207)) (node (lf 532543) (lf 864791188308672564) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 127550328635404) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 1098997064119582808) (lf 3359035) (lf 3359035))) (node (node (lf 57727649128487) (lf 7822239221555506102288) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663173) (lf 131956428636256) (lf 1663173) (lf 1663173)) (node (lf 13577380161132323242032) (lf 9002983966861419020308) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3178857)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 1044936279962468488) (lf 113259361976336) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131956429406352) (lf 74773166129160) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846315731) (lf 108856349163556) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 107212853116956) (lf 1171471) (lf 1171471)) (node (lf 92487031319406406267060242) (lf 983064) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8191327264458147414166) (lf 107758515617860) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329235005) (lf 801734196187250730) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13745439023113) (lf 1080966176089964602) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524279119913) (lf 105564391079976) (lf 66524279119913) (lf 66524279119913)) (node (lf 942181) (lf 972858889278226444) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 9003056040948131495986) (lf 3178773) (lf 3178773))) (node (node (lf 4362346521) (lf 1134986279256260624) (lf 4362346521) (lf 4362346521)) (node (lf 1153027620231119008) (lf 105565330604086) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 882786895388770324) (lf 1925227) (lf 1925227)) (lf 3211591))) (node (node (node (lf 872488965) (lf 878287698908119056) (lf 872488965) (lf 872488965)) (node (lf 2885984269) (lf 981863891657768976) (lf 2885984269) (lf 2885984269)) (node (lf 8929206034056095482002) (lf 107758515421196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135041812513980628) (lf 1062950674377408548) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 26939175854089) (lf 1135014318951071772) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412501) (lf 6715398554930970476572) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709622509781) (lf 74769206706184) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007711) (lf 945857082320945200) (lf 1007711) (lf 1007711))) (node (node (lf 12550643867) (lf 16107044899) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550665754) (lf 927837185984856110) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 828753594659684364) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 1098993765584617532) (lf 3473695) (lf 3473695))) (node (node (lf 1400995) (lf 756683905725431824) (lf 1400995) (lf 1400995)) (node (lf 15369674949) (lf 117660629778496) (lf 15369674949) (lf 15369674949)) (node (lf 139104396091627) (lf 891794094777827348) (lf 139104396091627) (lf 139104396091627)) (lf 3342675))) (node (node (node (lf 9597689991) (lf 981891930814890000) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 864783491727163416) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 945837291984273428) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 972886377069330468) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 1080971124630487086) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 105563585773596) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 972852292208590856) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 972885277557686320) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280076) (lf 116561319755860) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107771) (lf 131953073193006) (lf 8389107771) (lf 8389107771)) (node (lf 15638241477) (lf 134148203610124) (lf 15638241477) (lf 15638241477)) (node (lf 3162419) (lf 7969939304621831503942) (lf 3162419) (lf 3162419))) (node (node (lf 6715398561535624495238) (lf 9297942718657935556624) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328519692063694914) (lf 123159530176596) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194287) (lf 1098959680723976212) (lf 16175194287) (lf 16175194287)) (lf 3408225))) (node (node (node (lf 92918464454791) (lf 1335320) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288719377) (lf 117653515960344) (lf 3288719377) (lf 3288719377)) (node (lf 134704470204565) (lf 860288695306485802) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615675) (lf 91263492030502) (lf 8389615675) (lf 8389615675))) (node (node (lf 116558702747794) (lf 131954482479156) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653868811560468630) (lf 9298113862040845713436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 74772965097480) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 1044953867785797680) (lf 3187075) (lf 3187075))) (node (node (lf 778263) (lf 138549404860536) (lf 778263) (lf 778263)) (node (lf 1581247) (lf 12885426228) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 909835981346619404) (lf 16577781927) (lf 16577781927)) (lf 3522875)) (node (node (lf 26940786647049) (lf 819734305072136208) (lf 26940786647049) (lf 26940786647049)) (node (lf 15839346884) (lf 138554572243056) (lf 15839346884) (lf 15839346884)) (node (lf 16175194345) (lf 91262686642212) (lf 16175194345) (lf 16175194345)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 3959808043) (lf 9664659472) (lf 3959808043) (lf 3959808043)) (node (lf 102157552558725185994768402) (lf 882780300131205128) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007157) (lf 6174408740) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 878304192388087836) (lf 9731956875) (lf 9731956875)) (node (lf 837769598262853778) (lf 1080981565829988376) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1777753) (lf 108858027245638) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672121417788) (lf 972870984175124522) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054252200188107210772) (lf 1135009371618508858) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524816023577) (lf 113260972589096) (lf 66524816023577) (lf 66524816023577)) (node (lf 106994141370981130044981282) (lf 3221520396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 7748515317645549535288) (lf 3424537) (lf 3424537))) (node (node (lf 6510092321) (lf 6715317483540607893520) (lf 6510092321) (lf 6510092321)) (node (lf 614467) (lf 12214796342) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 1044916484390027284) (lf 7181262891) (lf 7181262891)) (lf 3244363))) (node (node (node (lf 1409392645) (lf 89619861766160) (lf 1409392645) (lf 1409392645)) (node (lf 7315218445) (lf 9298167898639304491024) (lf 7315218445) (lf 7315218445)) (node (lf 64327403610195) (lf 118753631862796) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135041812513980628) (lf 111055640952868) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10035244966473436856328) (lf 954870334661230632) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 31339638464533) (lf 8264925057125391384604) (lf 31339638464533) (lf 31339638464533)) (node (lf 15034163414) (lf 74770817318920) (lf 15034163414) (lf 15034163414)) (node (lf 115457138689183988937637950) (lf 1062950674377408560) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 16912769148) (lf 12550627467) (lf 12550627467)) (node (lf 855786745484361882) (lf 100067235512366) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315726437) (lf 93461709930508) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 7969885260326791331908) (lf 3195173) (lf 3195173))) (node (node (lf 6778429477) (lf 7822176171160722800656) (lf 6778429477) (lf 6778429477)) (node (lf 12027736550504854511682) (lf 12885884992) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175177957) (lf 1044916484390125588) (lf 16175177957) (lf 16175177957)) (lf 3424599))) (node (node (node (lf 11208351879) (lf 89619862323216) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 864786790262095896) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327672045589) (lf 1062930883168428052) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077753) (lf 972892974139195428) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 29139004497941) (lf 102265520603188) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 113260167282716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 747672308155727880) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 909835981346619440) (lf 8658034801) (lf 8658034801))) (node (node (lf 87971467575444) (lf 117660831383638) (lf 87971467575444) (lf 87971467575444)) (node (lf 68723839311925) (lf 954858786567913518) (lf 68723839311925) (lf 68723839311925)) (node (lf 1099008067021611204) (lf 972878680487821324) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3375413) (lf 972886377337913414) (lf 3375413) (lf 3375413))) (node (node (lf 8486322024707295297670) (lf 9664102416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 119861129461846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 882786896999645204) (lf 16040911023) (lf 16040911023)) (lf 3514795))) (node (node (node (lf 92368171745412) (lf 117658683621400) (lf 92368171745412) (lf 92368171745412)) (node (lf 4362477609) (lf 864791188308672536) (lf 4362477609) (lf 4362477609)) (node (lf 1098995421161226388) (lf 122610042732592) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980599027) (lf 8560118003799113007142) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 13087719478) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 9298167905236374257692) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827031) (lf 9002812823478508863496) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 129749620588592) (lf 3318163) (lf 3318163))) (node (node (lf 1319055) (lf 79168327057424) (lf 1319055) (lf 1319055)) (node (lf 1581121) (lf 1135012667535654964) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 1098989367538040844) (lf 66528037642281) (lf 66528037642281)) (lf 3440961)) (node (node (lf 57727112224777) (lf 8043618164838932889616) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920488879339913230) (lf 8043744299713359953998) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17248952553) (lf 1044926379994693668) (lf 17248952553) (lf 17248952553)) (lf 3506545)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 1053937981793255562) (lf 8043735258429244735504) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605092925651) (lf 105014769303564) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528305913909) (lf 828760191729549348) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745222795) (lf 963877533110681628) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286643) (lf 756690502795198492) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526963769431) (lf 111057050501194) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609606975724) (lf 972875381952888880) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1269787) (lf 13826023502) (lf 1269787) (lf 1269787)) (node (lf 12886417590) (lf 123156577386536) (lf 12886417590) (lf 12886417590)) (node (lf 1876163) (lf 108856349065228) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 972878680756518968) (lf 3391773) (lf 3391773))) (node (node (lf 12953329809) (lf 7600761199080276983824) (lf 12953329809) (lf 12953329809)) (node (lf 1663171) (lf 1080963974181027894) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 765693303735009300) (lf 15906726059) (lf 15906726059)) (lf 3359055))) (node (node (node (lf 4630683653) (lf 878301992559493136) (lf 4630683653) (lf 4630683653)) (node (lf 4094042125) (lf 783712100156669976) (lf 4094042125) (lf 4094042125)) (node (lf 51132995624981) (lf 129749620613132) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147495) (lf 129749620326436) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 11678277678) (lf 1812111379) (lf 1812111379)) (node (lf 64325524299813) (lf 10469408796) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398212635) (lf 6567707497755597504520) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105535) (lf 118753161871408) (lf 2105535) (lf 2105535))) (node (node (lf 51129237069837) (lf 981897981551394894) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227823600260169882) (lf 9297978763947629002798) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 97859890708492) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 9002956971651933814852) (lf 3162407) (lf 3162407))) (node (node (lf 88859811084653856798556166) (lf 756683910288834576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 116562057658446) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 7969795161945964691476) (lf 1957999) (lf 1957999)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 107212852920344) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 981880382318559256) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704738771155) (lf 107758515421220) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955258445950812216) (lf 1062968266563715108) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46732801187861) (lf 1335348) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 131951865233436) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556701) (lf 765686707470549000) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657969217) (lf 972888576092618800) (lf 8657969217) (lf 8657969217))) (node (node (lf 10738704532) (lf 1135026963804553306) (lf 10738704532) (lf 10738704532)) (node (lf 4094074909) (lf 9298167915131978907694) (lf 4094074909) (lf 4094074909)) (node (lf 6912794663) (lf 107756703416332) (lf 6912794663) (lf 6912794663)) (node (lf 3408183) (lf 972892974407680082) (lf 3408183) (lf 3408183))) (node (node (lf 22542605918217) (lf 1008885487811067920) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772377291) (lf 123159932829786) (lf 15772377291) (lf 15772377291)) (node (lf 62129856946281) (lf 945837291782946836) (lf 62129856946281) (lf 62129856946281)) (lf 3228003))) (node (node (node (lf 5033385995) (lf 131952334995480) (lf 5033385995) (lf 5033385995)) (node (lf 7583834161) (lf 12885426200) (lf 7583834161) (lf 7583834161)) (node (lf 103366625961301253300994070) (lf 134148203995184) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846315739) (lf 828755793683021866) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 1008913531129298998) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023607) (lf 8264925063722461151272) (lf 66524816023607) (lf 66524816023607)) (node (lf 12986944728738600517664) (lf 8560262102494514708488) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211529) (lf 1099008059235991600) (lf 3211529) (lf 3211529))) (node (node (lf 1564827) (lf 9663873040) (lf 1564827) (lf 1564827)) (node (lf 96718788228421268288241696) (lf 15033172020) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132506789404841) (lf 1062968266563715084) (lf 132506789404841) (lf 132506789404841)) (lf 3547567)) (node (node (lf 57728185999369) (lf 9297996761853464100880) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 8855446074954330406990) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 93462515236900) (lf 7852679219) (lf 7852679219)) (lf 3342709))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 101166412513416) (lf 8265006115321614434320) (lf 101166412513416) (lf 101166412513416)) (node (lf 1974497) (lf 9298167939321234718810) (lf 1974497) (lf 1974497)) (node (lf 16443662515) (lf 101158828245028) (lf 16443662515) (lf 16443662515))) (node (node (lf 909820593553129611) (lf 783715955829489692) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 32439284441139) (lf 14630469656) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415303) (lf 891820484734795844) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 93464662769706) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 864793393975787578) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542169) (lf 11274715176) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272225) (lf 81367081844748) (lf 15101272225) (lf 15101272225)) (node (lf 3457297) (lf 7969876243231931924530) (lf 3457297) (lf 3457297))) (node (node (lf 4362346525) (lf 1008885487810838544) (lf 4362346525) (lf 4362346525)) (node (lf 140750441922744) (lf 1080980466318344244) (lf 140750441922744) (lf 140750441922744)) (node (lf 128108541542568) (lf 801722100888141844) (lf 128108541542568) (lf 128108541542568)) (lf 3293509))) (node (node (node (lf 1335443) (lf 89619861536784) (lf 1335443) (lf 1335443)) (node (lf 3288686605) (lf 8265105194513416765456) (lf 3288686605) (lf 3288686605)) (node (lf 8043744303020015894674) (lf 105015708942348) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434676557187076642734132) (lf 101159096746020) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1187857) (lf 89620667629596) (lf 1187857) (lf 1187857)) (node (lf 64325524299827) (lf 756690507358601244) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526426865689) (lf 118753631895640) (lf 66526426865689) (lf 66526426865689)) (node (lf 140754468897004) (lf 882806686598234160) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 85232590957988797898440714) (lf 14631329882) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 32439015923739) (lf 819750793317351470) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892515) (lf 127550328438796) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 945866977925742652) (lf 3359007) (lf 3359007))) (node (node (lf 319523) (lf 702640714760290320) (lf 319523) (lf 319523)) (node (lf 1459221259480481796) (lf 8265105217603160948794) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941613) (lf 828743699055116308) (lf 1941613) (lf 1941613)) (lf 3227987))) (node (node (node (lf 2617319431) (lf 10939924496) (lf 2617319431) (lf 2617319431)) (node (lf 7315169293) (lf 1080949679992307736) (lf 7315169293) (lf 7315169293)) (node (lf 64327672078421) (lf 882786897200971796) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880247) (lf 1062957271447273508) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 981891932828155950) (lf 10403094675) (lf 10403094675)) (node (lf 93091568007182266614972436) (lf 8855256896282189807644) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1126021967331803290) (lf 828737101985251336) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2023615) (lf 891820483057057840) (lf 2023615) (lf 2023615))) (node (node (lf 85835946946058649289785356) (lf 981901280086278228) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064504349) (lf 864786794020339758) (lf 33539064504349) (lf 33539064504349)) (node (lf 6778560549) (lf 6174408716) (lf 6778560549) (lf 6778560549)) (node (lf 3408175) (lf 9003074065242245660740) (lf 3408175) (lf 3408175))) (node (node (lf 100616656707719) (lf 8264925050528321617936) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035941177349128326) (lf 138552290541646) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194347) (lf 9002839851673342902292) (lf 16175194347) (lf 16175194347)) (lf 3277149))) (node (node (node (lf 9740061023700435124228) (lf 107214597963800) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 100059182432280) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771141) (lf 882796792805621798) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389615731) (lf 1099005860212703268) (lf 8389615731) (lf 8389615731))) (node (node (lf 117108525670533) (lf 119859854393396) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 8043735265026314502172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492374438441811996) (lf 909801896485978120) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17248952513) (lf 1044950569250865200) (lf 17248952513) (lf 17248952513))) (node (node (lf 221199) (lf 131952335061104) (lf 221199) (lf 221199)) (node (lf 516155) (lf 1080963973643681844) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 129749620326412) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 9003056061838852423768) (lf 3391803) (lf 3391803))) (node (node (lf 57728185999399) (lf 8043600150440423374864) (lf 57728185999399) (lf 57728185999399)) (node (lf 1941707) (lf 15033368672) (lf 1941707) (lf 1941707)) (node (lf 13577380161132323209264) (lf 1098959680724238356) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3211625)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044936279962468488) (lf 116557896908816) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1728595) (lf 666607518017028104) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 111055640854564) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 819744752848519196) (lf 3154255887) (lf 3154255887)) (node (lf 133603213631667) (lf 16912449560) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571222) (lf 1044942872669577284) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68726792364093) (lf 828755793951522858) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 48929945346069) (lf 1080971125435793466) (lf 48929945346069) (lf 48929945346069)) (node (lf 66524279119897) (lf 8265006128515753967656) (lf 66524279119897) (lf 66524279119897)) (node (lf 876647) (lf 1062930883167813644) (lf 876647) (lf 876647)) (node (lf 3326229) (lf 972878680487854136) (lf 3326229) (lf 3326229))) (node (node (lf 6509830169) (lf 6198808649475800924176) (lf 6509830169) (lf 6509830169)) (node (lf 1597507) (lf 8855301946572114755638) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 909808493555646484) (lf 7315742795) (lf 7315742795)) (lf 3293511))) (node (node (node (lf 1409359877) (lf 756694357259911184) (lf 1409359877) (lf 1409359877)) (node (lf 7315218469) (lf 9298140877041540218896) (lf 7315218469) (lf 7315218469)) (node (lf 1744981) (lf 108858027065356) (lf 1744981) (lf 1744981)) (node (lf 138554908754148) (lf 1098979471933243428) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 26939175837705) (lf 837761900606865448) (lf 26939175837705) (lf 26939175837705)) (node (lf 33538930286629) (lf 95667980976156) (lf 33538930286629) (lf 33538930286629)) (node (lf 123159866687700) (lf 765686706262343688) (lf 123159866687700) (lf 123159866687700)) (node (lf 974959) (lf 972878680487821360) (lf 974959) (lf 974959))) (node (node (lf 14698127515) (lf 16107044931) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550600218) (lf 1008901980485484590) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 91263491948556) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 118753430536252) (lf 3490079) (lf 3490079))) (node (node (lf 1466531) (lf 6862945479326081286160) (lf 1466531) (lf 1466531)) (node (lf 15369543813) (lf 119859653066816) (lf 15369543813) (lf 15369543813)) (node (lf 16175177963) (lf 945837291111579668) (lf 16175177963) (lf 16175177963)) (lf 3424597))) (node (node (node (lf 10134560903) (lf 1008895936393117712) (lf 10134560903) (lf 10134560903)) (node (lf 26941189349415) (lf 11274616856) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327403610133) (lf 972858889748545556) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528440295513) (lf 1062958370958917668) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013756563) (lf 95668451344430) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 7822284264148849655836) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 74772964999176) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 107758314094640) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663780156267462668) (lf 1135023667417153620) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 11677925422) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443613413) (lf 97860561813516) (lf 16443613413) (lf 16443613413)) (node (lf 3277107) (lf 945864779573641286) (lf 3277107) (lf 3277107))) (node (node (lf 8486322024707362447522) (lf 819734300642934800) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175256455500754599946) (lf 131955623329876) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943823) (lf 7453367392674450538516) (lf 16040943823) (lf 16040943823)) (lf 3440993))) (node (node (node (lf 92918464454789) (lf 1597464) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583703087) (lf 123151745187864) (lf 7583703087) (lf 7583703087)) (node (lf 1098997070630109380) (lf 909820589593149482) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8255332411) (lf 972868784883105830) (lf 8255332411) (lf 8255332411))) (node (node (lf 116558232961156) (lf 138549404860468) (lf 116558232961156) (lf 116558232961156)) (node (lf 1515577) (lf 8265123215508996046876) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 1044909887320358920) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 1062968266563715120) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614215221262) (lf 702640708586242064) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 1008911876090232884) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 1062958370958917644) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 57727649128485) (lf 9297978747454954586128) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 16912449656) (lf 1695823) (lf 1695823)) (node (lf 141303419347177) (lf 828753594659684388) (lf 141303419347177) (lf 141303419347177)) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 102816082649227) (lf 138548129792016) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438002440724053245970) (lf 909801897895477256) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867123) (lf 127550328537124) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956871) (lf 864780749122306076) (lf 9731956871) (lf 9731956871)) (node (lf 1089971177395601554) (lf 1080987063388209176) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332287348821) (lf 1062958370959122502) (lf 53332287348821) (lf 53332287348821)) (node (lf 114852675792886373586534460) (lf 1098971775352143914) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84628054252196339615170568) (lf 13087801408) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279021593) (lf 116559507521576) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892581) (lf 101158828146700) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 7969876246530466807864) (lf 3490073) (lf 3490073))) (node (node (lf 10805813393) (lf 6862891436130552741904) (lf 10805813393) (lf 10805813393)) (node (lf 680003) (lf 138550679928886) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 1062930883167944724) (lf 16040960235) (lf 16040960235)) (lf 3260747))) (node (node (node (lf 2483134469) (lf 79169333919760) (lf 2483134469) (lf 2483134469)) (node (lf 4094042149) (lf 1080943083460100112) (lf 4094042149) (lf 4094042149)) (node (lf 48933972369429) (lf 122610042732556) (lf 48933972369429) (lf 48933972369429)) (node (lf 138554908639444) (lf 118753161871396) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 9731956873) (lf 95668450787374) (lf 9731956873) (lf 9731956873)) (node (lf 64325255864357) (lf 8855220867485170778140) (lf 64325255864357) (lf 64325255864357)) (node (lf 15034163412) (lf 882780298318807048) (lf 15034163412) (lf 15034163412)) (node (lf 2105595) (lf 1098979471933243440) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 16913031292) (lf 14698111115) (lf 14698111115)) (node (lf 1126004372998078634) (lf 8264961095818015064110) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852597349) (lf 828755793682972684) (lf 7852597349) (lf 7852597349)) (node (lf 3260709) (lf 7969903274725300846660) (lf 3260709) (lf 3260709))) (node (node (lf 88255274414891845003001860) (lf 8043537100045640073232) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027664488512300269574) (lf 138551351017536) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16980517101) (lf 1062930883168043028) (lf 16980517101) (lf 16980517101)) (lf 3490135))) (node (node (node (lf 13355835527) (lf 107212048367632) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 11677319192) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135043605) (lf 12818186276) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305946681) (lf 1062964968028782628) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 46731190542357) (lf 107214866432052) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 116558702215196) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057749) (lf 6789149491433807593480) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034785) (lf 945864778902454320) (lf 8658034785) (lf 8658034785))) (node (node (lf 87971467575444) (lf 1008926176385433690) (lf 87971467575444) (lf 87971467575444)) (node (lf 4362575901) (lf 8265105211006091182126) (lf 4362575901) (lf 4362575901)) (node (lf 1892455) (lf 101161244229644) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 8707836089169320017990) (lf 3391797) (lf 3391797))) (node (node (lf 1384489) (lf 927820693310439440) (lf 1384489) (lf 1384489)) (node (lf 14698537163) (lf 123159664394326) (lf 14698537163) (lf 14698537163)) (node (lf 16040714415) (lf 9002893894868871446548) (lf 16040714415) (lf 16040714415)) (lf 3539297))) (node (node (node (lf 92368641532038) (lf 117660831105048) (lf 92368641532038) (lf 92368641532038)) (node (lf 3288670225) (lf 12214255640) (lf 3288670225) (lf 3288670225)) (node (lf 1098997070629994644) (lf 6376095792) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16980599019) (lf 7969876236634862157862) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677910035) (lf 927848737836482614) (lf 1677910035) (lf 1677910035)) (node (lf 66524279136309) (lf 783718697629237288) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827023) (lf 8560117987306438590472) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 134148203970608) (lf 3326211) (lf 3326211))) (node (node (lf 1564833) (lf 819734300642705424) (lf 1564833) (lf 1564833)) (node (lf 35738222010417) (lf 14227767348) (lf 35738222010417) (lf 35738222010417)) (node (lf 13282196226605860044900) (lf 972892974139195404) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3473729)) (node (node (lf 31339370061833) (lf 8264979093723850162192) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893198023) (lf 8265105228598277226574) (lf 13893198023) (lf 13893198023)) (node (lf 1153054011731837160) (lf 1062940778772611108) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3539313)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 1053944578863022218) (lf 8265096187314162008080) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605361361107) (lf 93464864047116) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727329169461) (lf 97860561813540) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892706443) (lf 981891931620196380) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579237) (lf 7084306414808068325404) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348761) (lf 1044946171204460618) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153060609606975724) (lf 97862709297200) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1946378259) (lf 14227767331) (lf 1946378259) (lf 1946378259)) (node (lf 12416630952) (lf 131952670539816) (lf 12416630952) (lf 12416630952)) (node (lf 1876131) (lf 111055640756236) (lf 1876131) (lf 1876131)) (node (lf 3440925) (lf 9003056044246666379320) (lf 3440925) (lf 3440925))) (node (node (lf 15100813457) (lf 7822122127965194256400) (lf 15100813457) (lf 15100813457)) (node (lf 1728707) (lf 105565599039546) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 765693304540315668) (lf 16040943787) (lf 16040943787)) (lf 3457359))) (node (node (node (lf 4630814725) (lf 837759150552727568) (lf 4630814725) (lf 4630814725)) (node (lf 7315365937) (lf 819740897712504856) (lf 7315365937) (lf 7315365937)) (node (lf 64327135158341) (lf 81370236092436) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 134148203708452) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422724115) (lf 13087653934) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299797) (lf 954848888547082268) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357961242) (lf 9002677715489687502856) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 6174507056) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 1008919579315667022) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026805) (lf 8264979110216524578862) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693637) (lf 101158828245004) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 972885277826285636) (lf 3309863) (lf 3309863))) (node (node (lf 88859811120682653817520134) (lf 9297915697060171284496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 117661569302606) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 8560090972305744085012) (lf 7584211023) (lf 7584211023)) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 95668450738200) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 855780147877691534) (lf 1008901980485435416) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307530389) (lf 111057050353700) (lf 119311307530389) (lf 119311307530389)) (node (lf 113643491687329514818043960) (lf 1098997064119549988) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 83418980732527781374738436) (lf 1597492) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802102669479) (lf 10469965852) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839492374438441861204) (lf 801715503818473480) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8657838145) (lf 111056849027120) (lf 8657838145) (lf 8657838145))) (node (node (lf 270363) (lf 1080987068958376032) (lf 270363) (lf 270363)) (node (lf 8389107765) (lf 1080959576134516782) (lf 8389107765) (lf 8389107765)) (node (lf 16040927463) (lf 108856349261836) (lf 16040927463) (lf 16040927463)) (node (lf 3424567) (lf 9002984000946279481426) (lf 3424567) (lf 3424567))) (node (node (lf 57727112241189) (lf 1080943082922737680) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698504331) (lf 131956025983066) (lf 14698504331) (lf 14698504331)) (node (lf 62129856913457) (lf 9002956945263654748180) (lf 62129856913457) (lf 62129856913457)) (lf 3260771))) (node (node (node (lf 5033517067) (lf 131954482479128) (lf 5033517067) (lf 5033517067)) (node (lf 7583703057) (lf 1008911876090232856) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038939215151126) (lf 909828286174543928) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315707) (lf 93462515286058) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691175955) (lf 1080963977066709046) (lf 3691175955) (lf 3691175955)) (node (lf 31339772715033) (lf 8855220874082240544808) (lf 31339772715033) (lf 31339772715033)) (node (lf 106390194929471084095537184) (lf 9002983960264349253640) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293449) (lf 828760191998033970) (lf 3293449) (lf 3293449))) (node (node (lf 1237135) (lf 927820693310210064) (lf 1237135) (lf 1237135)) (node (lf 96718788228421268288176160) (lf 16107044916) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 132506789388457) (lf 129749620588556) (lf 132506789388457) (lf 132506789388457)) (lf 3178821)) (node (node (lf 101716168335497) (lf 105562780467216) (lf 101716168335497) (lf 101716168335497)) (node (lf 1843407) (lf 8265123247394833252438) (lf 1843407) (lf 1843407)) (node (lf 7718199347) (lf 972870983906312228) (lf 7718199347) (lf 7718199347)) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3506553) (lf 90119) (lf 90119)) (node (lf 127555698237606) (lf 8855301925681393827856) (lf 127555698237606) (lf 127555698237606)) (node (lf 1843345) (lf 1080987063925211232) (lf 1843345) (lf 1843345)) (node (lf 16577880275) (lf 4026925092) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946296333) (lf 878297595318222876) (lf 1946296333) (lf 1946296333)) (node (lf 92487031301390908245950482) (lf 15033171992) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441649815) (lf 909834883244310596) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329366109) (lf 1044928579018031146) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642887) (lf 13087752250) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023605) (lf 100066832859176) (lf 66524816023605) (lf 66524816023605)) (node (lf 1153045214564909216) (lf 828743699054886924) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3490065) (lf 9002983983354093436978) (lf 3490065) (lf 3490065))) (node (node (lf 6509830173) (lf 1080943082922508304) (lf 6509830173) (lf 6509830173)) (node (lf 1153027620231119008) (lf 1008923970718318644) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131957033582760) (lf 828743699055018004) (lf 131957033582760) (lf 131957033582760)) (lf 3342661))) (node (node (node (lf 1597587) (lf 107212047581200) (lf 1597587) (lf 1597587)) (node (lf 7315267627) (lf 963849493148254224) (lf 7315267627) (lf 7315267627)) (node (lf 8929188018558074372242) (lf 12818284556) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 972878680487821348) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9346855575561) (lf 107212853674012) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 9297915703657241051164) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769369) (lf 127550328922204) (lf 66526963769369) (lf 66526963769369)) (node (lf 1056887) (lf 891813885987192880) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 15033720928) (lf 10537361555) (lf 10537361555)) (node (lf 67623924949019) (lf 864786790262145070) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990891) (lf 129749620129804) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 972888576092618812) (lf 3408159) (lf 3408159))) (node (node (lf 417827) (lf 9297861653864642740240) (lf 417827) (lf 417827)) (node (lf 11953940565910645915652) (lf 8855446063959214129210) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389501035) (lf 81367887380500) (lf 8389501035) (lf 8389501035)) (lf 3277139))) (node (node (node (lf 4764803079) (lf 13087408144) (lf 4764803079) (lf 4764803079)) (node (lf 7315365901) (lf 85769960259608) (lf 7315365901) (lf 7315365901)) (node (lf 51133264076821) (lf 891794096455729172) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781975) (lf 1098986069003108388) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 1008901984982138926) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 819740902141902876) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9224371956382669815962) (lf 74770817515528) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 909834881834975280) (lf 1958079) (lf 1958079))) (node (node (lf 85837127537679366701088780) (lf 1008922877850550356) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570860085) (lf 116559910174766) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906709733) (lf 127550328537100) (lf 15906709733) (lf 15906709733)) (node (lf 3457327) (lf 7748542346939895201862) (lf 3457327) (lf 3457327))) (node (node (lf 127005875314855) (lf 8855220860888101011472) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575395639430) (lf 117661971955796) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194343) (lf 882786895388966932) (lf 16175194343) (lf 16175194343)) (lf 3318163))) (node (node (node (lf 9740061028098481635332) (lf 107214866432024) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288719401) (lf 105557411659800) (lf 3288719401) (lf 3288719401)) (node (lf 119311307415701) (lf 105014769352746) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389615723) (lf 1099008059235991588) (lf 8389615723) (lf 8389615723))) (node (node (lf 85771907383428) (lf 123158389325876) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 8265096193911231774748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 945830694041813000) (lf 794719) (lf 794719)) (node (lf 17248821441) (lf 1098993765584617520) (lf 17248821441) (lf 17248821441))) (node (node (lf 778267) (lf 131954482544752) (lf 778267) (lf 778267)) (node (lf 516151) (lf 100063611633716) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 134148203708428) (lf 16040911015) (lf 16040911015)) (lf 3440955)) (node (node (lf 57727112241161) (lf 8264961079325340647440) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906463941) (lf 138553498501216) (lf 15906463941) (lf 15906463941)) (node (lf 132507192107241) (lf 9003056024455457079316) (lf 132507192107241) (lf 132507192107241)) (lf 3309929)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 127555698237576) (lf 123154966773776) (lf 127555698237576) (lf 127555698237576)) (node (lf 50033618231379) (lf 74771018940424) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 115454224236580) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 878301993364799516) (lf 5301739535) (lf 5301739535)) (node (lf 133602945163411) (lf 981897974504865816) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061472918) (lf 1062957271447494724) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658419772) (lf 1062942977796046890) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 48929945346057) (lf 102265521111098) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953443865) (lf 8855301938875533361192) (lf 35737953443865) (lf 35737953443865)) (node (lf 942183) (lf 91262015537164) (lf 942183) (lf 942183)) (node (lf 3375385) (lf 101161244262456) (lf 3375385) (lf 3375385))) (node (node (lf 4362346513) (lf 6420169578360718196752) (lf 4362346513) (lf 4362346513)) (node (lf 565315) (lf 864791192066850870) (lf 565315) (lf 565315)) (node (lf 7449960523) (lf 972858889278357524) (lf 7449960523) (lf 7449960523)) (lf 3162443))) (node (node (node (lf 2483101701) (lf 878294295977984016) (lf 2483101701) (lf 2483101701)) (node (lf 4093992973) (lf 8855446040869469945872) (lf 4093992973) (lf 4093992973)) (node (lf 51133264076883) (lf 111057050353676) (lf 51133264076883) (lf 51133264076883)) (node (lf 138554908754132) (lf 107756703416356) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 10035244966473436872716) (lf 11275624488) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 33538930286613) (lf 7600842270470639566876) (lf 33538930286613) (lf 33538930286613)) (node (lf 123159866687700) (lf 74770012012552) (lf 123159866687700) (lf 123159866687700)) (node (lf 909407) (lf 101161244229680) (lf 909407) (lf 909407))) (node (node (lf 12550627475) (lf 16107724912) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 1080959575597154350) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990819) (lf 909818389160312844) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 1098997064119550012) (lf 3522847) (lf 3522847))) (node (node (lf 3557105701) (lf 7084306408210998558736) (lf 3557105701) (lf 3557105701)) (node (lf 1026937276495052932) (lf 123158187999296) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16980484331) (lf 972858889278455828) (lf 16980484331) (lf 16980484331)) (lf 3359063))) (node (node (node (lf 11208302727) (lf 1008913528579162128) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 95661001654296) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672045637) (lf 81370236551188) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440295481) (lf 972888576092618788) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161436819) (lf 107214061633582) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 8265006121918684200988) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605909) (lf 1044909887320260616) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067553) (lf 1044942872669356080) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736230924) (lf 981902379597906006) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4362575925) (lf 138550143057966) (lf 4362575925) (lf 4362575925)) (node (lf 15906676933) (lf 101159096745996) (lf 15906676933) (lf 15906676933)) (node (lf 3309875) (lf 8707809067571555745862) (lf 3309875) (lf 3309875))) (node (node (lf 8486285992611741450374) (lf 837748699420852240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328513094792527882) (lf 14228062292) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943791) (lf 7748515297854340235284) (lf 16040943791) (lf 16040943791)) (lf 3473761))) (node (node (node (lf 79174032212100) (lf 113262784528408) (lf 79174032212100) (lf 79174032212100)) (node (lf 62126769446959) (lf 131948911951896) (lf 62126769446959) (lf 62126769446959)) (node (lf 972894631594852500) (lf 6375833648) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8255266875) (lf 1044926379994775590) (lf 8255266875) (lf 8255266875))) (node (node (lf 954848892909928580) (lf 837769597188259894) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953558581) (lf 9298140883638609985564) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843423) (lf 1062924286098276360) (lf 1843423) (lf 1843423)) (node (lf 3227907) (lf 1098997064119550000) (lf 3227907) (lf 3227907))) (node (node (lf 1319067) (lf 756683904919994384) (lf 1319067) (lf 1319067)) (node (lf 1564855) (lf 1080969471201902644) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 945866977925742604) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375425)) (node (node (lf 31338833158153) (lf 102264245534736) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197556295) (lf 8043735292514105196622) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175177961) (lf 91263491948580) (lf 16175177961) (lf 16175177961)) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 837765199679471754) (lf 8043708236831480463376) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438020455122562727954) (lf 81370235961356) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 129749620228132) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745239183) (lf 13087506460) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376418857106) (lf 131949449314328) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526426882133) (lf 945866978798223434) (lf 66526426882133) (lf 66526426882133)) (node (lf 139105067245805) (lf 828760191729549360) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84628054252200188107210760) (lf 107215269593152) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115288719529) (lf 117659019165736) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925349) (lf 4026826764) (lf 1925349) (lf 1925349)) (node (lf 3244315) (lf 7969903268128231079992) (lf 3244315) (lf 3244315))) (node (node (lf 12953329821) (lf 7084252365015470014480) (lf 12953329821) (lf 12953329821)) (node (lf 1614019) (lf 8043708257722201391158) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 1098959680723779604) (lf 16846266603) (lf 16846266603)) (lf 3293515))) (node (node (node (lf 4630618117) (lf 107212047810576) (lf 4630618117) (lf 4630618117)) (node (lf 3288637453) (lf 9298239956233342550032) (lf 3288637453) (lf 3288637453)) (node (lf 51132995625029) (lf 6376095756) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 6174507044) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 107214061076526) (lf 10805715081) (lf 10805715081)) (node (lf 64325255864341) (lf 783712105122873372) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 666607514057605128) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 107756703416368) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 954876383787122766) (lf 14698373275) (lf 14698373275)) (node (lf 1126004372998078618) (lf 8855256906177794457646) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258181) (lf 93462515236876) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 7969939303522319876164) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 8264898028930557345808) (lf 1368103) (lf 1368103)) (node (lf 12027736546106338197510) (lf 8043708263219759530048) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980484325) (lf 1098959680723877908) (lf 16980484325) (lf 16980484325)) (lf 3211609))) (node (node (node (lf 11208417415) (lf 1134996725959720976) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943849737030778894) (lf 927837185984806936) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974726248130400518164) (lf 6375735332) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66527500640313) (lf 118753430536228) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 29138736029701) (lf 105564055535668) (lf 29138736029701) (lf 29138736029701)) (node (lf 101717107957911) (lf 119857237147676) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555767837) (lf 8560036922513145774088) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034753) (lf 972886377069330480) (lf 8658034753) (lf 8658034753))) (node (node (lf 10738704538) (lf 1080983768276009050) (lf 10738704538) (lf 10738704538)) (node (lf 8389140541) (lf 8855446057362144362542) (lf 8389140541) (lf 8389140541)) (node (lf 7047274567) (lf 1044936275599491084) (lf 7047274567) (lf 7047274567)) (node (lf 3424565) (lf 945866978596896842) (lf 3424565) (lf 3424565))) (node (node (lf 26940786663461) (lf 954842291477315600) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772278987) (lf 131955757547606) (lf 15772278987) (lf 15772278987)) (node (lf 8855513644349823500462) (lf 7969903248337021779988) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162467))) (node (node (node (lf 92368641532036) (lf 119859854393368) (lf 92368641532036) (lf 92368641532036)) (node (lf 7583703081) (lf 1080963973643681816) (lf 7583703081) (lf 7583703081)) (node (lf 1761367) (lf 129755190755376) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 8707908129171172032550) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910023) (lf 954870335600754742) (lf 1677910023) (lf 1677910023)) (node (lf 35737953558569) (lf 7084333443002902364200) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843297) (lf 74772965195784) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 1062977062656868400) (lf 3350935) (lf 3350935))) (node (node (lf 1269911) (lf 837748699420622864) (lf 1269911) (lf 1269911)) (node (lf 96716463925156082222497824) (lf 14362001460) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13282160193960349040680) (lf 1062964968028782604) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3506497)) (node (node (lf 57728186064937) (lf 8855274904083629555728) (lf 57728186064937) (lf 57728186064937)) (node (lf 16040714439) (lf 8265123242996786741326) (lf 16040714439) (lf 16040714439)) (node (lf 1990771) (lf 93461709930532) (lf 1990771) (lf 1990771)) (lf 3178869)))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (node (lf 8633913991695749628042) (lf 8855391997673941401616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410819158163) (lf 12818186252) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434676557187077582389332) (lf 972875381952888868) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222791) (lf 1008913529384468508) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864371) (lf 92369446043676) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526426882073) (lf 1062960569982378058) (lf 66526426882073) (lf 66526426882073)) (node (lf 140754468946164) (lf 1044932977064558640) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 3959660571) (lf 14227767363) (lf 3959660571) (lf 3959660571)) (node (lf 12886417576) (lf 11275272232) (lf 12886417576) (lf 12886417576)) (node (lf 1925351) (lf 115454224138252) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 972885277557686332) (lf 3473693) (lf 3473693))) (node (node (lf 15101075617) (lf 8043483056850111528976) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 116560715481146) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 7231889370199221420052) (lf 16846250155) (lf 16846250155)) (lf 3490127))) (node (node (node (lf 10000343173) (lf 878304191582781456) (lf 10000343173) (lf 10000343173)) (node (lf 7315267597) (lf 864776894657298456) (lf 7315267597) (lf 7315267597)) (node (lf 46734814781461) (lf 747678908379611156) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 945863679390810148) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 927848737299611694) (lf 5570207763) (lf 5570207763)) (node (lf 64324987297813) (lf 1008892084880834588) (lf 64324987297813) (lf 64324987297813)) (node (lf 1126021967331868874) (lf 747672307484622856) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2056431) (lf 127550328635440) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 1080977173353726030) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362575931) (lf 8855274920576303972398) (lf 4362575931) (lf 4362575931)) (node (lf 7315693605) (lf 4026925068) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 8560262135479863541828) (lf 3326247) (lf 3326247))) (node (node (lf 100617059377319) (lf 783705503489703952) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393151111) (lf 119860592590926) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584210991) (lf 9002812830075578630164) (lf 7584210991) (lf 7584210991)) (lf 3490139))) (node (node (node (lf 1122313) (lf 107214061027352) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260774) (lf 1080959575597105176) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470319301) (lf 122610042732580) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445145505848) (lf 127550328897572) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 83418980840614172431630340) (lf 116561319460916) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 100617327796375) (lf 138548935098396) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839366271999406669852) (lf 828737101985349640) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249050865) (lf 1044946171204288560) (lf 17249050865) (lf 17249050865))) (node (node (lf 270359) (lf 123158389522528) (lf 270359) (lf 270359)) (node (lf 68723570810909) (lf 9298239972726016966702) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577798375) (lf 118753161871372) (lf 16577798375) (lf 16577798375)) (node (lf 3506487) (lf 1098993765584699474) (lf 3506487) (lf 3506487))) (node (node (lf 31339370061863) (lf 1134986279256490000) (lf 31339370061863) (lf 31339370061863)) (node (lf 129207314800843) (lf 14630715482) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926084186217) (lf 972858889547218964) (lf 70926084186217) (lf 70926084186217)) (lf 3309923))) (node (node (node (lf 11476787339) (lf 10939727896) (lf 11476787339) (lf 11476787339)) (node (lf 62125695639569) (lf 105561169854488) (lf 62125695639569) (lf 62125695639569)) (node (lf 103367511432038939215052822) (lf 107758515421244) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250203) (lf 882798990016774186) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 1080971125167358006) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136297) (lf 783718702192640040) (lf 66524279136297) (lf 66524279136297)) (node (lf 12987084341976450695200) (lf 1044909887320719368) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326221) (lf 9002839868166017318962) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140627507527822) (lf 954842291477086224) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 96718788228421268019740704) (lf 983092) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131957033582820) (lf 1062977062656868364) (lf 131957033582820) (lf 131957033582820)) (lf 3195205)) (node (node (lf 128105521160359) (lf 7822284257551779889168) (lf 128105521160359) (lf 128105521160359)) (node (lf 1974479) (lf 8855446079352376918102) (lf 1974479) (lf 1974479)) (node (lf 16577896691) (lf 1044928579017981988) (lf 16577896691) (lf 16577896691)) (lf 3375481))))) (node (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 127554691580040) (lf 864770301345923088) (lf 127554691580040) (lf 127554691580040)) (node (lf 1974417) (lf 9298240000213807661152) (lf 1974417) (lf 1974417)) (node (lf 16577880243) (lf 107756703318052) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887580933094851559428) (lf 89620667072540) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 92487031319405306755432466) (lf 16107044888) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002144061571270) (lf 945863680263340100) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329366077) (lf 1062942977795948586) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429905047) (lf 1008913531397734458) (lf 14429905047) (lf 14429905047)) (node (lf 31339638497305) (lf 102265856147496) (lf 31339638497305) (lf 31339638497305)) (node (lf 876645) (lf 81367887151116) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 1098976173398655026) (lf 3522833) (lf 3522833))) (node (node (lf 2214797329) (lf 79172890460176) (lf 2214797329) (lf 2214797329)) (node (lf 140750441922720) (lf 1080987063388209204) (lf 140750441922720) (lf 140750441922720)) (node (lf 131957033566376) (lf 81367887282196) (lf 131957033566376) (lf 131957033566376)) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 734172510832263184) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4093992997) (lf 8265123208911926280208) (lf 4093992997) (lf 4093992997)) (node (lf 8929206032956583854226) (lf 6375833612) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664461525) (lf 1044936275599491108) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 26939175854093) (lf 1134996726765027356) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412517) (lf 783712100559470620) (lf 64324987412517) (lf 64324987412517)) (node (lf 12691900407449987498068) (lf 129749620613212) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1007735) (lf 909828284765110320) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 15033983072) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665770) (lf 11677368366) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925315) (lf 134148203511820) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 972892974139195452) (lf 3440927) (lf 3440927))) (node (node (lf 1368227) (lf 6420223621556246741008) (lf 1368227) (lf 1368227)) (node (lf 11953940565910645915652) (lf 116561118134336) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389533805) (lf 882786895388868628) (lf 8389533805) (lf 8389533805)) (lf 3293523))) (node (node (node (lf 4765048839) (lf 954870333050617872) (lf 4765048839) (lf 4765048839)) (node (lf 11068532865973654683660) (lf 92362466721816) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 64327403610181) (lf 909808494965243924) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781943) (lf 945864778902454308) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 1008913530592428078) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 102265050841116) (lf 1499191) (lf 1499191)) (node (lf 53332555817045) (lf 882780298319003656) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445859000902036996286) (lf 945863679390810160) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736280084) (lf 1080980471888609364) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124061) (lf 123156980039726) (lf 4094124061) (lf 4094124061)) (node (lf 16443580645) (lf 129749620228108) (lf 16443580645) (lf 16443580645)) (node (lf 3506479) (lf 7969903275824812474438) (lf 3506479) (lf 3506479))) (node (node (lf 127005875364007) (lf 783705508053106704) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 119860995244116) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 972858889278554132) (lf 16175194319) (lf 16175194319)) (lf 3375457))) (node (node (node (lf 9740061028098951421956) (lf 107215269134360) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 4362477615) (lf 426008) (lf 4362477615) (lf 4362477615)) (node (lf 134704738771093) (lf 93464864096298) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389615707) (lf 828753594659766310) (lf 8389615707) (lf 8389615707))) (node (node (lf 954848892909928580) (lf 131952334995508) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 8855392004271011168284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 972852292208689160) (lf 778331) (lf 778331)) (node (lf 1157563658807279808) (lf 118753430536240) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 188431) (lf 1135039058432458864) (lf 188431) (lf 188431)) (node (lf 516143) (lf 12482723892) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 972885277557686284) (lf 16577781959) (lf 16577781959)) (lf 3506491)) (node (node (lf 31339370061861) (lf 8855256889685120040976) (lf 31339370061861) (lf 31339370061861)) (node (lf 1941701) (lf 16107110512) (lf 1941701) (lf 1941701)) (node (lf 16175194349) (lf 765703198936973348) (lf 16175194349) (lf 16175194349)) (lf 3342697)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 131951059927056) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 74773166424072) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 118753161773092) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 837759151358033948) (lf 5301985295) (lf 5301985295)) (node (lf 133603213598867) (lf 1008919572671741976) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798001593970114710) (lf 909835982755938374) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 1098971775351881770) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84626873552489231146975240) (lf 107214866939962) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524816023593) (lf 9298023796645367906344) (lf 66524816023593) (lf 66524816023593)) (node (lf 942187) (lf 93461307228172) (lf 942187) (lf 942187)) (node (lf 3408153) (lf 1098979471933276216) (lf 3408153) (lf 3408153))) (node (node (lf 6509830161) (lf 702640710196887568) (lf 6509830161) (lf 6509830161)) (node (lf 581699) (lf 131953610063926) (lf 581699) (lf 581699)) (node (lf 8255266891) (lf 81370034765844) (lf 8255266891) (lf 8255266891)) (lf 3195211))) (node (node (node (lf 4630585349) (lf 79168327147536) (lf 4630585349) (lf 4630585349)) (node (lf 7315365931) (lf 1008885489422041104) (lf 7315365931) (lf 7315365931)) (node (lf 48933972369477) (lf 115455096930316) (lf 48933972369477) (lf 48933972369477)) (node (lf 134706416615636) (lf 108856349261860) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10035244966473436872712) (lf 13087604776) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 64325524332597) (lf 7822203199355556839452) (lf 64325524332597) (lf 64325524332597)) (node (lf 14564376788) (lf 828737101985054728) (lf 14564376788) (lf 14564376788)) (node (lf 909375) (lf 1044936275599491120) (lf 909375) (lf 909375))) (node (node (lf 14698111123) (lf 1597560) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109995) (lf 1135002771930906670) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 1044926379994693644) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 127550328897596) (lf 3178789) (lf 3178789))) (node (node (lf 3557072901) (lf 92368640737296) (lf 3557072901) (lf 3557072901)) (node (lf 1630279) (lf 131954281152576) (lf 1630279) (lf 1630279)) (node (lf 139104396091621) (lf 81370034864148) (lf 139104396091621) (lf 139104396091621)) (lf 3408215))) (node (node (node (lf 13355786375) (lf 1080953530431176720) (lf 13355786375) (lf 13355786375)) (node (lf 25841409253391) (lf 837765192095219736) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995510293) (lf 1044916484390510612) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077785) (lf 1062960569982205988) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1220629) (lf 107214597963828) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 8855301932278463594524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 1098953083654012936) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067521) (lf 1098986069003108400) (lf 8658067521) (lf 8658067521))) (node (node (lf 87971467575444) (lf 1008923977362178134) (lf 87971467575444) (lf 87971467575444)) (node (lf 35738221977629) (lf 8265069182209072152622) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443547845) (lf 882806686598234124) (lf 16443547845) (lf 16443547845)) (node (lf 3326259) (lf 9002956972751445442630) (lf 3326259) (lf 3326259))) (node (node (lf 8486322021408760414342) (lf 864770297587728400) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328519691862294538) (lf 138552693194836) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911055) (lf 7969876226739257507860) (lf 16040911055) (lf 16040911055)) (lf 3490145))) (node (node (node (lf 756683911430455428) (lf 116561319460888) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695688721) (lf 8053489688) (lf 62125695688721) (lf 62125695688721)) (node (lf 1098997070630109332) (lf 107758515421232) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8255135803) (lf 828753594928267302) (lf 8255135803) (lf 8255135803))) (node (node (lf 116558702747780) (lf 878307492667850806) (lf 116558702747780) (lf 116558702747780)) (node (lf 31339772813353) (lf 8855446047466539712540) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827035) (lf 1098953083654111240) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 127550328897584) (lf 3285391) (lf 3285391))) (node (node (lf 1319063) (lf 783705503086870544) (lf 1319063) (lf 1319063)) (node (lf 1564847) (lf 105561169854516) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 972888576092618764) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 57728185999397) (lf 7822257235954015617040) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322920488879339945998) (lf 8265096221399022469198) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952557) (lf 972868784883023908) (lf 17248952557) (lf 17248952557)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 1053944579064422562) (lf 8265069165716397735952) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120410953392339) (lf 6375637004) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867061) (lf 134148203610148) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892722831) (lf 954870333855924252) (lf 13892722831) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 6420223628153316507676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106603545) (lf 972888576562495562) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304224719085) (lf 97860561813552) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84628054252200188107194376) (lf 1135012670153392192) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105565532897448) (lf 119858042454056) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990885) (lf 107756703219724) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 7969939296925250109496) (lf 3375389) (lf 3375389))) (node (node (lf 15100813469) (lf 85771570872336) (lf 15100813469) (lf 15100813469)) (node (lf 1630403) (lf 8855446061760190873654) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 747678906030800916) (lf 15906726091) (lf 15906726091)) (lf 3342667))) (node (node (node (lf 2483200005) (lf 819744752043212816) (lf 2483200005) (lf 2483200005)) (node (lf 7315267621) (lf 1134986279257047056) (lf 7315267621) (lf 7315267621)) (node (lf 64327672045651) (lf 127550328922124) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147507) (lf 127550328635428) (lf 8121147507) (lf 8121147507))) (node (node (lf 87970662170760) (lf 878301994572759086) (lf 87970662170760) (lf 87970662170760)) (node (lf 33538661720085) (lf 864776894657495068) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398278219) (lf 666607514862911496) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105583) (lf 108856349261872) (lf 2105583) (lf 2105583))) (node (node (lf 1286173) (lf 963883583041880142) (lf 1286173) (lf 1286173)) (node (lf 1126004372998013082) (lf 819750797746552878) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047258149) (lf 1062942977795899404) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 945863680062013508) (lf 3326245) (lf 3326245))) (node (node (lf 56628540203047) (lf 8855193839290336739344) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736550504384708614) (lf 8855392024062220468288) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135039063399416036) (lf 801722101559345172) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277145))) (node (node (node (lf 13355901063) (lf 1135014318145765392) (lf 13355901063) (lf 13355901063)) (node (lf 96218744414351) (lf 954858784151683096) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307530437) (lf 105015708942372) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445950943288) (lf 1044953867785797668) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 46732801155093) (lf 107215269134388) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669491) (lf 123155772080156) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057693) (lf 765686706665242632) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 108857825738800) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537353364) (lf 119859854639194) (lf 10537353364) (lf 10537353364)) (node (lf 68723839311901) (lf 1008901982096457774) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 1062950674377408524) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 9002956974950468698186) (lf 3359031) (lf 3359031))) (node (node (lf 31338833174565) (lf 981863889644191760) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893197963) (lf 14362280022) (lf 13893197963) (lf 13893197963)) (node (lf 1974385) (lf 7969939277134040809492) (lf 1974385) (lf 1974385)) (lf 3195235))) (node (node (node (lf 5033271307) (lf 123158389325848) (lf 5033271307) (lf 5033271307)) (node (lf 4362477585) (lf 100063611633688) (lf 4362477585) (lf 4362477585)) (node (lf 48934106587207) (lf 129749620613168) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980598971) (lf 801734195516145706) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691192343) (lf 981891933365026870) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558553) (lf 95668786282536) (lf 35737953558553) (lf 35737953558553)) (node (lf 12987084341976450695256) (lf 8560172030501967134728) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3178761) (lf 1099005860212703280) (lf 3178761) (lf 3178761))) (node (node (lf 1269903) (lf 864770297587499024) (lf 1269903) (lf 1269903)) (node (lf 96718788228421268288241712) (lf 14630469684) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13282196222757368004648) (lf 118753430536204) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3522881)) (node (node (lf 57727649128457) (lf 837748703581650960) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893165199) (lf 8855419053356566134862) (lf 13893165199) (lf 13893165199)) (node (lf 7852679251) (lf 828755793682972708) (lf 7852679251) (lf 7852679251)) (lf 3277173)))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 3288686629) (lf 954842293893496848) (lf 3288686629) (lf 3288686629)) (node (lf 133605361377491) (lf 6375735308) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434528969722038816768052) (lf 1044932977064558628) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13892706439) (lf 1080953531236483100) (lf 13892706439) (lf 13892706439)) (node (lf 33538661834789) (lf 7822176177757792567324) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526963769429) (lf 115455097012306) (lf 66526963769429) (lf 66526963769429)) (node (lf 140754468946156) (lf 1098976173398310960) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 6107144219) (lf 14228676692) (lf 6107144219) (lf 6107144219)) (node (lf 1531963) (lf 138549740404776) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 118753161674764) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 1098986069003108412) (lf 3490077) (lf 3490077))) (node (node (lf 1008911880453062800) (lf 8264843985735028801552) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1459221260487139394) (lf 131953878499386) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15772246187) (lf 7453250299084138692628) (lf 15772246187) (lf 15772246187)) (lf 3162451))) (node (node (node (lf 13221568645) (lf 864780748316999696) (lf 13221568645) (lf 13221568645)) (node (lf 4093943821) (lf 10469212184) (lf 4093943821) (lf 4093943821)) (node (lf 64327135158293) (lf 81370236190740) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 972885277557686308) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 954870335063883822) (lf 5570453523) (lf 5570453523)) (node (lf 93091568025198314593337380) (lf 1080949679992504348) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 999919527894007962) (lf 74770012209160) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2056383) (lf 129749620326448) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569877) (lf 113262784872526) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 105564793733166) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 107756703318028) (lf 7852564549) (lf 7852564549)) (node (lf 3440941) (lf 9002983993249698086980) (lf 3440941) (lf 3440941))) (node (node (lf 96218610196615) (lf 7084333429808762830864) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035945575865442498) (lf 123159127523406) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449960527) (lf 828743699323617300) (lf 7449960527) (lf 7449960527)) (lf 3178845))) (node (node (node (lf 13745036271623) (lf 10939170840) (lf 13745036271623) (lf 13745036271623)) (node (lf 1071961176664260750) (lf 95665565057048) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 117112149942421) (lf 129749620613156) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643749955257345633878072) (lf 129749620588580) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 83418980840616371454885892) (lf 117660831105076) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135801968418983) (lf 7822347314543632957468) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492374438441861148) (lf 74770817613832) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249050849) (lf 972892974139195440) (lf 17249050849) (lf 17249050849))) (node (node (lf 778273) (lf 1135030262339436640) (lf 778273) (lf 778273)) (node (lf 8389107741) (lf 1135002771931463726) (lf 8389107741) (lf 8389107741)) (node (lf 15638257863) (lf 6174507020) (lf 15638257863) (lf 15638257863)) (node (lf 3522871) (lf 1062968266563747928) (lf 3522871) (lf 3522871))) (node (node (lf 26940786663433) (lf 100065222246416) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058124478159274122) (lf 138553095848026) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 8560262109091584475156) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342691))) (node (node (node (lf 11476885643) (lf 13087211544) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446929) (lf 14227767320) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311441748167) (lf 111057050353724) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 891806189405732906) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 107214598504502) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 9297942731852075089960) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450662432) (lf 9003056017858387312648) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3375377) (lf 972875381952970802) (lf 3375377) (lf 3375377))) (node (node (lf 2214830105) (lf 963849490866044944) (lf 2214830105) (lf 2214830105)) (node (lf 141300197695649) (lf 16912449588) (lf 141300197695649) (lf 141300197695649)) (node (lf 1080992019110461608) (lf 1099008059235991564) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3227973)) (node (node (lf 128104447402121) (lf 7896071233846752313360) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695889) (lf 9298167937122211463254) (lf 1695889) (lf 1695889)) (node (lf 16846332147) (lf 1062942977795899428) (lf 16846332147) (lf 16846332147)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p21924 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe541d6438586d20e12539c36b14e539160c78e449f631b6c7d84fc38c1a3f0a7ccc38d1f31407e0cb85049f3f013c7cf4faf86c63eba7d2c38f1f493ede2778fb681d30dbc074425d86de0972131c36f04c50fe627983f8842b06a410a42198352086210bc1a9042d12f627784bc87bf0e641ef4a7d835629f2171c36d05c50b9e1b682e685d30db417444218736108219cc36b06710cce1b5833286630dac19841cf834e073a0e5c1a7039507460d381d0843706a410d429183560a42149c1ab052510a61cd842888470e6c21141c9834e07221e2c3970789123e278848e891b13c4246448b89e2122a170c36d05c10b961b682e49f030dac7c0429783560a5a14ac1ab052908760d4821c87870e5c1e143bf872e0efa1e0c3970781109e1cd8426890f13c4243448989e212221c1c36907050e061b48380898b13bc26244c189de130225fc4ef097d130e27784c29fc706a47f1501d832a3f1a7cbc4f11f2d3eb60d58fac9f3b0db47ce501b8fea187a80cc111202f1f2c388c8030e211c96392816aa02b00e41d250138a3e18aa3d9c7d10f651d6e401875a9feb02ec7fa5011832a0e1a807c5a90b5e14ba806c09d0132009a1d2c38d0749402e27286db09f540266d78ebb0276350a186c27304ea281217dc2fb0862112c2238dcc85f70bec21f843b1b9d0bee6eb84531e690bd617d82f514960bdc58242f5861a0bd2803c6750d390bee53c8b8905f62c22212c39b084940161b7809501d11ee621f8f368f5f1b4c27484bb081a1ee43dd881710221f1c3d78fd102ba11ea390c6d3093e13547fd81850fa6051c3bc87209fe706447f944bb824219bc20684baa00719dc19944ff89ca13fa1d6c03f075940062b085829fff17142e1852e9ffb1f2c400c80310013fee272818509aa13ea7fccdd31e7e10cc79c4ff79bc63d0421e8f5c9feb0e3401c80dd1faa0e92212c60d08493ca66e48f29087a3c7a212c0cd08493fce27286db09f63ecc1bd433586d60cd271ece3d086a10b471f4e3d9ca2110471e45698ad215943634285834a0a127f8c23b048a34427f7c39b018e1092539c67706690e16370838485eb29cc17a8a788df71f943e286fa9fdb0b9c08180709f270e5c2af83c28e833e4c3a04feb8116094a7f4c1931fc90cde1b583369fcf0dac33b83369fcb04a40aa4fe38b3e020410d4fe18d92185c347426186de09827efc369032a0e027eec5350aed2dbe12e8b658ba2173429743a1871a0e825b0c49d09362f8a537ca7114de2dbc5b0831116c92dbe17b82ff16dd29be5388a6f14c60be45324fdb806a0e9a7ecc36b0bfe180c19943a78a760e9a3c1c7c50f053f5e1c6813d1f323ea47eac7850e171dac3854f838ad63e0a7e9c0d9028d3f4624f84fa9f9f0da4372819d07093f36370869e9f971b940ce83869f9316f41b3826f011609427e3c6e1070d3f162de85a70bc13d0e36783789c8b139436b84fc9c8706641c3474990121d2229ece430a8214f47a14e439c8614e47224fc3819a10a2167c365059d1be637c877c9f630d847d84fc1805e0e8a146c02701fe0a341724fbf902e1d027dec4e509fa05147ddc7c90e33204438c4fb98ce619c429741cd834e07327c1c1a71f050e261b483889f6f19e420d84c09f6b13940c88fb109fa3ece3ba87cf8fa21f3a7d8c19106f93ebe33781210651141627685049f5b183406682929f5702540cc80b682b317f4317415782ae05b40ac4fa98552114c05d80de9f4f14dc0d94fa58ab2011c1db4fa380c61cc437cc80b0df13e8636e86989e17000c3bd4d519aa2389411f8f0a9f3f146428983c28ddf1bbc3fb86209f3b192408382e48f1b1e34404877a9f37005c007806c9f3314fc01c8453074d3e5e324810709153e560c2816b09f61c8c40b87c69f231c4c3e888049efb119c03a40ef82e205bc13086c105cd03a62e4826080eb03bc00880e880e701d4006807281870394060c0c3018205f239ccf910e71097e1b7825e8d4713cc2e983f88d431a8435986a28e7b06ac7be46f58dea1cf23c5c7c50f153e4e40b87ea8f0f1fd4374c8090f19000e37487868003000c000855703713e4640487e09f1f1e243c747a58dde1e923f1c55507691bae37587e28a1b15dc286861c8e971bbc3a547898dd61e223cac7910ff61e8a12dc36f04b51bc637887949f1b202439c4f8b872a0eb27c4c0c708b603b27c3c7cd0e071fbc38141018202041401340ff820603fc013438786d20e1a7c2c675025613027c1c059039d3e060ca8386971b1d8440b880c86f70d841bd4a7d818a0a4a319c06900d6009a316c6330a2e18b2538cf8114fa0c2c1798a7094fb3e045c682f114f93e0618282ed060629da69bc237046a087c69b4f7f9cb2383c11e8d1e9ccb399470b823d1a4d3c467bf842d08823c427bfcf13086a3c5a7bec0c50c060a4a7bdc17102ee05527b9c2d306313bf60d3851f0516074270cce191ee63bf27bccd4b1a2a0a9c6b24f739ee638ec14d8f009c3338647bbc2af05320aac7104f719ee20abc1558e169eeb1ae4359812906693dce14e82b31c353dbe70282a71d2d3bf67b78e199dfa0a8c15c8e189dfb38ac14f8efc9ee3380c15c8eb29edf388c77d82a71e1d3db6181830510fd3dae028805502f93da621784411bb13d9e1c68449074108be117823b048237d27b2c19106f1) (q (ReplayFast.packedGroup 6 0x3f94093821aa1cb12845e650e3893e29fa870c00f002e01c286fc6d30316129482b50dd83120d44367830306f1436e1b5812902f94366094833687b304ac1ec84c29fe7134c2508ff2a16b415485a8026a1af08a46294083824e026c04150d59c0a34f41148e7aa15b03f485650d38b320862816c191205943460948a72a19f180c3174587832e3f922c2c5850a26161a840c08d03023e1e83387179f0e02b2087d0810159042e0c784e5015e1bfc38186f30f9a042c27f40a9882e122a053c11d06c606040548143014e02ac38a8711021d02a638d87170e221bcc054810ea19b152c31550cb808606ea858c5d3216143260bd82e8a18f03440bf8146a18b09bc2f050c3807a01b23cdc79b0f9942d609290b49f5f0a0c7d750c1818a0a4285fc107091942f627d8fb50d1d42ee3af8814a17310a42384fbd8d9a3ef285bc39b073212fa85ac0e102a142ce1418e96a1630284130474384223f243a1832aa15f06b470150ad8c7e0b3a855c3db215304cc26150a7807a01b4852c01901c94146828810ea1470c541c486b50d6e42823a1c7630e85427e0de825d04b61b0484f50a1837a098484fc17b05cd427620b8f96a13715ac02c83c49faf02847eb46fd8dfa1e1284cc6eb0ef941d61b59074a12f00f47b38026a12b3cb46e384531e39424e388877106f93fb633a8feca02f061425080d3202e3fea848c7190291423e2348f8aa04f0644813503b843208542cf903a88f3126c07c84ff08f21ec43e547bb8f761f22846c37b02921c7c3ba508b8c4a3ffa844c6e31c85421e09281270c6542160928127004d3f1e0cc8fc6a10704ac0aa50818e061c9a83fc1291fcd41f627f9017a02e045a836c5bd01161f1c3e68fbf0e061fb47e4906d015941ee35a86bb0d3d41e62d9869ea0ef190436350758cf60cd4303c6070d8d41ce0ca90718dc60e1a128c5c104a141be0ca8fe4a0db08c42f047318dd61cc2835c7cf09fd41a604585bd0e0d419e26b86cd0799419608e86690655418e2cc8216a0c3153c7c5505f8fee1dba82ec2110655416e33a905982563fb27fccff90bc1415e27f9017022941560718150a0a7096c13085cd043541463888700a09f150c826c03b073e06cc39b8784a0973e1c27f504986f23fc408a504781fe0b9a822c08f07e1202e26b880aa08719fc262480b830a09ec0428e4510161f340b18703015941060de8a6ea07f0dec81880aca07b1fcc2f0503b826a130a392c7190e493f467e880ac9f7b3ef41e6502981f204527f6c3d30985202e0c2902881070f5c04147eb8cd2202c2de82110fd63efc3b08fed04a140e61e99037826a19fc26150358d821232819c6d906f540c63828774a05f025412f502d8db60dea815c5b50c4e1a62814ce451f7605227f5c0951fd5409e36d837b204b3ecc1e650238fda178a810c11d0291406e33a84c28fe71ddc3f94ff98fe213fa7f8c7130ee93fb60b1832a8fe31f3c3f84feb8b92097a7ebc5d304bd094e2e082529fa31c0c38e4fc58f4a1e027e0c79f20353ef63488fb58fee1f227d4c1e51c253e9e3ec87c68163018404280b09f2b06541c44f678092012c0be457f8a8a15fa7b2c16b0fb91c1e05685e10e0e1fca7a1c7e90a212dbe04680ae9043172412e481f819a183414a428d86da0a3240ec4e51f291436299850c8f5f18ec3d7481b86da3fb240cc36f16dd205e0c28fbc90230bec7fc480f8da63f42405c6cb1f8920261b08fb4861b09c418644bb89ce12ea120c2411fe1200e1b38fea8ff70d847a143a7871a0e9a3f7c38d1f811f8e01c8fd681df05cc07747d1871e1f8a3e2c1a11f4d13f601c8fa886fb0d841be425186ce09421e8c39107a10f3627284fc87630e3c1d843b7871e0eda168c36505a106ee0d181ba8373068c0dc425386ce094a193c39107990b361b282cc85130d8c193425586ce09520d9c1a1036506960d28288850f069414347bd86c23d921bcc36106f10dde1b0837686eb0d841ba43a3871a0e8a3bcc0391ecd0e7e1c6839e88270e4c20943b3871e0eca1dac38f07690ee61c783b8881f0e4c2074411872610421f7c4eb07dd1c8e3bc87228eef1de43bb47698ef21da23afc7790ebd1c1e3bc870682d71f440b5471f8fa21c7a3cec7d10f391dae3e887bc8e0b1f4438247138fa21c4a005c76b00151cde3b587368dfb1dac37e474f8ed61d3a3d3c7c50f4d1fb63f787ec8f371fbc3cd47458fde1d123d5c8030f551d5640187548f63200c3d847f79022203a3ddc8110f751d8e40887628ea720443a947d9902e1f62379c8170de51eb640b87ac8f33205c3cc4761902e1d823abc8170ead1fa63f487f68f871fa43e147b78fd21eda091c7fb02451f063fd87c08f231fec3c847b590161ed2396c8090e591e7e404879e8d632074358481590421ac23efc8190d611f7640f86b08fb7206c35847d9902a1ac2288c7db0a211f5e3ec85108fab1f5c288472d8faa1442395c7df0a211ca63ee851082d71cac0b547278e5205aa391c72d02d51c56393816a8de71c8c0b541238e2a048a005c6f300151bb6376800a86530d8c194432b86c60caa23dc4e908f511e6274847888fb13a423e43f189d60fc21e5c39107950f3e1c883ce87930e441e444158726105227dc4e509f513de27284f689f3139427c4f6988923da2805c1912015400e1b59002875b) (ReplayFast.packedGroup 6 0x345411e8e38961f2c3c1af8a9aa35b064c05b51878176461a5c2c2d3170a454a8d5c6bd0d6e1a7a8cac27b1359431624e90c4a0fb062c83e506984de41a2836c27b20d940fe0c6903e81630604058428d8a560a328bec4352329124e2638492a29714e48be50e3854e452a3cdc6c90f353ef62648fbc8e8316f43a04d7da1c635f287cc18521f11fae1a487ea8f5f12643d751a184d246aa439c18510e51c5e0c787168f77132c3dd5185806e461280ac5352029449601a83a4a2230d9c89250e5894a4392405c35f1015203e272880ea133150c84c50f383fe46820fcc6e30711040e08181f8a1971924879508383ca432a659c03b1965419e22d91109fb7065c8414f85830a419a1c6c38d1fb51ef636d87bc89df13bc7c251ab84ca20aa8d4c5350fdd469e35581e703ea33328d2c53f0749468e01e80eaa17f192485f51a18a8e40027fec55b0aba1b1a3cdc49f1ff90fc631e82ce879b0f343cd83f09ea304ac2604f499ea23d2425b8f46a33f00fc036405780ae0f028cec17502de05426f2c563078507e60e182e683db07cc0fc81ec8127064c049817c9b77379478482bd1b75379615382a51bc9466e303829489e713cc04b817ca33306240885197834e0e5c2b58fb8a1e743cc0838459091921ce26584fa90e321c4439852ea32b12dc8a384e123271f043d15191894213546ee518f830e062c5174e4585060b022e5c5cb0a5d1c5e137808b0e2e3912404c6db101146360ce86e50a09462e35b86bd0d311eee08f918a8927124c25d87bb09f1462e0c28148a3131f4c3bb8fb0a30f17e41424c718c0210a262ec04d00d930ce6388c5d046a30ca572c6030c552b8e5718ae4a30b0ac40d947a7896e1e9c8975183818a03b28c0c2d314f92e1600c82928f8b07c43e246f79f1a1bda534ca69170a29aa534c499094a29a239ac03b0e6945fe02690e8a13300ec1d14ff1860604447f883789fbb42647ee517d8d0a18728bdc0c501c945e605f8286a2e345c43be51778aae010c0f281b8a097166410d472983221b6c1be8fb320151bc656d84cb17c502be046818f209602ba004c4b7072244bc3c986f10f4a1ca40048414a2eb00f40fd9160a2e716642db5147896e451a8b8c6eb0ae545be301916d818a0a528b5c78107410e9e3c683a68ddf1bbc3c040dd81ba1e128b4c6830c55459e040859f07bd1de63c08778a2cb200432e5163808211940754251811e0942811c5b308111ed63da877c8ee71dcc1be4faf8dae39143f8c7f10bc51f7e33787df1f5d1dce8118772a2c30134038515f85a60c5a5c2c49d17093f0e1cd8fc2a2bb13b427884b0a2b7013c1e046938d9a1a4a574c6df203d2b8e57484c915c5456633f8135066d3ff627284d30c2a203c7fe865899830e7c65cd0990ae928968938a248ec71d8c1944cb599720a9c1548cb4997332e415e8cc08f4f143c20a474d8f4e1d328abc675097945560fb8e16876b155402283b4a2a70b4c0e750cb8aae432a8a8c2d30525037638580dca29f19248794cb3806600b46594fc59f8a0e927dac03b1f6945368a08658a29715042fc81b3050a1d2439751498c0218ba846c1832119451e05f85fb0829451689287dc8c63152c31851438daa19641be91418eee201a395c2870e9e1caa89fc6d506f944f62928628a25f01dc25b83ce98333064897513b84d209dc5a051398aaa15d27c7c04d218531867c783269833318410a8c1918ca08a460e4c1998c2085411a821f183144de01783a50df2018a890c5ed0af908561b5836d06de085c8908214a18b03e487688039f2204423a0c26f218a1d04401513583a2013410651338fd2187a897c36d06d229bc8974ff588a63fd2898c5250c5544be18c8c56a25b003400c80eaa25709ec38347c5805a0a9c3e247318e6215d2894c591064d41ae835875ca24f12742528a22944b28944c3849b145d4496275808f02d5448e2b5805903a1448628e801703a1447e2aa83b0878b013c1e2511d80f616441e7511b8c0218a288cc36b06de418a88bc01f01d5423e020908e8e6b1cd40d951158a8e18ba39ac7350f060e8a1dbc555008a0eda889c5551fb9444623f8feea21f194c5be44138bf602fc209510d818e03aa1d6c54f08c60eb2847c54f211d31861b68369063229bc6304f8b80823e2a885c549075943162de90c4a1ef127487b510986c619a43ec4b67a2122da419f8b66a2130d141a88b9aa20f06a40d3825c8c0f182c30346918cd21a42882c6250c4e2d92881c5050d6a1232880c19302a943fe09a867f098142f636690bca1fb02440498026a06340c41be50fb8c8e0ba2829c26120a61adc7c0506586be084483250f989ae052287bc0f90c7611ea3efc7630fbd07b60f68e129f6b150c1d24cc39f6a1a4a355c6ab1986389c0f48eae998707dc0f88e028d57337467981eb1985177e3e587cd10021fb432e86ab0bbd43ae17f90eaa1eb0bfc07b863d05a1438e8718243047a384a871cd45046e348a77acef51a7608dc6894ef5848608f47014d579aae08d47144d7d9cc23bd411a8d7c96c32a145b08bd29eff438c5444d09827e05046844eeb9efe3bac12182371a813bae77582351af143ce083848ea0af062c82b4fbd8cce3ef2878d0ef17ae129454050ef8932126c54450ed8c761962875c0f721bd43a601f80709cbf08f472f50e782aa))) (q (ReplayFast.packedGroup 6 0x84c721827b00be25e2661c4d71f0a0d746614ba59b222e9455f4d9181a2034c5c14ba581ae2b9a015c02b239d2cf631e83650d6e16e47c0901d174a301c14186690d9242ec1f849ed86b2062c27f87c90e3203448e7907d02c202ac0a147df86ca1f7a0cec1bd040905360fb81e91b2227b473140d5829a035202fc19d1c82017c8f44b359c3e09a459a8df71679387e4f389f51bef03dc8ef405f842606747208df71f9e38a470f85d30b6a017a8dec68d0d4e196270fce41033a478a6fbc19d1c8247ac2044d339bee344c10f8d329bef08d41118df6945b28b41348b54833b067472086ec941309d458e49ed85520af470f419d9c82067482044f384d609ec4e3419d9c8213cc02e82131c52151435b86d1237a3f3c0ce82eb062a41242e98505092216d413d86b70b72277c50489d1142618f427586170cb220143fe87132212044c4f680d11f02265a8dec05d237a09ec4ef90eb141946f618a8205037a4126135827b1381390635b8e43042513ce2799041042639040ce84f31c52151410381b5041a0c5417586b70da209ec4e889df0c7a43d4282875709221ff432c86170b6a284a720c4f31c521514109820d062a0bac720904184f62842720c27b13a22834586d13b13bd13ce279821384261be2319c16d0981084e3198a87161a09dc31982130f3630062028a0e96b72f9c2518bca84272c3413b8633141e101472085d3161a18cc8fd805d1c521b04109904116b6301460086db01f246f482b4b5b8d8238a48fd8633161a39042e982132082017436a831117aa03e45ad50418a2646cc24680f117ce017436a831116b7412411982391a3d084e28985d3236601742a586c10962084c5f38b5b21d62e3a5adc3110d7a1adc5cb80f716b60d5434e8c069c832c34133863316912c365d7863384f22c3405c8405017209e45d691fb1c5209e48bb8e4114f2144c2e991b30dae09e402e86c10c66415c07b80f917522e24109c545037a084c1024e41a2ee151417590410409084e10991be902f058440b4cf79c8207a467b51ff82ea0ba28fec0f707e140860c28347204147ee8fd86f8a04b1b6c81287bca0d71b4c7a1447d8c7611f27a1c18b20d536ee36b84fe9b2336ec6c846219e8618828fdd1771c5215148fcc207037a47de18c820ca0d743d4252906aa3eb09e453c51f3808a018c89c51f1865a05f2279c19909e518ce2528bb0842707ec28d8519229e041c17480cd103e084c31951d3a3a6081a8f7c4b3082e12c28f6c5590771017e17585b900bd479e08382e6a347468c8f2c01900d932ee1498334996b066435b838686af060c1ab87fa829b32d465d82a519e1052e0a5815b029938a6714823aa3c312a480f4117882e43fa089c11702ba044a7ddc0d90e41051e0b081469c5308cc679c237046a358a669c4d71f0a3eec0a64a958786027412d4a75980a2a5424d8c008e7727a413d8a7483731564023873b03712e665d78b8f05ee2a1a0fac27904f627f2096c12d0c6507760fa81dd1be12d6e36a904894672d6c1348a3293d327a45cc897105e625ca5ccc2ff0616272a4f4c9e916fa0bc44c34b639dea38a253aca7516fa2d8c17f8a6c94eb2e6418582f314e92e665cc82f115292816502827904f609ac4df41cf80aa073a39cc73919e60784669473983ee077c7384115822a1ce2824c189209147162028bac817302e48f251958096123a4dbc9b704f609ac13a89a6861b471418682792329475e8f38b7a96632d1c5a58a53164e44ec5985177a3c237fe13c826b167d2bee57d827904d609d457a4b4184d609d457b46f99a4a1be2586c27516112bee5a08b0d04ce2bea666c059039932f665e81e119991be658d8271175d019e37c80669a4b09d413c8b088f372f9c2528be080bf017c8f247399bfe088c69246ed84ea089613d89ae8247155c8bb87390ae9045611e82251a1d035665a8cce817309ec13c89fa80f318f43cd405f862a283c5f38b8f150e24a44958b7b17822fa41b280f70c7a475c30b86c9011a13ac0c38659100a1ff4389879d02d644243ec8111022a0fbc05c80790cce034406a805f02461bb24dbd1ed136e09944e251ed84d209cc57d51eb8ba647a24edc9db04d22cb28f4ca0f04d22d227bfd0e51efd479e89d8b8ea3c32ebc1338b48a277062c8f04a05a276281413389c4a3c3129431e80f70da647828f2ca0f04ee2eba5a0c27104ca2d028f1ca0f04e62c6a8e2d1c5061a26da8f0c4ff0f961bde388875b10024782015c02b0ded47861f88111055219628efc28307e1477636486170cb1476e87082189ecb18f407b8f64a3b3013402582e88f171b4c0c584a509fd1cee39d878b1f49475e248918ca053127481451d587ea01641e151d3837a0c6289bc045226d474620284b2a39f406427f44f389e61bee0bd80b680c71bec03151cd83320e22362c66f1f4d13ce28a85130d8a46d405b84f3012a17528e5c63d0cb9459631e9164a39318f485d51c3805e470a8e3c04f1f25471613b82731619470e03191c18df21fba8dfc09504b546f68de830506062a528decb7d062229b28ddce3b0ca2388a8dcc35b176546de12c85d4a36b05b40bb80b68def010c8bb86f700c5053e0c9814ea367013c1e151b18aae00062ba87e10fca3e343c18001074532e665c83a2a35f0fd46f2423ba35e08ec11c8d24a35f) (q (ReplayFast.packedGroup 6 0x48244ed4a09862a0e0a4c6c98d04e62a5a0a2c6d302891c8601587211bfd26b6553913b15511c8601590491f8e00ac135872116951ece2cd82168e431c84015840520911c862eb802b22ee09ac39084a5168d1c8635b9049239a0bac368826b04ea1c8457c8b590b9e2ccc595863d01ee185c32c87fd0eae0b3c5298f8123d62ac2390c26b164e1adc82491cd1682173c175826b165e062c35b91cd05d61b4457989ac828b12940c584d50e42034c7fd8e5704721f240b08719028908963d98774805700ac2028224833b03e431d84a3061642b2015c19d005617245f0419d84f2067401591c5044b06742e480b8833b0674112802b080a2a120cec5c9033a0894543419d833a089601585c9044a28247e58c0494132824202802b044a2f8a504c27b044a2842426c6b7170e06541c482eb01ee2cf2112cfcb005617241128be0909708dc11a8d0a844b32d4112473b883643fa112ca09005608947e5827b00be213442589e516ca0bfc39d422584ea03bc1124a098d6e404239dc6d104f61adc36089e513b2267c0bf80d10e761244251912714361064245816f070d1cee27786110c2e46fc518402b80561724543873b005647d239dccb50b9200ac543802b033b09ec4bc402b805617245f3802b04f206745d845cd9c82123a0cec6b7033a473417586a50056282407786d70ba6174402f86c1172224bc07b8b650b9a01748d9905709223dfc8778e1f17ad17367d5819da08200ae5868b8900be17248d38ba900560bac17f8311033a2e2a015cba903a62e2439d80a30b9209242e6802b171d17365d484f50b92174c252805f234e17342e886bd0d6e1b040de8d250c7e428c02e84b121be3bac07885b705d2475e301869c9a4b017c2e4873b17121a944968b6497532c342e486f89713017c5868d2504f217248d38ba905d60bfc0ce8b8897532c3413c82750e76028c1248ba9242a2e225d4c05f161a349413c85c9234e17342e885d30d8218fc851805d21be03e45d44b0d996a1cee2e480b90b922c3490b80ef0e76475a90bc5c923c62c3613d86ed01de27a458689d08057062c4d687cb10021294369802a9aaf3bd46ab4ac3958644ec55f5215831626b43e58801094a1b5c01547219cae05843904af38f921fdc3e5880106b62bca390c0d30e412bce2d38af2a427279c17f80d109de184430b91bf14691bde07b863d0ded23be43382ff11dd1a4e0c586cd0942134c27d87c90fee1f2c3aa835b01ae186c34982370589484636081031f3a041c6f2814d091d47562b191d48de7006c1e14457831e13fa08dc6590a6618f407b83670d9205fc3ab86f30fb243d41f8811b08ad13be07b863d0aa1107e20f84eea41f102c3d890f6a41b04c410c46998d7a1adc34c4e419c8212328a6c31121ba185c8a652018b6648021a1c343014d482e0b683868d3316cc34c4fcd8d7a16cc7e652098d9206148de52078a4e1752902c3c3229d480e08e83431fa5480635e86b70c4a1a628fdc40b21ed47ae0bf80d10aa147a62c985b6a3bf069c0d582e2a37f1af435b869ca37b0d748de414782fe13ec3e587c90e221c640a38110a37b135c30b8d919b2213ea8d3c55b0af9173e18a91cc8b97173c2e5410589520412875c6c90c2a196285dc41b1ea13e467c8919881fb200407e861121d942b606b86190aa1428e0de863f020e46cc174814d229d18fe0de8206820b10642458487020a0f0a23dc39b072e121a015c0f721d63d0c01591ca829b06ac1cd860d0a5d03be18a90a3037a03ba06ac14d01a903f631f80fd0d7a1b043d8875b08f54066312869ca02f0aec72d4fe18552387272bc4a10316034c80c8ffa9c8310642594e2983d2395a352c1a9034e46fa32fc101091911ee23d90ad08160a04307465b8cbe1a9432d4e1f8832121a0f9d1a703e61aaa6f8cdf104ce27026f8cb3f04d227ea57ec6150d1d27064e08277167d26e64dc827304ca271a4dccafd04d226e26c8c7cb0f9220043fb86590d4e3f8269bc07d043133565f58bcf0c322dfa59cc175091d2cbe5ac8b5f165e44ec59c4b4d8c362df257ac8010fee2bce30b91bc84e32bcc1388265167d2bce57b82671611205e258881709652aae10c807d016d1cae0f581d519a9115e33281b70e550ea622b848e80bf0ea4203805e902f105c8a7480383ee077c0f48df0822b34dc08a43a990060ea402f85c9102d25de4b7826712ed205e4fd82671381052e069814a90070ea402f85c904ee09a459f4551900619621d4c81713a2205c4bc8d91102e017c508857b080616c42e386c115560c540818de5141a0c2c2528d51096212cc1d490cb0aa12aae506830b1619294e5998283167527b60688af2937f0c2c36984a513d9205e134805f0b92294c02f840304d217245a3805f1b22100c13485c90d6e205c0ca838905d60c54598481780be17240c382690d7a1adc5938aab010a03445798b4d20562d1440b8b4a935b129436984fe89f3406427c481789aa061c18586d3102e02ac80b481781a20c2c25286d3102e473a4d3caf5134e09c413289be934f2bd44d3826713592bd6139827704d22bd26c8c05f0b92364413982651381364602f8d91135d37de08382e89b231724661c26915ed2bce1ae8cd2935326a41398265137926a64d4826915e526ee57f82691375084e36986171985017e02f8a870d6e) (ReplayFast.packedGroup 6 0x1c641f787bb21f20f1c52c8119098a106c52680d914ad046e4bb826904ee294207ec02b0e4237c408d8a33080600ac6f8811b027209a43908a3301fa41cc4d140fd81fa00ac6f8811b027209a451b8a2f0d9a017c42887211466214c7ff89b906be135c0a28a1f0942034c7fd81470f8e1d8483289f7079a27a20cec35f20ca2e34348414586be017c1348a2f231e21444298fff1f0a1f1c3b0906513ee1cec5be8a2913da08f47de413980561c8407e8df1023628cc4dc89c7080600ac5af8b5702722ad40ca81f906860bac5984139830e02144f68b7c81fb04e401580fd138104e601580fd027228141348267028a100c501414580be099c134883f140a21047ff89a703a6273c0a28995036e0c2c252818b0da6186406b819d13fe107c50084c7101e1f2c38887ab1002044408984550cb603d40dcc535238505161858145036f48044fe41398272271c13b8b42827309a41338a0681fb1c8401586b701fa28cc09c918f03722d5c1c189b916fa407455a80d100be232c4668fff05d60c5459b80f7036e48045a841b981fa09a450841b78942135427c413980561c8407e8403146503f67e580fc823703f4201811b04d21c84507411b81fa1c840158403169103f608d8fc70372171c2e1811b01fa09a40158139142e13ac04789d904d209944da901d133e0d6406883670d7a1adc1c18387062a05b44f281b70f6627cc10882831b36430474441b793ca03dc185817f066e29cc10c808105023eb426291fd144e1d7408f816a827306e408d80fd005604e480e8269131e1adc1c182eb04961294369818b09ca171c34182690b720514126882f1066274c4e689cb0422047407b81b6849b1adc1c3816d0b8e170c1b386bd066e29cc4e989cb043202047d6808f01ee131414789d684971adc1c18315135104e601580fd023606e412585c3203a09a402f86bd0d6e0e1c0b6824d0f6604e44c888271052264c1418fff04220d048eb8e8882730c2c13486bd0d6e05141ac8139106e20e44f0908b0d39093619b8a730432007c8eb8292849717142e1826904ca017c35e86b7061640741c18315131620ac41681450a5e40644d841b9823603f4134872100563f1c0dc424789ca1b1443941b78c7a0d9c04791110e8e20143ee825523961964335866d036e14cc310413983161b4c25286f70f9613ec39f80f70c7a13941b380d10d260444308870d23161d5c2d190f523fa092c12682a70e2a04e412341b9945a1294369901d134205fc4db86b713b62824909411b837203f408d84070b9d1a4e068817f0cb2154440287ff02c21c7c3a98143046a0b122e7c26914190d0e35b8a088373046c07e82650e4200ac35b8a2d164247342e782eb172e2e1c0dc884d09d60ffc5fc41b98e42301c30b86c915de05fc068879b09dd046e015872101fa046c1a185c30b8e171420381b88beb185c3698d9083731294369818b09ca09a402f86bd0d6e16e42fa838305d6207418a81b9134a215442b89dd13f227ac29783410c7a03dc3ef90ad145642ec51041b98da6062c272826906ce06e44c789cd1396274c41888350cd218f407b8079011e14bc3ee89d502d642ec09089d683731294369818b09ca09a41b3835b0d26185c0dc8d91094a1b4c0c584e50992221431e86f70fb619a44f7883b107a220c4f84885906e20e44f089e3110742ec29741b993262644334863d03712076252818b04d209944dd89a906b61a4c30b898b105626c441689ab0a5e19a485d90bd099226ca2fac4a50da6062c272826904ca0d9c35b85b91f02209c4d2898f131620a44cc852f06161a4c04783cd1336264431e80f70dee1f6c38a866702323edc4ce43438da6139435b83430bea3e043d9805f23d204522fad1cd05d6099455085cf15850d0e13483670d6e16e44ed89a1146a26dc18581951f020e244fa83150cd22cd48e489e6823703f435b8e4302350a3e265811f1039046e134872100561adc147811b05d60e0a08dc5c7094a1b4c0c584e504d2017c2dc8145068627744d48831106a274c417883309ae3ffc04784fb0bea1f2c3e388010ec241944e683cd139618f408d91ca879b1adc360831505160e240b782e486871294369818b0d6e0d6406891bd028e288442a885709963ffc515920b1f6d0a3e25286d3031628d44ed830b237903f607e87210056017c1e68b55118a231c59585c30b8e1714297830b169e13ac4418b3301ee221480e8ab1165603441ac86bd0d6e02141a18b3b070e05b45398337051e086400780e51a0d220e01583cd01fa1adc44188859f8e270a441c27314122be21e6c0fd203a1c84015805f03161b4c25283cd156622144418aa70b861714297830b11662aa431e80f7215a480455748b381fa00ac1e686b71f8e40744c643cd80561c8407e8fc71f9a27144df8b2c81fb1adc72180fd05d61adc1c140fd8e4200ac35b8af301fa0f348088ab0879b1adc80889ac83731bdc3ed40fd95e6017c5298b4702fe129454b81d301fa272490489bc81fb2cbc25286d30b8e05fc2dc920909ae2c8c45988b5165213ec7ff808d0f9603f47a181b907992bce57986b720221adc4c6ca0913192bce02f817f14a6170c2e385c515e6270c5ac8b2b04e61b2430b80d115f2431418a921116a52bce0bf84a50d6e282454bc6d3135246f457f82731391294e5aa8b5d094a)))) (q (q (ReplayFast.packedGroup 6 0x1b0416881b504c126ee13b89ba938701644e149c59ed607424e1c56b07852706322848c8133026412e460999aa18245b98617179926fe54e8061147d182630a8b4c8c0b182430286c68133026410d49bd8bfe17f4363414983020d7c0428148937706341aa837a93730384071900c936b063413b8253867a0dea047c08f04a526ce2a2857c8bc316ec2f0465d8c76127432e482384fe208a21fc0f90c761b541be87710e221ec4400919921ee10fc32c447d81f2127423e49b18dae115a38ac3111f61078e7768ef308823b3a0ebc71503ae07bc0f18de8935b159c36349ab9ffa15f24cfcb67133d26a684d82610ba6107a4d2c1d503ce39c24d1c399072a0fa24d0c47318e211b24cfcbb306762e824ced0310159266628f862e932b152c89e85b69327080c41ec5610af920de28f857c83eb20dc13b81f4906f27f413c8a1c83eb07d45db4245848a20f441b46f38a461bca4c8c99116d20d545bf4991869a46e24c6c51f00a5262e2278ec6922b144c28e85b68e2b3abc48a8e0282bb3b2c770843d1b5d056e0ae815b0e290ca63b8876d0eb61d8419482ce93131af435985f30af715e42bd8fb8930b1b6481e8376930307f42c2497d827a05046d2497b9a8a08a474247eb84d61faa3d7c4c70f5d219e08a87988b37166c433453d8b4614f24bbc2ff23f925d62e0904492e719248f349718ad633321ecc67d07b125be02791948fdb1fb46dd41d79cda075c70948338bca20ca4b6cbe117b6132c56c496b809e012c24784b0922b076c73348ef8fce194c32a8ef68e77004400c8070845f08bc39d4245906e111c2248db4845f08bc1228d15045634d2122c2430489235e009801b00e1232e40882fb089210bc6ed48c595922eb42658baa916b05d426047c189b61dfe3e0877e8e6b150c39a48b39c0a076c7344885812a02da395c5650395076639581d891072c2458e831114951fce3f9882290cf15948db485b99ba3abc0f28e66805b14dc022802c848b08c41228df88bab158c1fa85d490af2c241a98a9c90a71fcc819484d889a0e923ffc7df17591fce3f987fe908301ec8944803844e32aa395c8030e5632f241fc53f1cc520f677684531b5920de7678ec90896369a0ecc1d919d620dc65f41d983b23ea46f441d983e20764736483999d607bc65f483783e2076c668483583b2383a419c55b0afd20be8a784b0905b339c70781f11dd11fbe58e8b1909322c52362cb1d16321294525402d805a3e8c0d940678fde00bc033460d8c1a1b1229ec53b0a791e663cc882c8ed31da4564834717351e661178e87044e3852147c799051d20b673d8ebf045638123f6c6d70fe11da61a9833d158d0ea625983a90961171617f84ee89f713ec3b4428f8b8a0a3a39dcd631d1a08a471c47278daa1cec1be465f8fda1c9a27dc3110cbd13e627c84fb179a125c5eb482b9bb210ec6e841b9808a06e2414cd411c1e08a4740411b9efe046c54248238db20df240ec48d07991886310831111dd203e05d90e28fff1b642f047e79d563ba43288eec8fbf1b5c7fc47bb81a6464227fc1910db613fc7d9902c8f671fcc81947aba0064834539479b95ae129451f47998b8a06240c18a408ed32b1417b8a448def124437b47158e2a0fc23b1c3630c7a0bcc14188150ebe1da43a3c3f106530584194473f8c2a127c26990bc8e77450432d47219f36081a38ac7630eb11c2e0b785048df71c2c3f346f786860f3216cc20d05b2081a376c19109fd1b1606684268d372da41858a788d27011c8f646918bca092a08dcf7f0236128c5e4466d818e11aa335c5f922f1197e51e82f91475188647782f910c504c618c8204825b04c409642e585ca07ec17446198daa0de22e7ca750c32173c5494619894a12745fe45cf89322a422e6c2d3040d171e30182928b8b06440c2818b1479170e5bf8b7909922dda004c559001113ee251849d178913e653f8a81092a2a22262cf73040d122e85f83cc88ab151c8d3441f8ac60efa0e1c16f0df5016e00d8017001a070c07f805a88371b540c490c487df1b0424785cd0736172a1e6d0f116c10a36081828c868711ec32f4337866e3db45be831110c10cde46b89150616219a147ca7b02fe2b32140c311060a299a132c0e508e1095636a86d917cd09360c28cd2849715148d341b78a42481a0cec6ed23c5014e02983c280f3166c10c405f9efe2d82015c079005645dc35b8e4300bd051e23684730c0218aa0a2c39b072a11aa09cc46b018e039208dd0e517c503f61ac835f16e101e6203805f8056017c07e811b027209a41358987104620944c28fff00f225c40a3901d12d60d642d9814512ea04747dd920112f901e609c80fd04d209ac4c2802b02362624839896b00f2051e201898280f303f409c8269130e1b2413589850b8e25ec275805f104620947ff826512da0d9c015811b0b721b040c2814712ea0f344b8897313d2482431e8079092212644be897f0e761064245898101e2047c3339144828f135c832819d0ece08f438f9020827300ac07e8a5f12de09ec52e81390806296a09cc05f10b621744b7827b14ba3ffc08d8139203a293451c83590b660514527811d1f76480452b41458d7a1adc34d90710c0605b4539413994c204e48398a388273063c2e38a55011a216c42e8fff0d7a16e41af80851f0a334c3e387c90f32) (q (ReplayFast.packedGroup 6 0xd647e94381814e244c29580250042149c80e838105262b144d1438181de0e024d1c21b1fd6268a1c0c0950042414c0c9801d0a4e14841c383810d6e454c8178ac504352cd641f8834927f129449f472581ee0d9439290c696670e641cd8905143e248a598c8f9229e253a053c8451226029c80e8b3092cb2ccc4ae86d712c92cce36886d312b52cc683989a2965f14ac28c8395073618ac2354385832a0e1247ec1871ec9029e053891291d300941ca801507362c82053c895014e22bc47e8b0b11d2100c13989331232249c04290809347268c28c85270b6d200e658880319512ca674d8ef3054e384247ec9a30b6623a65858fcb081122861398085035a3442053c39507320fa459780ef1616029c20185b310f714ac0128519072a00541cd80e50c5611c4259891f112a249c3dd886a814f14ac01285190a4e005447e893d114216dc275829311d22cb41ac80e510f6242c59480f701a20bc40534b2f81de175c29580250a3200842938015134616dc14980e5165a086c13d8b291112224444682831cee34e41148e00965b1b849058a72965302140ed8d4296472c8c26c84d712892c8e44b84d311392c86072846c961b0e641cd91569617174c1cb839901420fe257fcf591e7610ec7b04af9872a0e6c7ac8f3b087a377257ac12b216d16e61cb83990b7216ec1fc8934929312944a44af3872e0e6c07b80f915851a8e05086a2958b3dd48084ac391ea453c4a04ab58572387234cc025002a03ac0ab45f38d3217ca559c615094613ba558c3fd13852abe19f873e861b426c858915a822b0454027830d0eae01ca53dc2a1057220d2150c2a11b2a0a8c6c142a185420aec7104a5596f2129453349a58a96097a3abc3ff13850c368588de504c2025403941e19c6e07846f6411580e6013c87089710eae0c344d284010786147410c8114934b26944b8875708020c324d2d0e121a625c43ab915b063a25cc17a8d328eaf2abc53d802b134a1d5c52a4a7ba1c226944b88a7b14e90f162b3864907892abe5598aaf0a262ac2559c51d15630ffc8d94aaf9f8e101c2db4a7b846a088c11e8aaf14f529565a08b1a934b161420091c683bb26940ee8a54955f434c6f381e11bf92aa602790e894eb2aa40ea8a74955334bc0f58d0c8b27164c2ca86c6861b0c3457d4a6194c20e1a186c30d0056293a550c54b223529b66f08d8d054e36e212fcb650a5e166412f42dd85ba47c2521cba514860364536460f8d66183a54bc51522612a4e84a8a931b8a111c6e44a938892112c78f4a918c920c6a540cdd30886374253dca7b03c207ac6f94a7b9cc2075473a4a538b32294a53ac1e11a4529860b8826094bf00e41d14a5d8a7e14d478d4a5b8a6a46c252cc03514af14d42ab8cb894ab26946f581e11c4d26960f589a494a7412c10b807d04c1294613a8734949f02541304241848208cc11d42418482385411f8d46949b19246fb4a499d3e0a946da4a459fba46a2520c3f3138528f628f85170af925f600183b4907f0a9c15c82bd1b6d20d641a82a5056e3c0241acdc9053e36f23fdc44d22491fc627890768ecb09fc429441d820e19247ce82e9037a0c72097c12f083a12fa060c0c101d51d8e0ff869104c11d461b280f70e451d1e0d68cbe87071b8c1c146fd938642fa37dc2a91c2d15fe48a857e8d1b1b8c8e64657868a00da058c30700c2061c06890510161176613785bd0dae1fc44d845318dae41b44d845238312424a142c0bf0509021e37e80868653148c28d857c85e714d441f42cd8a3a14542be42bf8daa03e47c8865c8513007c0efc00f01c9076e4be8d03027e34f20b4c4771f49056e0ff917e82631b3c18287fb0ee22bd43b740fb8bee105206dc1df106900de17982830cd21b2430b87470ea2203415f868d006e1d941158288806f185c33486c905060bcc3a3880d0d1a168c347863d0ffa195c298856f0ea239148ee8491057e00dc194815b0ff60b1c3ad82cd12ee0fc40ed855702d203ec3b185b90bb2036c37d813114f61d5c5494131836a15bc8c681308df728f48c68a4881b7111426b80db0df615d251ecb2116161d5e37185f282b70bcc141815a8e8f1d5c3b087469477135c0c290bc904726c47d988228977133425d45d186de17443634a398abe0efa51bcc8118fa113c6204597943a165c2614a3583320e02517c68f20be18621bdd05f06f50f7650e852f07ba130a516c5ff0c023d422cbc3990a96165a514c55f091d287e09a9042943b19e433e852e942f139c2728bd8941313ac27384e517ea12a45f64a078aba190429749f7985227dc62c4a01827a1e4c4ffc7c309b9165e2cb852e87a300d44f1878d074501ee27584e700f616441e849fd89d213945d1834917fd27e611a8c7693b327ac4ec89ec93ef08d463749f589ce13a423f89f507a62f424fac4eb09d22eea4f1c4eb09ce278a4f9c447089a328a4f6c4e709ca27b24f8c4e709d217dc20749ef89ce13a42fb843713de464c20749ef89ce1394342843709b527b634284da93d713ac273858b0791279e27584e9223d27960f7918493c701dc1e549e1827a10448c984dc93bb04f426e441189ce13a405e841093b70f2c4ecc6e90f7d0ede00183b693af13ac4e9c4e5177d273e0b78488939b01141d942858bf60a124e5c6e1070527262c583ce938f064481242d18c6a) (ReplayFast.packedGroup 6 0x1844862865b0da20cdc1ca8399058606c40d7838b1b3a367c1d284b70f810b0e1ca839905860b146c58d8906b245f21c5c1b1035a06bc11382c1072a0e6489c87e10fca1e7c3c19147074a372a19bc555072a37446c7853500760e943be86eb035a15d2132c17b072a0e6c369818b0aa206963088470826304c449941a19a661d720a2c18f0a6104c646d875912260cdc37a85190a5618ac0bd813110fe43743b887750e221f3c0d088a5028a2bd44ae89570992402a0d0c025072a00541cd813704c905160bd83950736051423884a9019e254407c919882631b3c0bd81310342477440387770f7a26ec1f88876834314ac28c85270a420e5c1cd863b0c7a21c48a788628263185c367817b07160e541cd90dd031245343b8876d02621a9c31b86390c7a1c443aa87610b4a14f423880cf23320b14160816101e60684115851106561d2c0d247598a5614643158025072a00541cd875904c90c1e183831316f91d7673c8e03045234ea3acc6f50042149c1b880a7043208bc28c852720e616da37ac0210a4e0d54053891304320d6c1a4835f11a6222486c86b31f01199e36083f88bf70e5c1cd863b0c7a2cc2251c4e909ce25321f8c40510490d5e1888356870b0e5c1cd88f3229e24da167c4b101b50a661cb839b116e453c4604287929a453c47b428382f628ec85e818b10b105ee0128395002a0e6c24884a305060a6423680cf01ca0e6c248839509460a0c14c846d02f62cba141c5fb094505ee2488287072e0e6c8a7852b004a0e5400a80eb052611ac868861102f60bac1c28a6e82f7128c248839707360a1c244816f08f61ad428286c1073205ec1fc87a90d7612f40788635229e0fc443f88ff12ae2df4487818b02420a0c167875d0eb244443a988cd1c8a0cec05343f1894612441cb839b050e12240b7847b0d6a1414360839902f60fe43d484eb0d7612f40788635229e1294369886310ea218443283650cde0a0c1f887590eb61d4c3ed8e450b820cec37a44a389220e5c1cd8287091205bc23d86b50a0a03c48a78025072a005443b895d11f2128c17f866708d611b430880cf0e7a1d944b080e511ca4344483828307e21d643a98e45067621b680e89128ecb0e6c1ca8491050e0e5c244816f08f61ad4282887712ba128c333846b0a5614648b4443388663cda24bc5bb0ec90a1e248852b0a32149c2908287092e21c44a7886d15d22cbc4a884a3128121b62488025072a00541cd8b21050e125c44c85270a4214642958871004a0e5400a839b1282039c0698f691ba221762168dcc892f124442e88e9092d2176248885d15d22cbc24b485d90ee12744ae47a9927624fc43645fb894217ea04bc09707f1178e36c826d0bc51d3e2dd85bd12762c2c46346f5814e217224bc86b092e247a333c949128917ee24f887e89df09fc13780a711810a6e58588be8533252443742879242126c43542858b7a24f20f3c6670d9e1a3a0ddc0d1112902fe13b80852119011e4578047017e079c295851903762cbc31441e7804a005407280bf15f20e541cd81e683772be41ca839b15d206ec0f3c46d11b906ee1758611072e0e6c06788e510c21b4c0c584ef218a233c8a788de817f14ac0128519072a00541cd862b0c5e1a0c23680cf01ca04dc05f81af053e06c456240bf872a0e641cd8e3f1c9a22a472840479676011c14c829b1c65011e59d852b0a3202fc465839507323ccc79d839b1e6a12dc0f383971e6222bc00e8521228e22443d4846d0dea1d3c02382851ce60b1c17c80a703a102fe0108527072a0e641cd81bb1c9a394472a80bf0bf612dc71e84150f521e8c3a78791050e447418f821b1bf506ee29585190376232e215862e83770e6c59b894b046606ec76f803b0a86232a4a5c03b0a860e641cd8f2712963c9259dc395167522be4578b7c96773894789854300762d0257cc025002a10ac075839507362cf457c8439089e3cd2457c8af054a2cec59e4b41872a0e641cd8f131e2e3c5478c8f1111952cf61ca83990736373c2368dd51bae377425b843511212cee457839b167a2cec6b982351dbd2cf61cc8d6f046a3b6259dc8af072a2cec6b382351d912cee45781af0362005401280eb08560e943bd879f228e2cde6bb82351dcd2b160128395002a0e641cd8f1d1e4e3c946e380eb0856252e79588cb9f8a451a457c39507320e6c71f8e4d1ca238cc1ac835b115345f472a41e7872a079c71f46ef8dde0e7a164c129066106ee1cc8ed8808f011c2ac81bb058e0b2439e8f0291230e641cd8943161a42dc57a84bd129605b435985051645079e0f38ec888370ae415b8de084d71e0c84c40db9122029c45d80db04d209ac20d489181b609dc13c841b908a101c49643b7876e1dea06dce0f01b63aac1cc8ed907363b7c295802511b60a6c74c8295063e22ba06dcce701b60e6476c839b1dbe236c448861111523a64152841b11e20a0c457cb33096e3b9a20dc2eb072e0e6c8a78315124224bc489841b10d522a6175852b004a0a4c1698315040e24bc489886b0ade0624393489187363b7c1ca8ec91dda10ec235891e81b714644578e0f01b607c473590011dd101968e0806490f70e541cd82fb1e7e07766f0843d1eb5075e0ee81d68703124446540a7958a029c1c0887a911b22444548657111921ee202887a958b029c7e389129347))) (q (ReplayFast.packedGroup 6 0xbec408838103b906967b78ec0830b111c2188f3682f7110c220842d1e7104c626784d909aa300a089c1db201103b60c281830302280a06dc1ab035219fc19c40658db21dca023c18f20d1009636d811280430fe4204401d805e019200ac015112a05ec4978025124e008459981af0f921c640c28047123e133c08f89a311b5005600a80211fd2241200ac025008e05ec00e80150966036a012c86b080a0094010892f008e14641ca8399108a24142018265030e03b449685bb011a225436883e904f602142d1870681db19dc36f90d1219e1a72012c933004a03b4266802116650096076892f0c2a03b42958519008e18a40128395002a0e6c0758ff68243199433187d481db011c48f40e78c7a0be432c40a78d761a72010c047123e06ec01080e7080a0e5c1cd827f229e100c2958527063e2bd434084ed125e094c364866906c6185407680a712260da437283fb034a06dc363863502420bac7e7412183621ff43ec84e7124503b63348371067e1884076818d03122092076c6150d9205ec1bc8a2f0ee21334400813121d5039e497804701ce225c2958519037618a418f817b004a00541cb839b01da222443d888d229e12ba010c2530cd2039c49780470042227444b8b230c2a22241a282828043094c0238af5004225144a984cd041d008657a8253125e011c01089430992048447a865711b9008657a892f04a61b24334852b0a32011c0dd8629063e05ec01280210a4e185426982470242029c14b821d1e0e3a4c190868f0536204a0d2c1a5050a22f2123c66903222aba107c253125e048447c865711c9048649782530d9219a41b1804702f60e5c1cd914f09460a1c12389451286048414c893505361d9c3ba87dd0b8222fc053833f0f7a0c3c19582eb1162083c84f429b8f9e13da14cc17b16160ffc1fe88bf108e251c4d885bd1f4d0a1e1cb839b229e128c49782530d9219a42958519008e06ec314836307321854143894f0bf6254c25d840d0ed63d5c7a787dd07da1d3c49d83fd12b50a1e129892f0c2a0e5c1cd914f058e1b243348287129a04841a4873f0d1e064440680a70ec2417414c42878946094c49787af050e0d1447142878f5e18ec30a86c90cd21cfc347818f0322203442480a722120ffc46185c1127109fe202827e84a706ec49940e7837624cc02380e709b2247a073c04701ce21bc0738247069624bc3648669023a0c7c1b180470042149c10d8253117e2c2c053893506ae02fc275876d108e1f6404a85b91fd6251a129caf302fe047483287670e3e44440a4893507fe211a073c395069624bc30a852b0a32011c0dd86290736009409b801501ce3ca20ddcb0d03761014129827f808e05ec00e8015095e036a129c1bb06c6248c337825308060484273892f072e0e6c8a7886b125a211447886d10b76023447e426587f62462129c91907f606ea123c92f008e0e5c1cd8286845709fc3f941bb925e06ec115824712a50946360848e848f1b4c1fe8939048e101c424424782f6115c3e387d31f7e1ddc4da80a7118608441348250845706ec4938047123e16cc18f80470042149c263821b096605ec7488e5504563d7a0ddc92d12ca011c0dd894312a605ec123889b030a13547fd87c90e32480c471424790da09e40bd86ed0fa61ddc0c882528377249c4b2892f008e05ec0dd884507fe091c2dd85bd126a22f43d784c7014e0e1417c900b0e521f2c2ed9164848f25944978047072e0e6c1328247050f18ec31e8ac2848f0d8c0bd82470d32225a132c9650cde139c1b1892f02f61ebc26384f70f8e1f6431a8047096611ec49041bb824219bc2738363125e011c0bd818f13621f1c0dd863b092609920ddc17b13621f1c273892f008e0e5c1cd81bb1282453c47a863d04cb1f642dd85bd053624d20ddc17b13621f1c27384c7037613bc132863d0fb216ec2de893716162302132c17b13621f1c0c782870fb23ebc3268823028a029c14c41bb82f626c43e987c7031e0e5c1cd81bb050e1f6431a848f01e21c8c045808d04c90a1e2dd85bd04cb0e145858298837705ec4d887c7031e18f43ec85bd1176029c17c8822834b16ec2e088c882630e5c1cd863b0c7a0a1a023c92f0262249c023886b0f161f2c40083970736453c369817b072a23c407b82ff00ba033c31e81a4836305ec32c863d11e1044e8c486ec80bb062c8e74047826205ec16785270a42011c28c852b10e204c4493817b072a0e6c02e878b0f961c44258846d019e044c18588de8263011c09886df12420e5c1cd84a9139e14120d7c6d310e5036e03680da82231b848e6404791b621ac0bd811101b60174185863b026200941ca8015073611ac2368611008e033c072811315d21c3c3898753100a0b0432c834d12ca41cc489411182620444489863b01f206c419d81af120a1b7433b90788363062436a830b02f60e541cd83791fe21dc40678801034b069432c41af8222244c0c486d506c203e4185863b09d211d4098817b072a0e6c25886df035e184423880cf1fe2466415f833b0e1a1c4434e87710cc219dc1be87d90bb6242a0d7c9130daa0c2c0c4817b21da201c3bb834d06f10446098901d026206ec088817f1129044631d830b01f2005401280e504ca0dc405380210a4e0864341842b02f60e541cd81110e1a1c3c38987ad0ea6201487b847d08e2) (q (ReplayFast.packedGroup 6 0xfb41a241bb87da06ea293c3ed0b250b761f682dc81830fb4060452187da174228cc3ed233514361f689aa89f70fb430244f787da26f2279c3ed1389024e1f6809289e30fb47fe44ef87da181a276c3ed21b50afe1f682be899f0fb483a44bb87da3d9a251c3ed0ad1030e1f680c283e70fb4363417d87da05f20f6c2eb03da07cc41c44998d922bf224bc3ed034e1a5434b85ad0ad20a32249c599042e020481b44578a7e115a23dc98312fe12644c3446d801a429222bc2a91fe90376374879f0f4d02ee7cc877b0e9202ec2fc91870a7e3e6406e878105fe44ca218ca83150a1324545442d8a860ac48264301860229e2206c03d01c90fc63788bdc85070a0c3f743ed89da13c48ae83cd186503ee4e4800701f503767cc803901b90f76374911c873702342dd85a722550e6650c84d31455017607c805c86bb06441ae43978b5616c4146439586d21b8c302438b92e242fa1c4c64f073e1e043be87e90dd6143209ac1350cfe456419a80811f5a287a1c2c0851f0d0e066888d39054e35221beceb31c060a9c74a43799bba3da46e84375831e02b21b8cdb51b420a9c6c043678e3205221b2c5450b6d0d7613c885286af02141a5c277207d0d1615f8150810302042cf8218868338ec1548e1a867f027c013433b86a6409a19cc4c9162d0a6e0098ae50c060a5c36e829b0d3d0cde254850502de02a212fc5631359005600a825e866700544d24331802a165a195c01507b90c9600a8a1c864700545034321802a262217dc01513710be600a908485e700542bd42ed802a411a096c01502590b3e00a908680b7005402d42cb802a172a164c01522090b1600a90fc8587005485a42c1802a2d9215fc015212d0a6e00a900e8533005440c4297802a3ee207fc01501fd040600a8100804f0054013428d802a14ba143c4f3146509be1378e64850706b45348b7c84df08d411b8d7e84cf1bec700426585ea06820c2c4430309093e2de85e2845f00d41d040db8a5a036a037c41900dd011e3208046844f14fc3fd421d8a860bca108c53713c9083e00a824904ca40320c1c2eb11dd04161b884fa81b7190c146406f8a3e4812023c51f020900b60f8802c806f0c2c89d40138026087200dcd31044e3442009c01b0026407401b804706762362023c037035606a40099003069a234201bc1ab0352004c801890306822352011c6d7008d006e0d581a90026400c14c821c80270874009801b035606a41aa835f05060b244494013803606ac0d4891700260cf41a989110592229a009c2650a5a06ac28d81a911d6004c48882111d1237e4153862b1d1d004e132801b122e099c0d48e7b00de0bac00d891704ca099c0d581a9066204a4453818306ea1dd406d895909ce00dc48081190036245c453818311d609941b38023034e004c44080e501ee03440b5824f1b2d01be132801b122e099c0d581a9041e084448880db066200dc09489590232240445384e7030623ac176806f0eea0dd2107c01b122e06a4745896906222202037c26506ce06ac0d381a905da3bec7378e8b0596093c0b540378356069c0d4833306621aec8ff401b803606640d581a9070e1acc19982970439006e13281ab0a3614a40d4801b057e0a1c01b806f11f6083c16488ed0b6e169c1a482111d19083e143803700360afc037888b0a3614a40d485b706be08ba037c2bf20e60b144454037850e09941b3852d0a3618ac16085bd0d9600dc4188b7d10be022c31e8187041e01bc468866904de059435888150e8a1d7c7e4832312ed09be13285bd0116061c137836718da3d92037c26506ce06ac0d480db06660cc403788e0841f0a1c107835f110d083e0d581a9041d00de28d852d0c5606ac01181a9002600dc53d80e5041f0b2414b4037850e146c296862b0582099401b826f035606a410782c90536185c760429b835642cc486420f8356008c00980e5041e185c41f88a310fa03446c340378356008c0d480130536214401b86171076083c16480e485830b3c16082c3109d0b3e4739073110e0b161af821c8587099404581ab03520b0443c8963030e195c48480db05920cc44aa889f0232139c268835d0e490b060d58023002641cc0728a7b04390a1e00d82bf10aa240414388eb12ce41cc453835904390afe0d581a7062a0b8c17086b502de0e22143c881030e25a436882650b7a022c17f82bf1f960a1c4af42bf8da209942de8367035606a406d833306622564037c6610232139c7b2401b84ca146c29481a92342006c2db87988037006c42182bf1159006e4988013003601bc13291a1035606a416082c310060b14198816d20e10b16447808510750b0e0d581a90592004c00d806f058222ac3a388d0858309940d483490422336215fc06110d10a6e0d581a910620d141ae883b0592209a14cc29906820d64447429991a20d1c4434297852e23441a488ea852f0d6c1a08910850f1e2c3e5875b0fa61f1c2728365227618f44bb875111a20c943ec4285834e06a44104283922e0d24481427f831a125a132c8b904a71a9488381a70352208400d851b034e004c8d3806d03b2081c456421d8352087410f82479a2a088c6fc421f843e08d469a421d83524352107c1ab106a38ea06dc13501b5077625285f483b711fc84d41bb8bce17bc4de41b797ca2b5c2688bd88363150c29a8e12835f) (ReplayFast.packedGroup 6 0x41cc2f38135099e144407290cd14f6170c690440184d60c946f88fcb02b6345466281f7015614245068315040e28444ef8979036a41aa138c3e71a2d088e135827104d63454111846f1bf10c9671b82391a4509c6110823908de343a031c0430aae07dc017853500c509ae1198237046a358c200826b0a8a09c48448fc7064909c61358233043e11dc27e827122ed13f62f68afa880308d411b82330802358a22bc3fd077d1006135815b1be2151411a8233043e11dc69581d5050e09c428442878b32085c869801f136e09a48b942718bca434c2cc8a5300fe0a1a135c235046e08cc0ad8c25043e358c8698599003e01f403f821708ae09ac0cc90891f8e0e1c0be85b70d66145c19a82d5052509ae22b8233046a08dc6b183e71ab235840f591770bae100427e827104d6081c2aa89c31ab513f6119821f046e08d46b190d322ee175c00783e71ab2005c0f5815b00e207ec695855704d714dc135857488af08cc11a82371ac6087c869800f07ce356401d8599042e01fc00f8d6103d630940ad8df10a0e1b8c83985e7099e142418a826901ca43342888d071aca3de46a5845709fa034c8274509998626ba283c01f002e056c4db831504d23e6c48a84c383a2081a135c26b0fc909a618a802b06d21b842888b2c80c7048c2ba826900c5103e169912282b7056c51a823c878f4384869416987ce38b20adc3c702b605a4207820d040611dc11d8cf308ef158400990d30b32151400b807f042e0a3477e867b0669103e20783c71f36434c11d440f878e056c11b8235081d11be7cd90d2881f3e6c8698d62856b0ad471d43c782b6091c0ad821e87071a6c5d842f5894607420adc239044208cc687815b080e056c51a917685c3128c146415b82d2056c1208599042e434c03f802b050e0a6e7cd820c850f004c2bc85450bd6133c146415b8482166411c823302b628144e585b7050e099e2a2854b1a461944693423d880e45da0b4c9a7070626da0adc15b046608e4689415b9c4608d46a641038d0a1a2c76040df82d2099a06dc2b1056a385a004c23d01be0bac1c1815b047a101c01f85d10012033c0ad80df05ea0f9c11e8407002615e4175910b0a9200fc1f084030bd23e6c0368a6f009600644b9810305c2036c25886bb051a168481d8429053611ba11ec23d02b60f1c1f380df05d61014537897307cb12c41e68eea847b0f1c2a480df05d6056c01f823d14dd0f1e06f82eb1f9e28d4204439394aa2df2192c9150af90bd606f82eb00e60c940ad803f05e90c96346858485eb164c2ae881b05e909be19284bc847b08f4025806c820b0414564423d85ce15742be40df81be037610080dc83671afc2614169857a292206fc3e700672d8c0198d571a7500ce11a8ef51d61002600480df01ba08041f38d5680130f9c885839308d2037c13783e702d20024885839308be119406f80dd03a610ac8e38033046a0acc2a082371af235d40d986530bee3f020d9c5071af235d425b840e806700cc11b8d6a80670acc2a083c7006601dc0d9872f0e661ba43f484770ca63d244e48f5282d30024885839308be119406e81d30856471c11e8541056605a41f28f471e8a194c2fb861f0ff21cdc0d980331ad111de30f86230bee3d2c3428f4c82d3002411e910b0726117c23280df01ba07fc0e9842b07ca05a411a8d6e82d30acc2a0865308ee1fe40b487371a5a00cc0d944778a82187c31185f71eaa1a2479141698fea1fe4001873702d206cc0198d6c87cb0f94284440f8bee11dc207450990ce17047f14507846a35ea11ec00922160e4c23480df04de0f9411a8d708013002406f83e707c2346c11e8e4e8013442c1c9845f08ca03740ff842b238e14240048d1f1a42343468e8d1908ee12dc2fb850e80130e4c284910b08be119406f80dd03fe10ac8e383e71cbe00247248e4b1c8e194c2c585f722961e1c8974009801208f472940098bee141c72c8def0b1614e400445078bee12dc03b865308ee141c20787a30f3e1e443fa89c90c3a1a2471c450f881e1e843c481688a13442c23480df07ce09ba1c9c0df07ce212c1c944158a1e162420a84b507bd141e25b85070a1244bc3ca840e8727364c11e8d0087231edc25340dfa216471c06e820107c20f9c0ff85cb08ca11a421580df072637a46c0845f07221564704439387260acc8878eea81bf10ac6d1845f01bd0e4e6a482431df10e3e1c783931da5037e7528e671d62068c2ac8eb301be3ab22e5c5cb1b011746074804900d9172e68182431b65170687f91668b730af4796451189de0a4a07dc3250985037606e807281bf3a9c07d8ea881bb101c2c240bd817a04f401880dd0e12037a1c8ce171c1638546f48e111c1a068c07dc5390b160e4425b85f70fae14443c887a501f5169e15b82b91b69169653682bd054a3c122cfc4d709922b522cbc78b1f661c521a0cb350682361a2c9c5490b0514be29781e903d633fa02ac05500a205f22b9c1f1209d09d629a8555222609d42b9457b88a6413a2b4c2b10e6913f622984fd1faa46922b1c013059e0552061c03d018515460d68e128a87150c2a88ddb089a37322a8c435086e374a2a1c82b1bc514f633b869c8a6301fc0be452f9c2e3bdc0f88cee8a57118455045298c520fb42fe85ff0bd217c40f943ed906e18a21cac3ed0729097e1f6825e868b))))) (q (q (q (ReplayFast.packedGroup 6 0x168687086f68b27167410b458b961213fc58c45799612009458c45778002307463a824318a515d618e81528ac71bf4526455d879a09e44e18a4c8ab312c475c45419c1e339c774802d1da908b66d282bd1d81006e0008541003608fc1168df48037000400d44fda23213f22a0c00121a914e6000850f9d4234ec11f8e02848300041208e051a7a090c75f4037806e2b02284c4710965141e08d84b3099d13f60008c6521ae3072267c0011051100674d8ef308023b821cac369072a13dc238448b952212c2074d0c901d111ee858840883f306540fc44778c920f32237c07f04350b0e1198de28123024416143e5880a0f9222ac55f13811006335874d08250e665258b19153a1eec58943738aa6088a199c5270b6d0c96059817c861b0db418c42e18a962a5c2db42df8b6a16b410f42a189ee4332143cf9d213507760c581dc842b08540b88d370a3a13ca13dc21f03e509e6248848a84ef113c2a142758a86114c7fb42718b2a19ec146425997ca09645f542678fe21914146425996fe2a2c01b8b92849b29b42d28fe11cb50926292821a847712cc08d8eea84730e6426384c9144108de22984511e7508ce224844b088a3d02110c25f0785087e323864305190786512847a83ab294c12e41b98b320a320b4c07f2095056e5d28a4314fd054e4b984b0829f00bc29a91f2826b02145644123a36a053a08ac1b5183213bc16f8527051903f60bb817102a502ae05580fd159102ae1aa835315b900060008407026a000404a8123015634540ad8fab016e064c08a827915920d645b4415b826a048c11d822100020254237804d01563454690815b146a3f1c0fd917522e6245468081570a96454c09f82a11571056e09180ab047634841f18001080a02d468a8135012a11bc37c81fb0ac6344c3b48373206e2312055c12304760f9c09a8001012a11bc1348325014608e40558cc503ee38b40dc8e2f000204d404a875708dd02ae0918239026a08ec11080010eae38bc026825907ce38b401a8535012a16641d1877d0dd609d405586f9146a3f1c8ba9173122a361c2a591531c6a38ec3f18e1a8157004c0e081fb015646ea08acad906a62eba033cb0f06a60d545524001824608ec09a80010bda09a4200406388aa1a72000c1230476019c11c8271026a048c03382391a4600046548115216234340ad85d700c504560918221026a096412b80670472348c29a80130476000465481f70b3246a43be86eb022a34640b485d72271045611c8d2106de426c2b589c307fa02e405582871a4e16d43448a1304f62fa2055c36f0155000609180670472348c11d813504920f9c68b8535022a42c46868a7502b6155c2eb8000822b048c11d8221026a095c12c811502d2175c03382391a460f9c68b8d19043e155411180391f1e34020b4c23502b504564e183fd00ce08e4091811503f6344c09a81bd061a05a413d89e882d3019c11c81231a2615ac110813504b208ec2cc836f002602e44e582871fbe2fa4133835f15b502ae2a5833304d616da033c0ab0246019c09a90b1047617b40ad40ab8246019c6f68e370aae078409a90b11a2a08ec0ea816880cf048c11d80670a8a15848904067824604d468a823b046605a466280ab1c6e07dc0da8535037238bc4d789c300ce06f41fd89df141a41ac5084233824608ec0b481231c6e088409a825904ae345411d836f043e08cc717855503aa08d61f183f883ab00d40ea4233806a14d42cc801307c615ac08a89c3213638c40fd83eb00ee0e8c711877b0efa1ba437583270a16088c2bb85d70ca202e471d854b050d087e0e98072824708cc11b82350246358a0eac2230bae056a0cecf0f057a36fa091c19d0bda08cc11a8d610a6e08cc11a821f1a56075409a819d0bae092452d8d591a5603a404e90050bae0924091919f1961087e0ce85ed033a101c0ce85b3043d06ee2d786dd03761a54170421f846608d46b081eb026a06742e4836f07ce356410f81c10bde004c1cb8735037613bc7bc421f83d608d411989af163e09dc584840320e62c6454e8a4b049a0344581419d826a067404a821f0a8a20f4237421f826a067404a846f046608d46b08135033a087c0de84771f5647da23bc135033a087c0de8235046607ec1f38d4d146a35645cc8a7114a1087e09a819d043e3eac37c421f833a087c7e386f8843f08d4119804d033a07ac10f9173122a0f9c2a58d590df21cd451a91531ef111be0158260833b04d40ce8401a162056e0ad8408833b08d4119819d1ac209a62a2883c833b08d4119819d07ce35620cec53703d6087c09a825904ae166411a823306de004c0ce81bd038202e47e5840907c6357c1fc909b050e152c6b2844d04d24132143c5b7232e0a3437087f084d3145c2a58d6504d23de2135c69709ed07d623981f484d30af453e8d06843f08cc10f42478aaa088a0adcfcb017104d6135823b02b617b409a415b826a09ac0ad82470a8a45dc11082871f8e45ca123c26b047508f62159114826b09ac11d813504d60884869807d048e02dc0cc823c848f09ac1108599042e434c03f801f02b602d4870823d21123f1c1c3831522e61acc28b8cba844714d465c4221848e088411c8d0e826b37c47e5836904d6056c19282230802088411c8d0f1952434c2cc81f7001e007c03f82170a1209a428383150dc6) (q (ReplayFast.packedGroup 6 0x19e03385f48707063c1c24135826a409c24b407d80fa14c2197c2f31f4104d609a89fa86070cbc28742819d823afc3428eba84470e0c140830316f9080e39a8d1081d7080c07582230bda00ca111c5f10bae088c0008ea31cce296475745a188fe15b41cb42239aaa32bc6a7802f044634a217dc17105f60542111c5571aaa088c6a745678c4a189c14644cb96322c2454e8b17099620220e7d0bf039d150e2a48f8a8a4f17b42c24525935e021454e450f8b3a1a0202bc9c300ad03260648292882b10547e7838e88d311a41f444d390ae162a206c55f07f10eb67b883ad081a3b02173c4f10519015e4b983bf00ae159c17344c78ba602841314497941a021456b444599da32fc1218cac87231e043278390839f073c24642ef8aae291207fc0ff05de111220ac0eb1aa203ac2ef849707250c1e2de87de81d703ac183841514cd03ae0758b1c892f0004857444594960bc45824433812a34da20ac30706122a220cec19d1c4510361598e0487cb032414a43ad9ee23a821c7c3010a710bbe183830905dd04c609884d3098d0de67b48379088a21721bccf6908660de2161c2c304650d06292862285ff2ec42b88bae85fb2d9c4cf8b7e85bf16f42dd8aac856f29ec1a042a58d2e1a5413d427781b609d60c18b7c83af144c80940ff96fa03fc5be8b0105fe291a065c6171b01032606480ca834709d42a1845104ed03fe18982fc81d72c0c1858a4a800f000400340718a96149c34a85b6807f0b7c34a802b03e5001e870803f007a01c4027873b01d601cc07f85cb03ae116c1c7846722c610ac206813722c2028c24b8585060234ec7578ea51cce3a8c7548eb30aaa068c52e80350742021c2fb877b000e01dc1ff879f0e5a105475341d781fe00fc039803d22c2125c2c283011d5610140eb86c481ff00fc01e873b01d601c403980b501fe116c18e8fcb070e1ad44b540ff807e1cec2068073016602d401e8071009613b446b8497063a46341c386b50b42161407f831b1d7247648b78eed0572383a139cb79004a2da208bcda7086a36aa05ec0df16e502ee6d88ef705523a72037c405047500fe01f807323a200fc24b858500e6101407f811b1b5a383c15b8eb8807f01cc01f806f15520f9c874845d075a012c24483e480df1cec01f84970b0a01cc037831b0b8e02ec22c80bd1afa12041528a35060102f639d85c70636125c2c283e3017a0a94180811105c102f62408d451b6202f4777406f8e7600fc03980bb08b209cc20283ff07d212c40838649219625bc037811684e700fc05d845900e610141ff84b10c92432c4b789c300de15d47e390cc817700fc03980bb048103fe24083931dd102ee2a581471f8e0c74180850e807f125c2c280bb007e458407f831b01b6075c5be8481148e2c0417f8eae81ff02ec46b8aa9092e161403980ff04e6036c18e8495231a09e2139c4811dd2101413c40bb892e1614139831b0175036e06d8e031b460af475940bb885611c47d680df090202ec757427384e60902240cb7d160615c45bd427388e601cc2d1849106da125c05a80b3080a11c4258848102fa09cc40f832d003509ce06f8f9d16fa0bac5818b7b14ce2de42b882730f150bbe1778a768b973f7c20642a59c06368c1528e9487bf1b842e541178786270c28e90fb07be045c14a403988e62c4a018c031007200d468140db81b636041598db48c2f0aec70b43718c2e453a116c22d1c090bf617e8a6281bf037c1b8463782e20fe213dc36d04f50ea66bb813b1bb902ee7668ef71b6202ec74e40ff807e03fc1d446359e7a377c2298f6289ab13542698adc8c5710d47ad40bd9dc602f476e41e383c618ac764844d1dcd18ae22384431d95188e28b85b68307060c3f38eaf0c9e3aca160c2c104c100c669f80311b4d18866a28e13047e3af2180c30111050ea620283a88c3f381439a8eb48bbf1b146a842ed843e0bb224dc0011c1e350411f8eb8892f101c03941af885606ba24aceb91dda0aec6d6444b8a6a45c41d2443f8b6a125a05dc2a90175017624d805c86af0d4c1ab43218d92125200ac2530029095e0c4843e846f112c11b421584ae0852073c6d501cd0a1614283208533094c14c453d8dc214f21cbc013072d128e0da84a2892b0bfc55942738da2177a058c273016110fe24a843e817f0d4c05f42dd86da0b7230ecd811b3208a468146179f3a071c0a64607856e0ae46e142c388820b0a119c60704662a02303cf3b1e7e11446e742c3888e0b0a302ce2919f109de21c82771e7101be258806f09650bb68ef82ec86070c0c54445fb89222072065c0cb02f917d62e08b19138e2c222f8c73910b51686038804f0b4109be27d826e8bd7448c10342759fee09d43dc854283d307a472e4325816a0c92133c26703e5037e06780de8bc701540e645db83ee07ac66445d1896212cc22d914e8b9719d40f943778daa0dda1d4c4b10c920ea2251cc190945167e5268971229d0e2e1c58a4c836f06dc2cf8add09962f7a2e0cb1f1632135c54e45af802605540ab803d05f106ce0bc81b2817b10e405e4425865e418a043c035010e08ba1aacb1f06aa2c220d7c425035d024e26b8ad28123024c04841ed83da1aaa187c4f70c510c061838301061e2df22b6c6450ad90c3e189830f14c9087610e86ee8b4b000469f8e07045239f2263c4c715d9) (ReplayFast.packedGroup 6 0x18454f421d97962e9c5dc827f1415085636f85b50be9070e3cd8ada834f121425840c5818a0a42091c6b50c1d02460488123080e101451e82cd034e0f8c1f389b306ca46d480d91010abe3f1c03a83190cd642fc1e041a78122101c1668123034e070c22a91ac8387048c0488407059a069c144821910cd069e2038a3d07fe10140fe8095149e094c8d686c10d6e1af4015807508da40ac7c981c31f5617ec18c80ab0cd63ae20c5c4070556062c535818916d5024610a8123080a024403a85f70966046c0c9888521a6133a048c3ff040e270c0d383e7080a074c17580a30856024410e831505a615741394091838646d40c980912359085610a840504760ffc10389c3080a048c18c8f730aba19ac77542b78b3a08620c8c1f305b60bd2091c19103fa15bc17584070482168c09181c3080a0ffc166869106ca293c7e382b7051e0a66000806582260a645668aef05be01921d4c5411a120ea22a0cdc71aba04f479544559a6e219a20fc2451c1e36b477682bd0cf50ade2488405080e046c1e6847308aa15242be41eb883e2daa0c8c1910b9a07ac10ec319080e06647e389151f5615020c8c191056e000410e419187ce07aa0c5c18b032229922a0c659040d092616a824902f90936254860c83d707ac10ac3150332081c05b821510cd07ae20282070eae07ac10380a306323dcc13c8001049a15020f5c491040e0bac7b9800103d503ee80d891501f50ba61f282e882071a240818ef889df3bc43438ef2860713bc18181f2806f2ae451f803715ad1a664c287fe85ff0bfc2bc4169848205a400d4627974e20245e445378a6e189a347ca9d15b615c456c46098c123b022a8c001179a2f2c5b985710aa100b67908f2f005a38d2346cbaf09fe2f8232bcb45173a2f2c3f58bce865b144c4cc424980fe0cb412483e4891f0ac42474273800206c413986051d6a337c89b8eb68c0b0d341ac8ac886930ad48b94347868e2b741a48ac6898f195c58c441f86a62af2131d09b04c6131c20f40718d761acc03841eb81be09ca0f4c1eb03d1176e41685db0c0919f687f8fe3043619f425e42ff8cae009417f465797c615c45f045378cae33da0d8c1b11c0e14dc766468b92f6384a340c2b500350e7e29a839e8a2300ac502836f03e50a9e32782a68553340c6a482a91a71080e1018d3e85230a44288467b9d92413c7074647889a10d4772461d844a0872290c6470a41181e0e283188b8f139427484eb17e507a60f48cfc88773b8421d8ef28aef0f8c25f44fd800218720d5c5a903550e6e365839a870700041c141dd86160772161c49105850b0636f869c84a7094c16042578622095a1efc36907bd0e5627e8576842b05dc10a41b9835206e20ddc6e3072906ae0d381ba822b06ac08a45298a8e14a2198c54b066104c657181310b8d14c61a08530824f41bc0aa8127209503067bd80c102ad125e831853d22e5111e2238e06847f40dc33a90ab2095087610e8497047e18822fcd1bf23d1177e1838141027e3412016c02d19e916e613081d502ee29ca082c1050002044a11fc1f1195a08fc66f42b380020aca24bc001043a1cd4223ceb5047e34fa10ece051c0e385c7088e010d1211342fc821c802b24541a080148713038c0708026860f36fc786813d1a990aee299844707110ad62cc87ab20c50ace70b8ec1047e3522064c59920c634dc06487aa855f1b7c80342a385463802156c97d0ef50aae2ef8b25060e2daa0cec19d05560ab415a8d86855b0abc1568d94833b06743038e2b05763612158c6b5092d0aae15882ab0566372220dc6b50e1509be2dc841b202e36320d9c51f036609ba2dccdc70b7238ca028cf830d46014211cceed1b5a383c4078e9883ef08e40fb42a79c260a9c74e466f9d7a193c760466da2a2147c8a9466b88b620ba1b5c5010dcd004600891e485230dac1484669840e0c7212dc25b224510a625891ef053d0f06235865b0851096e7eb825a813b26a404e80a10781096e12d89c30a262a52332c4a92171198e4208cd683af15140eb857c8cc31a5434b850c8cb719b4239428b843e0a2c8ff8a7281ab076416980d48a5f14bc7319155199d13ce1b4831509e6081a06ac0d501bd00de01b8ada83ef286c51884cd144d07ae0fb81eb1995084e58f8b1d16062c641098a9c8cb346d427945eb862a17aa32bc1f703d6331a177c64f05dd193621580751525190e7638ecf086e3b2a320c15d0872262a1bcc37902ba3b7c21a8ec8844b06941128e010546385a2ddc5bb179d18f68e9831c860f0c1c5b646279c0e3b340f88ce08533044c313425b9fae270c14c898d04b50bbe75e8cdf1d6a0bbc7344639836a3062033c1d900cd18ae7088eef03e233a2028c97103921cac02883f88c4f0094567862385be1f7a19fc09b067d177e0128b870bbe2caa053c6b5014d185e2de89848bef003c88b45f5852e1a721c2cae71596266c13f8ade853f2ce425f4225853e0ae467881f11e110616112847c82f706140bd85f5089a0e122fac17b0c563cfa2ddc4c9178d10be35a85ba830b2bfc0c28f41085e3d722efc5bd0fe5172e09584be8b8f2bc42668aea80430f8c01045bb8d761b04133453182ae3f948b6450f8a1e14c41518ab48a633c1414f8e5a8a1f3cb477f82a71c65125e35d86c10d86099a1c2c4371e690d1e1a3835f1741))) (q (ReplayFast.packedGroup 6 0x4c214ec1930b32439a059c54b22e606a42cc80b30ace1014135c4b30417046c24d40b38a96147c34b869509460a7410580090b32446469b8131016a02ca105c26b03ae082a135c20b035244640fb420b8416152c8b98fc70a960c6418e863f098a0d22105c54b22e61a5c8e68405035246d41ff83e3220203ec135802b0b36088c10585f1099509ae34b86952232152c2cc81a904d6099c21f84b103e90a7604a825283cb079436986d5175907965f186db1761010e4e8808515710076021802f0a7646a40f285570ef6295c8e1801d148a3e342ee81870b8a420a14ac0011b690a0615884b0822b3e7408a897284ef02f431642638ca20fc2122d1a7081a15f2081c281020613ba11dc145170108e674b8ec1053a3a82116cf7706f9089600483250c7204c2104c46500e907de2a582e70cc107d6104841483bf02441064139827211ca059c0b322e5073e35a82d70521072e2178486835b00f47c441a583f6001a065c22d0b4e032a0c5c5991555060e180818a82f7098c35141738efe0e920b4c6430c8e10ea098c205000d032602b914e817b161c574850302d20552039c1d3000e07b2024c4b7178d00de28b85450a9615342d88049007202f4064813107c6463420486a3006e11cc32d80731fae077c825407388e602842e9918d20720f041de90c30cb609848a8849b072600041598621088e069459482250d120aea01bc0390b62153405e8131231a01242a5854500e60c5403a803680e7046c03a8073047504c62a68039017a01242d8854b0a8a145c098846d00ea430c21580b90b6a02ac0e78cdf1d6a3b047028ebd0cb6081c2b991511edd04c601c80490b6215342a581730b6a02ac32681f4819300e409885b10092032201bd18d08e6046c1d48036826316d42a68039017a01242d8854b0a8a144c8c6817b062a060c239811b0002133c7738d41092607dc0428130830711b486184c282f701cc4db81e302f611b40e681d90a4a26bc57b8b1b1632170438b417b88e60e645698b731142282a0b9c5b50a9615341228049015636940898ec11c0a11cc15e8aba825b2c0c29283808193152c2a28a050b6a02ac75c866f05be34f205ec415007215142a582e9040a013486181728167032402ec249056900e6024854b0a8a02f41b4819900720ba40598178807302f42a2854b0a9a16c40248369033246340968315000e00040f18315231a0bcc01c85db03b215440d683cd061e4274153403980ba00e2096c31b03a6024405980c308e6046c000841e817b05ec18680bd02f6152c09240bd82f601242a6854b0a36145c05a80b3000e02f406181d303f611cc00080310632060c1f282d5025a0c920c1c2c7149a13e411c417b8092152c2a282e9016a02cc05e8179818605ce0008276824b024418e40bd86da446453783190645012602481930a3605548da82cf000d01262d8854d0a96145c1f181cb009205cc1b4819520de46341f2840902f205d40958125030611cc213817b000202f20c1d0c308aa013c1e0903507f105e625d829482e7072c024818302f205cc0aa404982ee05c40248295a18605420c1c1830632060c0e580070b6215342a581fb0a2e146c1778409216228140f18f9b00220f8c2da82eb068a05bc1e282e5052a40dc1a1804f2186055a1a1d0bf07820d0a1e2c6c1078a0fe21a2c345025304a40b442ef832e407c18e83190d6a1ae40088f9b03f60d140ba81770181072e0e585b10a9a060c2da854b0a8a145c177820703a6055c05c89910c3e46040d243438c4e16ec5e442ef83960c740c141cf8b6a15142a689910a96073c7608ebd1d720c3c45982ee839f15342a585450b6a264430e81a51605072e2d88515032a072c8c6840921ce3f5a0e5c1cb0b621514103901d03b22c6c57b8b1f20de1fac58341cb832a16c42a681830a96151428b85150a2640741f1918d20de102410b8083039613cc2f5812b068610820e5d01d032a0da40e589710bc6073c0958421878210840bd86568687146c28990bf03a2003404f86670685060e2a6854b0a8a060a22ac03d2345060e00082e90306078c5e68473007a001c62e8204861f145c2898b8485e70e4c2ed8b0285d3083420a42e78dba151c34a85a90bca09ac17342c58a8e07cc179830e818313b4174406f8312127431d83112285017602e80071f5501765258455080e2c6c36b80cf05d6017458a806f018203948bd80c70b3e0c6a060c01300de06641b482c5018111562028b188653116c88642c5800e01bc0cc80e1058a02da109c45b00e901be120803d06d2101c03780911f8e0b82037c4070b4601bc1b4803d236a06647d58fc7122a15fc20285e303b2084a037c03d1f56003c071806f21a61014283406f81c601ba127c26d0f66093a191cc2318ae08a4634419d833a3864880917a859b0ca4166854513660c8c514400984820ffc8e38009016a02cc2038a3d059a101400381ff0402074c2a2876306ca044400d8217223219dc286869708aa12146a8811b0002111c2158e03075a413a242ca6f04f2126a22ad119096225cc06443ed8a8e0fb219bc2cd06c90bd620b83370a0a1aec31942df9422021456d42a78c56385c15383f085b711fc2b642ab8776123213fce9d19b607c4700427395b2265c568827f1591072e16d81ca847711cc0ab83a90d1e18d467c8a7f1336) (q (ReplayFast.packedGroup 6 0xf8c1f3813f051614cc15282bb051614cc09f82a505550ade27384e513b904fe27384e51852114c7cc8c350f021f0c26e813f184d0a2e15e82b7185230b461b85450bda3e6461a807b8ef61e0437487c300f60a2c60d868322e50ade15e84e709ca0adc64282a79f3232641538780857b114c15dc45119110ade155853f05390aae27384e513c6280464442a7827a27fa152c45305390a8627384e5044e11343e0429d93c61e34892429989d2139429f8035074a1dec3c086e90f6e278c63d8c970ca6129a14bd1a505273c2c4f3428f87224692145c4e709ca136a133c4eb09d227320fbc00118f107261229022838f06344ce417980020cea048c34d15750026203800901221612019c01303ed00361338fcb0dbe00cc006850507ce05bc009869f235619cc33b82970036086c10b801f0632080c0e390fa801b0a3c0e4800d08c600cc257826700263f2c36f832d02b205e418c829703aa46bc8a74033851e099c0098fcb0dbe006c1f3907b0d3e46ac3398677052e164c10d800f039210540e0828b14de00ca148c27b052102660e08098851f0f9c350428b85da0b8c00f820284d302f403a42678b6a153c35041f7872a07da060c3950181072e1ca81ca84bf0e541624091872a0242124c395049106461ca819084a70e54181424d872a178a125c395066501c61ca807084730e541334237872a0a82110c395044106ae1ca81aa80ab0e5402a422d872a14a2112c39504bd080e1ca851883e70e5427d41df872a13da0ecc395057d07561ca81f282fb0e540be41d188b20fb20e7c0a9082e22d20ccc44f033107262319060833b021456c40998132094a07ac395087d03ce144821a815f0c4430c40878dc61724530400b801604dc6748cad027a01d465b400b888a0f9c6708ad3181e30342d183e319d232b46718035045e01dc3bd87850f02021c37487c30146002c5e4818f01e613841e783cb0d9a142c2c6858f07d62dbc05784090dfe175c2f687d919d6192c22540f3979232b41f18ce300ee33a42d184b5099212dc5e78ce5204640742d9860d07d62e9c5e590d1064e2e742c6833d06b9002e48e891b09ea100c27184dd179629fc365819d01e603d4005419d99da303c60683e3080a0fec6718a0b177212e404681870cbe17820cdc1d3000e07620ccc44d052906560008da4831718145b48353157101ce1ca807282631a3c042852502620b7a0c1c22d047105ee291919882f311748a4414f846608dc161844f1ec104e64df8996826315c4507412f99ba3a8c7528eaf076e46a201fc36d007d049e050817a82230adc81d41058d82073a061c645055502de25482f4805b101c01640b5832a049a059c52d051500fe34b803e812f0dc44b940958a960a9203ec12b0026416c82c83d307f60ff45f486bd0b9604bc5f086cd07fe102c20b807d141e2f541fc818f075e11e4543407d82e2415419f407380fa0862035c18107362c4440583fb1631019e1268fc280cb092c88c86df009209a44d984f10cee075202ec0430405012688c90630cee13c44d940399dce3b641bc80491dbd00b6202802d0166019400480390b3210cc88c80b521ce05e201cc03922e601940598fc7000e07ec2fc8a4f00b900e6016803880cb01947e380730b3210cc0359119005a02cc04a806708290256048831680e7166410c801f086601ac0168065056a3f1c1498319147a0ba2035c0651f8e16d401680b30b3202dc0c983e70bf201ac10c800f0272082a035c02d04c206f418e841480cb00b401c9172805b1014000806500d6001c03981a5022200b40de80b5012a0dbc14e80b30186036c14e809680e7019401680b3237e293a035c06b00ce00b2035c06b005a3eac14e849101660f9c13484d300e6457c30e406b805a293c7d5829d092220cc0ec84d280cf0dbc059809102090196016836f053a1244059859906ca45cc2a6806500ce077c3158fab09a5019e7798e111d96001c03581d30e6a2ca415e917b1b5d01961f1859900ca40dc23791ef0aed019614e81b6805b0a74059859900ca45cc10c906301021534007801f206e101401682eb00ce476c0e981b700023b2c7088ef30e6a0af40728dae80cf166410c8017122a0d9488c80b30316077c0cc81cd00cd00b62cc8219002e019448a808122e615341ff83c3080a418c81b807f003e0d041b2829d01660a2401682250262074408390b9095900b6040840520c640dc2cc821900fe003c0c58199014602ac0ce85c30059041610685450209025e5378097157104164c9820c80cb041403285b50b320864870800920c6007c00b81a9056a04c4092cefd051a0714149410580ca02cc831853d00bb002418c80b500b9025e2ef83071aa604ec6e04065853a166410c801f001e039405991bf053a446404085991a6e418c29e812503060f9c0c5816f033612c4259828f0432005c24880a30352168c238810508fe106404b85b5051a0b6c0e481d3012245dc03281131d463374752814f0c462b5a0cdc4b109660a3c24885a30ade1514166824508b6041414c41838336062a092c4050b4602cc24890630a7a166410c829d0512049415381832232077a0c1cafb01b6060a092c0b320c614f488c8124854f418c059853d223210141538981012215d2153c405147a15140dc856102a501762cc9063056a34dc1b6805d05ba) (ReplayFast.packedGroup 6 0x184462283f314821bcc1f18141187a3144605801d189e151c2af8a390afa160c25484830bd2097a0bac04100f6049c0548005035a05d462783e318a20e340e7877a82eb010403d803509ce139414b4141818e1404093800507e6013c8d7915b1f3e08840ef84a9141219d4314413b80f604ec0ba844f087a328c64f81b3192205040d68ca4828301ec0ba844f087a327c0a0800482eb04ec054807b189a312c21a8c49036631140d68175189d073e001826703fe302c8798c3c836727d409341ad80f614d4020803505260e8a0bac005015201ec626843518920506300823c827702a40a0807a824f02a403d813b024e050622484411899049e020812713c61ba43bd822f00f5049e09d8491015201ec02084e709ca32646238127027a13743e18778827702a4020807b000a139c272813b1932311c64b813d089e073c26e87c30f0240541c68c9b193a17b401981d0827702a4020807b006a00144f187930f8604ec14581b3028205962f6815f8066075a0a0c07b00820a7429a80a9194a0adc627413b8082278c374877b015201ec215813b0282313c29a83d0828301ec1ce8141000904ee215807b073a0014227813b194a0506116803307d104ee03d853514bd049e054807b02be311a063c4e709ca2f6406384eb07fa274a063c07b073a0014063903907a60ffc1f480130a9601c407d90ab097a05dc825860105960fe40698127082e2652093c6a902ca13a42728ba313fa288c5fe81270e862d4a069c54b0d2e16b4112828c818f00040ba804109d613945708a8f018e0f8c1ed81ad0462034c114867d18cd031e27584e502ea2b8409d80c681a7000405480d3187d031e054807b073a010463f8195146e031c640413b8152010409d8141189906b6054804118a204f465341758152055a0afc449192d0376861820c815302a4002817501ba01ec1ce852b07d102a600281750c0202a47f781ad02be037403d839d09d6139433a83e90a961a5c2d6801304720b2c5df417581ba06b4054807b073a00148ab84bd07d217fc31840a9835a057c06e800508c2119c25e84bf0d7605d405485c707fa01c423441ad942e057e1fd8005035a119c0af80b7027d057e00281ad08ce463423084eb09ce13a45468bf1176a3e5c0af82f71729057e27584e7000a119c8c68bb501ba1ab40af8469080a100c2d18a1504562fda0d6c3fb09d6139c5de8fdb00e903760d68075000a06b413b80dc835b001427384e508c2119c14c81ad05420fcc24384890d7605d42608bd88543001423084670532275c0d6c4eb09ce0a841f98bbd016f02dc35a81ac8543121c20d848885330a6409fc4eb09d204fa14cc4e709d213942e383d317f50a5e09e84dd0f8645aa0d9c1b318a1073e27384e51932311c4f08c948367329c0638c9c835b1acc0e741738872104203dc4eb09d2139403d8bd3027f0fec5dd407b80f604fc621804102e606cc6444173827e001427584e709ca05cc0d68bd9177e2494516812b07e60eec19883e8835b01ec14b417380f613ac2738173032e054409581ac82e704fc03d919d0082001427584e709ca2f645df8925145a04ac14c854b02e50a66195851d0186123c22c84b2827f01ec00284eb09ce13a4272854f027e0f8414c8bd9177e2f4c4928a2d02560cac1658151077618da14cc13f052f065c0a8812b051f13ac27381ad87f62ef209fc041027e06b409e81f7800231ca09fc3e7027e31420d9c13d035b13ac2728ad107f62b5a0b9c1b3191901ee002908f13ed01060008c1e800b01ec61a807b008230540028c3902e607dc22889d907c230b2020c07b008230bc0028c3903ee27bc61a4041808205cc03d8005187207dc1f08c3513b230b2020c17300f6001461c81f709ce139460b804118120f8461a8c2d08861a144f58c310f2606b43e1813709bd010603d817308be150c61b8041000a30e40fb84e709ca0f846168c3513d61a143cb87930e6e1f0c3e284df184204dc8c1417380f630a40fb807b186a11340b9803b182d05ce0fb853f00f6001461c8c3502e627b2145c3a713d5090e27584e517920fec5dc422989d613942e3841717dd07fe27584e90d25037627384e513ae0f4c5ec407b81ba01ea0d9c24318b104fe1218c3a81bb090c0008c54818f01dc27584e713b60ada03dc00518be27e4002c3e7000a07dc1f180dd00f630a409f8c431912278c3c9878f0f4a1e240638c87086e27c2063c0c7190606cc2a289e7191506ce0638c8309d613a44f383b307623e9464580450aa6318c2f6858103fe3042063c0c708b6419c23f851f0a2e14b41df842307ea06cc28084aa800b03740fb853f07a201ec06e813f03ee3054002844d1869001661a84eb09ce13a4272828f0ef61e0400186e90f3e1f0c1e583c913e2136c002850b185e1a0c1dc828b185501ee06e83e703ee00dc4fb853f13e60a746188c35045230dc2f6807b051f3ed460b422989d2139432784a70f6a0e7a06ec13f07ce0f8c0fb8c2d190a311c64c803509ce1394113844d0ef61e04001879f0f8627c426e8c95026e08a46478267052e304c64d80dd035a0a62114c2a118b61134113877b0f3e27c464a8683006a0a2c01b8c97051e326c2f69173045231aa145d06708fe147c22b8340827f0f9c1f181f709ce139409f828b190a114c153428f89d21394147428b83ee)))) (q (q (ReplayFast.packedGroup 6 0xf341e0809d00ea2d1424a805c807300dc01c413d85960082081c1410811021626c8085029503a626b80e881f706240c2913e818f10ac06340f3802617d2062c55f00d902562a580950b6d01765c1823b13a900ee07d84b108ea11b418c814121860c6c03a842b042608247be828907c6002400080f3027a01741fe8103068229f4103825b209619f4159831f036e00ec200405d8002050400981d308121b8c2d585e7072e16c406282390cf2017209ec00107c6074c28f8645122a29f41fe820713860a7c02ec05d036e2ca2079cf7d063214f42d680f30035040e35184c281f73df4350800102060962065c4a9220501967e584b28013055c000898102be00241208691066e032c858825d00ca1022065c241066e016c0af80090922032c144813c8197016c2a2856f0196044c00d898f154e2afc03284970bb207ac07d415f82be090201dc03b1edd049634b8124815f062405740b7895202da02ec00100b905ce00084d281ab03540f6416d8cca11ca0b5c53519810516000868a8253004c10a404f84da185a025c0070032429c02d90c3009a081401ec157066d0066009803d034a430c00b80190096013c194846d025205142d585b1091e12c20a2c409216204f6869801a8253004c0cb812903b104162aa81ef0e620842074c3831f0a058c1b387c8801f0504007402f83aa03a40828820805300bc6598cc70052345a09cc3d507f1049e8618206823712cc6a841018d9e0dec0f340278202009c19f83bd04a20fe2085c10b16320ce458f410b80c210c202fcb0309022df45bd8a6713a2042c5bc4039a2e6006a019c40907ae0fe2015c03307f60f9c1f1805b0d2e16d4009838702da05bc0b88fed004200ac16583ef0c4a180408d84b100ea00e2019c3e30d460fec02d86970b6a16b40098a05001600cc31286011fb212cc0e5805e80670f8c3518697001616d42d68013059603d404a80330632049a02fc4b300be1da475c4127840a0992092c1df01e901b62a2806c823b016c316411580ea0652082c2530cfe080a07dcab7154e2afc0c6824e81a701c434b81df01a503960bb82fa816700046d1407f98c20ed2036c1570af901ae30d829480770ae4151402f806a00bc01d8ca880c725cc0e2811480930f342ac402d85d607e4111401f840a3e3c106400f96362c7c4d78a9d0a4a01aa002c363023a0012005c00b00b60a24869400b801e002c2cc82170cee434c00b802d003e049c0cd89cb134e272c02d811315322a6c55183050a71007e869800f001600b414d400f8bda15142cc8d37010200b402486df0391002e005802d0b32434c00f807f042e19dc00b81a9066a018c092800f02ae0582031c00b005a434c00f85170a8a45440b0400f805a434c00f8599042e19dc03f8335020a020469b800f002e01b405981d5001606a4092806302c102ce37086df028a408c2a282448017434c2cc801f042e005c005831d165a19b4059400b863a00dc1e3802d0b32434c007801f00fe016c07282170cee02040d48b2d0dc204141c3829102de179c1f3802b0baa123407d8fc31342044c09c8379001502ce0168599042e19dc0d4813d063a152c34b831b1f9609ec05982cb204504f6869807f0b3234dc10b8a73005a016c29e8317027a09220b0c72121a505760ab820681b7036c7518e031d6615ec6d141578bda09020a7c53f1099042e13e818f0da6018425283130fda437c83e86af02ce058408541459ee619a20a0c241027f00b400d413d8a06067a093c4a3039901e625981f480d32c9c5bc89d1028a2dea02dc12700b609042a586950d2e01a400981570036166409e86030e7a06e404a855b0aca14843908078827b09042cc805b0d2a1a5c00990d1056a086c09e81d5059217da09ec5990a961b042fe80990371043e23b8318800b0014087413b800a05aa09ac00510290376340824080b71a8406e805b20c6006a02dc13b01ba016c093806920fe434c04091bf1ef60fe47cd8135041904ee034813b017a102206ec0dd00d202f42e985c908110376093813d01ba04fc1428fa0827f04f42d980dc827b016c09380a72141037609386a101ba147c0e085b904c229f407e40dd8d42016c0938069017a26cc2048157216206fc06e405b80b6055a063c4b3018d04ee2d9812700260cbc36e85f280b71a84093805b03fa07ec80e8f7323f21a0202dd1bf027616b42d983e700d23dec0938013203a02f41308319027a081c09a8a3d00b619ac85f8389078219d4855413d9f36086400d413b817a09aa09ac5b30abe26ca093c127203a0e3a093d01d0639037e06f82d301b5045e320811702b901a60348f7b235901a60038069032616ba076c62d017a12ca063c2c30466053c0cc8ddc817f12c420a404181da01040bc8bb313f63e141c187c902c64242054c0ab080e02a45f28a0d15ae2eb404286cf069602341fe8bbe815302ac20380a909ae284c5d980850db60d2c04683fd178502a60558ac90002070c27f409397ca283456b8bad0d9e0d5c0b180be80f701ec5f28ad709b22f2203dc4d501262f3a020c00102690076143825a800b031c002813b003a010405b8242808304fc063401d851e031a002c13b024e010403d84e709ca07dc0ba8005027a13743df87c30f3e1e040b9838d07c6049c64989f51941001606385010922049c054807b000a) (q (ReplayFast.packedGroup 6 0xce044816302ce022c5a485d302fe03a45f483df16f60d6406880b102862c6c38d80ef0eb62e3c17882d0800b2b640bf8045179600f45ed80b717aa101407c8a0f033a00ec00080ad0e021ec40198005173d011656c835f02fe000420283fb141e2f04046819d1fa20212016c0cf021200b2020c3e300a100fe81b81110b2642a201ecc0109a2047c09b8001030205240ce871d0e0602b401dc08d00730fec5e04033816e2f5487f8a8723f62f9a016c0a502a2046409d401b8036001c203801b007617b40048205009a0f9c01e85b308060124861800103a6175c0188039005a00cc0548dae8077006c01e84070bae002400381d302ae0f9c0258001006200ec01c401b87ce006c2f6800903da000401f83ad160500fe00485ef0bce03ac0ef81ab219900f601e800707fa00241f389c301d5006e2f6801a807b2ac400485ed040900ee0198da71b52091c6d840399d4a3abc1238ea2806700cc70485691d8500ce01982471dde384c227842c806706c476681051c0d00be1118d50804f083c17c817c804b0ddc3b8880101cd006e004820c802f035c035400f81f640a4022800e802301d40ad80b2801f1b3c1b0865d08fa01bc31d85332272155430987e10dd6000c39681210fa216fc09a400b813e03f404d83888013006c004800f0b6216ac00884070026002c0ab90d3042e005c2f785e71f021c840c882710c0e1c82008c0090bde16c42d585c9001e016c20380130016055c01291f9063200440fd821f005d00960049073001d004600891f8801f00242d9800b0012101c2f785e7001e08dc01283e7004e07ec85380090bce055c02484b3096206ec2d08470804f002c0078315004a0f9c00485e70bde08dc009815702ba16ac2d883e300920ff401d8281018e12cc4e181bb08520e5c2a985d7000206dc061400f804a0004007402588060022007c009080e0bac02040098016003c004813f081207ec858820102c2006a007c009027e0f8c204800b001e07f42a290b1007a16b412280199a6e006a007c009027e102400783e307ce002c01280330032017418a800108120fac0098491096612c4013847f1f5a116c03482a9007202ea013c4710076020c07180e1004d0066004813f0812003c012803300160c5400c891521a6005c261403380160c541f183e71fae1a8c04e804908fe12cc23880b50075009609f80b9004900a633e81330aed009631e813f0012006417585a31322009424880370dce043c12540258d1a009402785bd175a27ec0c78092804b2cfc0128b468033002409f8409001e0fac1f183e7005200643518a0500b6062c019403980721dec01f91a91d8a39f476180770b2201fa01fccef19d2089c670403980061ba401c83b50cc6338a01cced1108239fa019cebd19be3ad475b82ad235100660058207001204fc204800f005218f420780dc801f04fc00980a705c10026202800b0012059400985a3001e02f47e583fb0032189407a8319007e00cc23681268067044c0c5827280330fec007800d1f9602f436f800900e2152c13481590a2218bc30085a3022e044c56580910709003e170800987ce3f2c18c8009001e00cc05c8608801f0fec00c800f020e002c00485a30dbe02f42da80f3055e1a7403a81c521f6034c03381a3043900ce055858705f90066007800907f63e5c2b1881f0c1a0f8c81b400f801213e425780b9001e143c5be8b7316d2299c12b8b74801f13e4257800f00ea065c05e8530801f09bc0d78b728013002c1f1805f006600242818fcb0632003c00c80111f3605b481b904b0035003e16c91f9001e006a019c0330071017e1a08033858246fc2da81290ce219dc2ca800b0132085c00d40298b6a3f2c2d986e1028201741c384b102e2102407991bf07760082005c31d1f96002a007c59900e5002e0058087027e10241f1805105a6003c351909b0052012420e40298016000409f808707c6102400786a3213611d40288fd70b32004c2e9809505a60f9c293800703b600a40b480330a6e051c13f852f029e1dec3cf84131c1a33940f88ee280671244043813f0002102400583e300a2003c7eb85990026174c04a82d305d615e405a812c801f021c09f840900160f8c0288971001e0004259805f0962174486580de801f000409f80870a4e002c20483e300a20b4c0da82eb0b4601241c581e5001e00cc17f8ee88067000414185cf03c2384c3a085711695003e3f78578801704f4293819b00020bac2488579027e021c20490b100161adc1bf801b0b32434c69b8073034e00ca005c527027e021c0cd84092162404400d800b001d021e09e8087000e179c2f78527028a051c18d85b3046e2ac440b85d101aa170a0a2c0010bde179c2d98087063608dc55885d101be2c0a043c0070bce17bc2eb8527033604f424581d507ce00a418d831d09622934043860b084a0e5c0a283730b49051e0f4862a827b012418e40d38ed219dc05540938d321a32020c0ab0152024c02088091591012602e9073000201742d981410dc6179c11b83e307ce16c42f685d7231a078c105814708d6429c0f983970aa6030c0db9037082e0d1c02440c39d963bbc315816a80bb0f9c8c6814100721024009805d014f00ac1fa80d280bb05048c6803900b6000420486e10b6a004c0f180a7237e0e1c07983df02de05c428f80c3027a) (ReplayFast.packedGroup 5 0xf8c00280390206016c2d184c70ae2010c00b8d4300460fc45a5823f1fad00e600d85850002016c0048b1d007234ec6a28655139605ca026c009226a0102025c009040a448c004820500c6426a019c5d3014208d2009c027006604e2005c0130015011e0a0847a8043050401040458282012a015c1410055007e0a0801e80870504098403f8282010a01ec14105bd00ee00982b080730504292403380260b2a016c1411f35009e009828c804b05044d7401782822842008c1412185003e0a089af153a03a458c400d810200fc0db4005802e003c00680050446004200bc02517ce005c543402597ce00340028bcb1f962f8424f811a801f2f9c543800f002f0c2c5bd400f97ce00140068a8716b6016c5f48d51095e12cc7e78baf008a065c23a800517961854543800d002600041bb81890e4e450c012876d0ede15bc3538b8f1f7e1fdc24c8f9d020e25cc26681b517b60f6409583fb00aa2f0402b80c9011e03345a48097004e06f41d58007025d0036007800d15b2001454380ed002e2ebc0068ad9005a2dea00bc00500ca003e0068ad916f62a1c0078017175e00b6019802d17d100ce00486a0805b06240028bcb0002186c1a88ff300662f8200bc00f000a2f2c5bd8a8701ae003456c8141002e44b4861805b17d2186c0a08a0f030e00145e58be716b60c8467d8b8f00c20c5458d4017800a2f2c00b802c806700145e580011fb602f45ed8be9099a0402007c005001a047456c400d96f600145e58001026e0364006834f175e3f2c5f08a87096601d42508dac801b00145e58b7b01b204dc08a40058282283c002800f001a25b4000819d1a85003e007802d80b62fa2007cb7b001a2f84543800517b613241ad81dd17cd00362028a0f001a2b647e58baf04aa0fec5e0808d06ad003601d8be71f962ebc54381890002088c89f87750e0a00345b78038801b00045f38fcb175e2a1c1118189227e1dd40cb8361001a04341fd8bc1011a04ec08c8154801b0fec5438001125624a45f38fcb175e02f45f48223001a2f548f086b5031244fc3ba879d032e09541b080131782011c04681c7005a05ec07880f701962e3c1d789c312ea03040728b48801b062489f877110021ec43888777205201840074005801a00145f4400d807a00cc05b8bd51f9600340c58a8701f22ebc0008be70446095424e806f015e05ec3088771019e483c2384005807a00cc0028a86807b3f6c019c03b014610240198be900762f8403e80e915b100ce01e8baf203a00ec051840900662a1a022c35116f500f65f0800117ce165c543403b8282283a019cbe115b200040ce803306ea1c0c3e6878b17cd))) (q (ReplayFast.packedGroup 4 0x25c40cd83e30012001c000800b801e2c7a000c19b000202fc0a9847f01fe172c66e8ead02160092001c00500360d0448a80090006040c0198001001a002c01080130d6e00dc7ca8491000e07b41aa858a801700240bb8171001609340038078801b006c0818009040a005c13c800d009200ba006c01b0206002410280170006074c00083e70ba212c425980fd2196008435b8f950021000e1f3801b0002040c01983eb07c600347778d431db63b5c76580770a6a00d41d1877b00061ba41da8841064e33a47418589005a0862006c00507c6006c0818033001201ec0db800d085612d40d08019000e07b42e0401983a6007c00080310b4a13f41d0842d0ef6382c1ee8df4802f00cc002801b122a0132002c01b0b5a001403680c50d22158402380190041001600080048023088c06d40058036040c00880330012001410280170b5a16d402d85f9139600840bb8d371fda3f9c3b48ebd1d423b041318eba8023006c0818009000a081400b85ad0b6a426c2b591970076009c1fa81d50022048c0c181db04e900462d685b50012001410280170ad605341f3820d00b2002400883ad02d2016c08984711575005e2da801b001203d409286030206174c01583490039001601c801b0b0a000402d8009000a3abc6a2803d061200fa002c01b0002) (q (ReplayFast.packedGroup 2 0x1448a83f700a5000600180050036000400380490dce0024102801b23aa00dc00a804a800f00141f380030012000410281db000e0114284801b05c1001e004820d0003000c002801b0012040c00080471fae02742e98015008219247ce8037000e076c0f6802904a60dac7ef800a8003002420a80050006) (ReplayFast.packedGroup 0 0x48200040048fcf044614e2000c00500360cdc00180010036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21924 : (runProg 6 (evenMask 217) (s21924,get4 s21924 0) p21924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h22 h36 h70 h76 h82 h88 h90 h94 h100 h102 h104 h110 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21924 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1016,Z4854,Z1016,Z1016⟩,⟨(R u104 Z2066 104),(R Z5860 u124 124),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2946 113),(R (R Z7202 u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4118 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1235,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1235,Z1235⟩,⟨Z2219,(R (R Z6519 u94 94) u110 110),Z2219,Z2219⟩,⟨Z3175,(R Z7406 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z551 79),Z4466,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1405,(R Z5222 u90 90),Z1405,Z1405⟩,⟨(R u104 Z2497 104),(R (R Z6884 u70 70) u82 82),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3394,(R Z7587 u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z760 15),(R Z4746 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5568 u90 90),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R Z2696 u100 100),(R (R Z7039 u82 82) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1078 22),Z4888,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2130,(R Z6051 u70 70),Z2130,Z2130⟩,⟨Z2990,(R Z7226 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z346 79),Z4180,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1294,Z5070,Z1294,Z1294⟩,⟨Z2255,Z6667,Z2255,Z2255⟩,⟨(R (R Z3228 u94 94) u110 110),(R (R Z7501 u88 88) u94 94),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4568 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1452,Z5307,Z1452,Z1452⟩,⟨(R u113 Z2532 113),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,(R (R Z7701 u94 94) u110 110),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4765,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5671 u36 36) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2750,(R Z7082 u88 88),Z2750,Z2750⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4008,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1094 22),(R Z4917 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2147,(R Z6127 u94 94),Z2147,Z2147⟩,⟨(R u127 Z3056 127),(R Z7254 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4348,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1311,(R (R Z5117 u36 36) u100 100),Z1311,Z1311⟩,⟨(R Z2344 u110 110),(R Z6751 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3257 127),(R (R Z7521 u88 88) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z691,Z4652,Z691,Z691⟩,⟨(R u22 Z1505 22),Z5461,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2550 49),(R (R Z6954 u70 70) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3536,(R Z7765 u110 110),Z3536,Z3536⟩⟩,⟨⟨Z950,(R (R Z4803 u36 36) u100 100),Z950,Z950⟩,⟨(R Z1813 u100 100),(R (R Z5765 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2826 63),(R Z7114 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3745⟩⟩,⟨⟨⟨Z158,(R (R Z4068 u76 76) u90 90),Z158,Z158⟩,⟨(R Z1180 u88 88),(R Z4965 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2172,Z6246,Z2172,Z2172⟩,⟨Z3124,(R Z7290 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z492,(R Z4402 u90 90),Z492,Z492⟩,⟨Z1388,Z5168,Z1388,Z1388⟩,⟨(R Z2373 u38 38),(R Z6796 u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3294 127),(R (R Z7553 u88 88) u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4720,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5510 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z6989 u70 70) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3589,(R Z7845 u110 110),Z3589,Z3589⟩⟩,⟨⟨Z977,Z4831,Z977,Z977⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5783 u36 36) u100 100),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2883 u40 40),Z7166,(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1020 u82 82),(R (R Z4860 u36 36) u100 100),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5955 u70 70),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u113 Z2955 113),(R (R Z7206 u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,(R Z4136 u90 90),Z300,Z300⟩,⟨Z1261,(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),Z1261,Z1261⟩,⟨Z2237,(R Z6555 u110 110),Z2237,Z2237⟩,⟨Z3196,(R Z7412 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z567,Z4502,Z567,Z567⟩,⟨Z1409,(R (R Z5258 u36 36) u100 100),Z1409,Z1409⟩,⟨(R u49 Z2511 49),(R Z6896 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3412,Z7631,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z764 15),(R Z4750 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1657 u88 88),(R (R Z5598 u36 36) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2700,(R Z7043 u82 82),Z2700,Z2700⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3980,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1082 22),(R Z4896 u124 124),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2135,(R Z6063 u70 70),Z2135,Z2135⟩,⟨(R Z3012 u124 124),(R Z7236 u82 82),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z359,Z4188,Z359,Z359⟩,⟨Z1298,Z5089,Z1298,Z1298⟩,⟨Z2269,(R (R Z6714 u70 70) u82 82),Z2269,Z2269⟩,⟨(R u63 Z3239 63),(R Z7506 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4577 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1470,(R Z5423 u90 90),Z1470,Z1470⟩,⟨(R u113 Z2536 113),(R Z6920 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3464,(R Z7722 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4770 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1755 102),(R (R Z5711 u36 36) u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2781,(R Z7086 u88 88),Z2781,Z2781⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4032,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1129,(R Z4926 u76 76),Z1129,Z1129⟩,⟨Z2151,Z6147,Z2151,Z2151⟩,⟨(R u127 Z3063 127),(R Z7260 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4360,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R (R Z5138 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2351,(R Z6759 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3265 63),(R Z7526 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z695,(R Z4668 u124 124),Z695,Z695⟩,⟨(R u22 Z1509 22),(R (R Z5470 u36 36) u100 100),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2570 113),(R (R Z6958 u70 70) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3553,Z7782,Z3553,Z3553⟩⟩,⟨⟨Z964,Z4812,Z964,Z964⟩,⟨(R Z1892 u38 38),(R (R Z5770 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2841 127),(R Z7127 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3759⟩⟩,⟨⟨⟨Z173,(R (R (R Z4082 u36 36) u76 76) u100 100),Z173,Z173⟩,⟨(R u22 Z1185 22),(R (R Z4973 u76 76) u90 90),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2182,Z6302,Z2182,Z2182⟩,⟨(R u63 Z3128 63),(R (R Z7309 u88 88) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4412 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1393,Z5177,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6802 u88 88) u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R Z7558 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z737 15),(R Z4730 u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5532 u36 36) u90 90) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),(R Z7001 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3596⟩,⟨⟨Z982,(R Z4836 u124 124),Z982,Z982⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R Z5787 u36 36) u100 100),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u104 Z2891 104),(R (R Z7174 u82 82) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1025 22),(R (R (R Z4866 u36 36) u100 100) u124 124),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2105,Z5991,Z2105,Z2105⟩,⟨Z2965,(R (R (R Z7211 u82 82) u88 88) u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z328 79),Z4144,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1282 u90 90),(R Z5044 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2242,(R Z6587 u110 110),Z2242,Z2242⟩,⟨Z3201,(R Z7479 u110 110),Z3201,Z3201⟩⟩,⟨⟨Z588,Z4510,Z588,Z588⟩,⟨Z1413,(R (R Z5269 u36 36) u100 100),Z1413,Z1413⟩,⟨(R u49 Z2524 49),(R (R (R Z6903 u70 70) u82 82) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,Z7646,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z768 15),Z4755,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5615 u36 36) u100 100) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),(R Z7050 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3994 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1086 22),Z4900,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2139,(R Z6083 u70 70),Z2139,Z2139⟩,⟨(R Z3016 u90 90),(R (R Z7240 u82 82) u94 94),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z379 u40 40),Z4228,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1302,Z5098,Z1302,Z1302⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z6720 u70 70) u94 94),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3247 63),(R Z7510 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4586 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1494 u94 94),(R (R Z5433 u36 36) u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2542 49),(R (R Z6932 u70 70) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3489,Z7736,Z3489,Z3489⟩⟩,⟨⟨(R u22 Z882 22),Z4777,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R Z1786 u36 36),(R (R (R Z5715 u36 36) u100 100) u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u102 Z2791 102),(R Z7092 u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4042 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1153,(R Z4955 u76 76),Z1153,Z1153⟩,⟨Z2155,Z6163,Z2155,Z2155⟩,⟨Z3086,(R Z7278 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z471,(R Z4374 u90 90),Z471,Z471⟩,⟨Z1366,(R (R Z5149 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2358,(R Z6765 u88 88),Z2358,Z2358⟩,⟨(R u63 Z3269 63),(R Z7531 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4688 u124 124),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1513,(R Z5492 u124 124),Z1513,Z1513⟩,⟨(R Z2593 u82 82),(R Z6977 u70 70),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3563,(R Z7787 u110 110),Z3563,Z3563⟩⟩,⟨⟨Z969,(R (R (R Z4816 u36 36) u90 90) u100 100),Z969,Z969⟩,⟨Z1897,(R (R Z5774 u36 36) u100 100),Z1897,Z1897⟩,⟨(R u127 Z2850 127),(R Z7133 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4098 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1193 22),(R Z4980 u76 76),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R Z2187 u110 110),(R Z6384 u88 88),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3151 127),Z7340,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,(R (R Z4432 u36 36) u100 100),Z512,Z512⟩,⟨Z1397,Z5189,Z1397,Z1397⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6817,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,(R (R Z7562 u88 88) u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4737 u76 76) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1606,(R Z5541 u90 90),Z1606,Z1606⟩,⟨Z2665,(R Z7015 u70 70),Z2665,Z2665⟩,Z3616⟩,⟨⟨Z986,Z4844,Z986,Z986⟩,⟨(R Z2002 u40 40),Z5823,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2902 104),(R Z7185 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1072 u86 86),Z4884,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2112,(R Z6042 u70 70),Z2112,Z2112⟩,⟨Z2981,(R Z7215 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z340 79),Z4168,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1289,(R Z5059 u90 90),Z1289,Z1289⟩,⟨Z2248,(R Z6615 u110 110),Z2248,Z2248⟩,⟨(R Z3224 u110 110),(R Z7496 u88 88),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z618,(R (R Z4560 u36 36) u100 100),Z618,Z618⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5273 u36 36) u100 100),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2528 113),(R (R Z6908 u70 70) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,(R Z7678 u110 110),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z792 79),Z4760,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5650 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),(R Z7068 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4000,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1090 22),(R Z4906 u76 76),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2143,(R Z6095 u70 70),Z2143,Z2143⟩,⟨(R u63 Z3023 63),(R (R Z7246 u82 82) u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4330 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1306,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1306,Z1306⟩,⟨Z2304,Z6735,Z2304,Z2304⟩,⟨(R u127 Z3252 127),(R (R Z7517 u88 88) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z680,Z4632,Z680,Z680⟩,⟨Z1499,Z5442,Z1499,Z1499⟩,⟨(R u49 Z2546 49),(R (R Z6946 u70 70) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3498,Z7758,Z3498,Z3498⟩⟩,⟨⟨Z940,(R Z4782 u124 124),Z940,Z940⟩,⟨Z1791,(R (R Z5761 u36 36) u100 100),Z1791,Z1791⟩,⟨Z2806,Z7102,Z2806,Z2806⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4052 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1168,(R Z4961 u76 76),Z1168,Z1168⟩,⟨Z2165,(R Z6195 u82 82),Z2165,Z2165⟩,⟨Z3094,(R Z7285 u82 82),Z3094,Z3094⟩⟩,⟨⟨Z478,(R (R (R Z4382 u36 36) u90 90) u100 100),Z478,Z478⟩,⟨Z1375,(R (R Z5154 u36 36) u100 100),Z1375,Z1375⟩,⟨Z2367,(R Z6782 u94 94),Z2367,Z2367⟩,⟨(R u63 Z3273 63),(R Z7541 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),Z4706,(R (R (R Z723 u70 70) u94 94) u110 110),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨(R u22 Z1517 22),Z5505,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2610 49),(R (R Z6982 u70 70) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3574,(R Z7833 u110 110),Z3574,Z3574⟩⟩,⟨⟨Z973,(R Z4822 u90 90),Z973,Z973⟩,⟨(R u102 Z1905 102),(R (R Z5779 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2860,(R Z7159 u110 110),Z2860,Z2860⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4110 u76 76),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u22 Z1197 22),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2211,(R Z6399 u88 88),Z2211,Z2211⟩,⟨(R u127 Z3162 127),(R Z7399 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4456,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1401,Z5218,Z1401,Z1401⟩,⟨(R Z2476 u40 40),Z6875,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3352,(R Z7566 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1629,(R (R (R Z5547 u36 36) u90 90) u100 100),Z1629,Z1629⟩,⟨Z2680,(R Z7029 u70 70),Z2680,Z2680⟩,Z3620⟩,⟨⟨Z990,Z4848,Z990,Z990⟩,⟨Z2029,Z5832,Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R (R Z7191 u82 82) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4855,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5865,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u113 Z2947 113),(R (R Z7203 u82 82) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z244 u70 70),Z4130,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1236,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1236,Z1236⟩,⟨Z2223,Z6535,Z2223,Z2223⟩,⟨Z3177,(R (R Z7407 u88 88) u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),Z4470,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1406,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1406,Z1406⟩,⟨(R u104 Z2498 104),(R (R Z6887 u70 70) u88 88),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3395,Z7592,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z761 15),(R Z4747 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5569 u90 90),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z7040 u82 82),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3974 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1079 22),Z4890,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2131,(R Z6054 u70 70),Z2131,Z2131⟩,⟨Z2991,(R (R Z7227 u82 82) u94 94),Z2991,Z2991⟩⟩,⟨⟨Z353,(R Z4182 u124 124),Z353,Z353⟩,⟨Z1295,(R Z5071 u124 124),Z1295,Z1295⟩,⟨Z2258,(R Z6675 u110 110),Z2258,Z2258⟩,⟨(R (R Z3229 u94 94) u110 110),(R Z7502 u88 88),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨Z643,(R (R Z4572 u36 36) u100 100),Z643,Z643⟩,⟨Z1464,(R Z5418 u90 90),Z1464,Z1464⟩,⟨(R u113 Z2533 113),(R (R Z6914 u70 70) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,(R Z7706 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4766 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5694,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2753,(R Z7083 u88 88),Z2753,Z2753⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4010 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1095 22),(R Z4918 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2148,Z6131,Z2148,Z2148⟩,⟨(R u127 Z3057 127),(R Z7255 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4352,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1312,Z5124,Z1312,Z1312⟩,⟨(R Z2345 u110 110),(R Z6752 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3259 127),(R Z7522 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z692,Z4656,Z692,Z692⟩,⟨Z1506,(R Z5462 u124 124),Z1506,Z1506⟩,⟨(R u49 Z2551 49),(R (R (R Z6955 u70 70) u88 88) u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3538,Z7768,Z3538,Z3538⟩⟩,⟨⟨Z951,Z4809,Z951,Z951⟩,⟨(R Z1814 u100 100),(R (R Z5767 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2834 127),Z7117,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3746⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4072 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1181,(R (R Z4966 u76 76) u90 90),Z1181,Z1181⟩,⟨Z2176,Z6255,Z2176,Z2176⟩,⟨(R u63 Z3125 63),(R Z7291 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z503,(R Z4404 u90 90),Z503,Z503⟩,⟨Z1389,Z5173,Z1389,Z1389⟩,⟨(R Z2374 u38 38),(R Z6798 u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3299 127),(R Z7554 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4722 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5518 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z6990 u70 70) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3591,Z7847,Z3591,Z3591⟩⟩,⟨⟨Z979,Z4833,Z979,Z979⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2884 u40 40),(R Z7169 u110 110),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1021 u88 88),(R (R Z4861 u36 36) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2083,Z5959,Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R (R Z7207 u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4138,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1274,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1274,Z1274⟩,⟨Z2238,Z6559,Z2238,Z2238⟩,⟨Z3197,(R Z7423 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z569,Z4504,Z569,Z569⟩,⟨Z1410,Z5264,Z1410,Z1410⟩,⟨(R u49 Z2514 49),(R Z6899 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3420,(R Z7638 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z765 15),Z4751,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1659,Z5605,Z1659,Z1659⟩,⟨(R u49 Z2706 49),(R Z7045 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3982,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1083 22),Z4897,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2136,(R Z6067 u70 70),Z2136,Z2136⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7237 u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z365,Z4206,Z365,Z365⟩,⟨Z1299,(R (R Z5092 u36 36) u100 100),Z1299,Z1299⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6716 u70 70),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u63 Z3241 63),(R Z7507 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4579 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1471,(R Z5427 u90 90),Z1471,Z1471⟩,⟨(R u113 Z2537 113),(R (R Z6921 u70 70) u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3465,(R (R Z7723 u94 94) u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4772,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1757 102),(R (R Z5712 u36 36) u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u102 Z2782 102),(R Z7089 u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4034,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1130,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1130,Z1130⟩,⟨Z2152,Z6151,Z2152,Z2152⟩,⟨Z3079,(R Z7263 u82 82),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z449 65),(R Z4362 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1355,Z5141,Z1355,Z1355⟩,⟨Z2352,(R (R Z6760 u82 82) u110 110),Z2352,Z2352⟩,⟨(R u63 Z3266 63),(R (R Z7527 u88 88) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z696,Z4672,Z696,Z696⟩,⟨Z1510,(R (R (R Z5471 u36 36) u100 100) u124 124),Z1510,Z1510⟩,⟨(R u113 Z2572 113),(R (R Z6960 u70 70) u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3559,(R Z7783 u110 110),Z3559,Z3559⟩⟩,⟨⟨Z965,(R Z4813 u90 90),Z965,Z965⟩,⟨(R Z1893 u38 38),(R (R Z5771 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2846 127),Z7129,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3760⟩⟩,⟨⟨⟨Z179,(R (R (R Z4084 u36 36) u76 76) u100 100),Z179,Z179⟩,⟨(R u22 Z1186 22),(R (R Z4975 u76 76) u90 90),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R Z2183 u110 110),Z6319,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u63 Z3137 63),(R Z7315 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4418 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1394,Z5183,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6803 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R Z7559 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z741 15),(R Z4733 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5538 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R Z7007 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3613⟩,⟨⟨Z983,Z4837,Z983,Z983⟩,⟨Z1977,(R (R (R Z5788 u36 36) u100 100) u124 124),Z1977,Z1977⟩,⟨Z2896,(R Z7176 u82 82),Z2896,Z2896⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1063,(R (R Z4867 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2107,Z5999,Z2107,Z2107⟩,⟨Z2966,(R (R Z7212 u82 82) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z331 79),Z4146,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1285 u90 90),(R Z5051 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2243,Z6595,Z2243,Z2243⟩,⟨Z3203,(R Z7485 u110 110),Z3203,Z3203⟩⟩,⟨⟨Z589,(R (R Z4516 u36 36) u100 100),Z589,Z589⟩,⟨Z1414,(R (R Z5270 u36 36) u100 100),Z1414,Z1414⟩,⟨(R u113 Z2525 113),(R (R Z6905 u70 70) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,Z7647,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z786 79),Z4756,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5616 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),(R Z7051 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3995 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1087 22),(R Z4901 u124 124),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2140,(R Z6084 u70 70),Z2140,Z2140⟩,⟨(R (R Z3017 u90 90) u124 124),(R (R Z7243 u82 82) u94 94),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4314 u90 90),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1303,Z5099,Z1303,Z1303⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z6721 u70 70),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3248 127),(R Z7511 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4588 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1495 u94 94),Z5439,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2543 49),(R Z6934 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3493,Z7743,Z3493,Z3493⟩⟩,⟨⟨Z888,Z4779,Z888,Z888⟩,⟨(R Z1787 u36 36),(R (R Z5716 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u102 Z2793 102),(R Z7093 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4044 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1154,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1154,Z1154⟩,⟨Z2156,(R (R Z6178 u82 82) u88 88),Z2156,Z2156⟩,⟨Z3087,(R Z7281 u82 82),Z3087,Z3087⟩⟩,⟨⟨Z472,(R Z4376 u90 90),Z472,Z472⟩,⟨Z1369,(R (R Z5150 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2360,Z6767,Z2360,Z2360⟩,⟨(R u63 Z3270 63),(R Z7533 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4696,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u22 Z1514 22),Z5495,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2594,(R (R Z6978 u70 70) u110 110),Z2594,Z2594⟩,⟨Z3564,Z7789,Z3564,Z3564⟩⟩,⟨⟨Z970,(R Z4818 u90 90),Z970,Z970⟩,⟨(R u102 Z1899 102),(R (R Z5775 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2852 127),Z7136,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4100 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1194 22),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R Z2188 u110 110),(R (R Z6387 u88 88) u110 110),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u127 Z3152 127),Z7357,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4440,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1398,(R Z5208 u90 90),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6826,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,(R (R Z7563 u88 88) u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z745 79),(R Z4738 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1617,(R (R (R Z5544 u36 36) u90 90) u100 100),Z1617,Z1617⟩,⟨(R Z2668 u36 36),(R Z7022 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3617⟩,⟨⟨Z987,Z4845,Z987,Z987⟩,⟨(R u104 Z2004 104),Z5824,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2907 u88 88),(R Z7186 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1074 u86 86),Z4885,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2115,(R Z6043 u70 70),Z2115,Z2115⟩,⟨Z2984,(R (R Z7216 u82 82) u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z341 79),Z4172,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1290,Z5062,Z1290,Z1290⟩,⟨Z2249,Z6619,Z2249,Z2249⟩,⟨(R Z3225 u94 94),(R (R Z7497 u88 88) u110 110),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4561 u36 36) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z5274 u36 36) u100 100),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2529 113),(R (R Z6909 u70 70) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3454,Z7686,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z793 79),Z4761,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5653 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),(R Z7071 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4002,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1091 22),(R Z4908 u76 76),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2144,(R Z6103 u82 82),Z2144,Z2144⟩,⟨(R u63 Z3024 63),(R (R Z7247 u82 82) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4332 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,(R Z5108 u90 90),Z1307,Z1307⟩,⟨Z2318,Z6747,Z2318,Z2318⟩,⟨(R u127 Z3253 127),(R (R (R Z7518 u88 88) u94 94) u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,Z4636,Z688,Z688⟩,⟨Z1501,Z5450,Z1501,Z1501⟩,⟨(R u49 Z2547 49),(R (R Z6947 u70 70) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3505,(R Z7759 u110 110),Z3505,Z3505⟩⟩,⟨⟨Z941,Z4783,Z941,Z941⟩,⟨Z1808,(R (R Z5762 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u63 Z2814 63),Z7104,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3735⟩⟩,⟨⟨⟨Z139,(R Z4062 u76 76),Z139,Z139⟩,⟨(R Z1176 u88 88),(R Z4962 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2166,(R Z6203 u82 82),Z2166,Z2166⟩,⟨Z3095,(R Z7286 u82 82),Z3095,Z3095⟩⟩,⟨⟨Z481,(R (R (R Z4384 u36 36) u90 90) u100 100),Z481,Z481⟩,⟨Z1376,(R (R (R Z5155 u36 36) u100 100) u124 124),Z1376,Z1376⟩,⟨(R Z2369 u38 38),(R Z6793 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3274 63),(R (R Z7542 u88 88) u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4712,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u22 Z1518 22),(R Z5506 u124 124),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2621 113),(R (R Z6983 u70 70) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3575,Z7836,Z3575,Z3575⟩⟩,⟨⟨Z974,(R Z4823 u90 90),Z974,Z974⟩,⟨(R u102 Z1906 102),(R (R Z5780 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2866,Z7162,Z2866,Z2866⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4112 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1198 22),(R Z5008 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2212,Z6463,Z2212,Z2212⟩,⟨(R u127 Z3163 127),(R (R Z7400 u88 88) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4458,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1402,Z5219,Z1402,Z1402⟩,⟨Z2477,Z6877,Z2477,Z2477⟩,⟨Z3357,(R Z7567 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z751 79),(R Z4743 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1630,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1630,Z1630⟩,⟨Z2686,(R (R Z7032 u70 70) u110 110),Z2686,Z2686⟩,Z3632⟩,⟨⟨Z1004,(R (R Z4849 u36 36) u100 100),Z1004,Z1004⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5853,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u49 Z2932 49),(R Z7197 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3863,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4856,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5869 u124 124),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u113 Z2952 113),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u22 Z261 22),Z4132,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1259,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1259,Z1259⟩,⟨Z2224,Z6539,Z2224,Z2224⟩,⟨Z3194,(R Z7408 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4476 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1407,(R (R Z5237 u36 36) u100 100),Z1407,Z1407⟩,⟨(R Z2503 u110 110),(R Z6889 u70 70),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3397,Z7626,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z762 15),(R Z4748 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1655 u94 94),(R Z5573 u90 90),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z7041 u82 82),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3976 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1080 22),(R Z4892 u124 124),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2133,(R (R Z6058 u70 70) u94 94),Z2133,Z2133⟩,⟨Z2997,(R Z7233 u82 82),Z2997,Z2997⟩⟩,⟨⟨Z354,(R Z4184 u124 124),Z354,Z354⟩,⟨Z1296,Z5072,Z1296,Z1296⟩,⟨Z2261,(R Z6691 u110 110),Z2261,Z2261⟩,⟨(R u63 Z3233 63),(R Z7503 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4574 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1466,(R Z5420 u90 90),Z1466,Z1466⟩,⟨(R u113 Z2534 113),(R (R Z6915 u70 70) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,(R Z7707 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4767,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1736 u36 36),Z5702,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u22 Z2762 22),(R (R Z7084 u88 88) u94 94),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4012 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1096 22),(R (R Z4919 u76 76) u124 124),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2149,Z6135,Z2149,Z2149⟩,⟨(R u127 Z3061 127),(R Z7256 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4354,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1314,(R Z5125 u124 124),Z1314,Z1314⟩,⟨Z2347,(R (R Z6753 u82 82) u94 94),Z2347,Z2347⟩,⟨(R u127 Z3261 127),(R Z7523 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z693,Z4660,Z693,Z693⟩,⟨Z1507,(R (R Z5466 u36 36) u100 100),Z1507,Z1507⟩,⟨(R u113 Z2568 113),(R (R Z6956 u70 70) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3540,Z7770,Z3540,Z3540⟩⟩,⟨⟨Z952,Z4810,Z952,Z952⟩,⟨(R Z1815 u100 100),(R (R Z5768 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2837 127),(R Z7118 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3756⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4076 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u22 Z1183 22),(R (R Z4968 u76 76) u90 90),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2177,(R Z6294 u88 88),Z2177,Z2177⟩,⟨(R u63 Z3126 63),(R Z7292 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4408 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1390,Z5174,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6800 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3300 127),(R Z7556 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4724 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5519 u90 90) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z6991 u70 70) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3593⟩,⟨⟨Z980,Z4834,Z980,Z980⟩,⟨(R u102 Z1956 102),(R (R Z5785 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2886,Z7171,Z2886,Z2886⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4864 u36 36) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2084,(R Z5973 u88 88),Z2084,Z2084⟩,⟨(R u113 Z2958 113),(R (R Z7209 u82 82) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4140,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1277,(R Z5031 u76 76),Z1277,Z1277⟩,⟨Z2240,Z6563,Z2240,Z2240⟩,⟨Z3199,(R Z7442 u94 94),Z3199,Z3199⟩⟩,⟨⟨Z574,(R Z4506 u124 124),Z574,Z574⟩,⟨Z1411,Z5265,Z1411,Z1411⟩,⟨(R u49 Z2515 49),(R (R Z6901 u70 70) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3432,(R (R Z7639 u94 94) u110 110),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z766 15),Z4753,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5606 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2712 49),(R Z7048 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3984,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1084 22),Z4898,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2137,(R Z6071 u70 70),Z2137,Z2137⟩,⟨(R (R Z3014 u90 90) u124 124),(R (R Z7238 u82 82) u94 94),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4214 u36 36) u100 100),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1300,Z5094,Z1300,Z1300⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z6717 u70 70) u88 88),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u63 Z3244 63),(R (R Z7508 u88 88) u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4580 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1490,(R Z5428 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2538 113),(R Z6924 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,(R Z7726 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u22 Z875 22),Z4773,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R Z1762 u100 100),(R (R Z5713 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u102 Z2787 102),(R Z7090 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1135,(R (R Z4952 u76 76) u90 90),Z1135,Z1135⟩,⟨Z2153,(R Z6155 u110 110),Z2153,Z2153⟩,⟨Z3080,(R Z7267 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z452 65),(R Z4364 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1363,Z5144,Z1363,Z1363⟩,⟨Z2354,(R Z6761 u82 82),Z2354,Z2354⟩,⟨(R u63 Z3267 63),(R Z7528 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z697,Z4676,Z697,Z697⟩,⟨(R u22 Z1511 22),(R (R Z5472 u36 36) u100 100),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2573 113),(R (R Z6971 u70 70) u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3560,Z7785,Z3560,Z3560⟩⟩,⟨⟨Z966,(R Z4814 u90 90),Z966,Z966⟩,⟨(R Z1894 u38 38),(R (R (R Z5772 u36 36) u100 100) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2847 127),Z7131,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4092 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1191,(R (R Z4976 u76 76) u90 90),Z1191,Z1191⟩,⟨(R Z2184 u110 110),(R (R Z6359 u88 88) u94 94),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u63 Z3139 63),(R Z7317 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4422,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1395,Z5186,Z1395,Z1395⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6804 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3321,(R Z7560 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z742 79),(R Z4734 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5539 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,(R Z7010 u70 70),Z2645,Z2645⟩,Z3614⟩,⟨⟨Z984,(R (R Z4839 u36 36) u100 100),Z984,Z984⟩,⟨Z1989,Z5818,Z1989,Z1989⟩,⟨(R u104 Z2897 104),(R (R Z7177 u82 82) u94 94),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1070 u86 86),Z4878,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2108,(R Z6031 u70 70),Z2108,Z2108⟩,⟨Z2977,(R (R Z7213 u82 82) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4152 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1286 u90 90),(R (R Z5054 u76 76) u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2245,Z6607,Z2245,Z2245⟩,⟨Z3208,(R Z7489 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z590,(R Z4548 u124 124),Z590,Z590⟩,⟨Z1425,(R (R Z5271 u36 36) u100 100),Z1425,Z1425⟩,⟨(R u113 Z2526 113),(R (R (R Z6906 u70 70) u82 82) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3445,Z7662,Z3445,Z3445⟩⟩,⟨⟨(R u79 Z787 79),Z4757,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5627,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),(R Z7052 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3996 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1088 22),Z4902,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2141,(R (R Z6087 u70 70) u110 110),Z2141,Z2141⟩,⟨Z3018,(R (R (R Z7244 u82 82) u94 94) u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u104 Z397 104),(R Z4316 u90 90),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1304,(R Z5100 u124 124),Z1304,Z1304⟩,⟨Z2295,(R Z6731 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3249 127),(R (R Z7512 u88 88) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4624,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1496 u94 94),Z5440,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2544 49),(R (R Z6935 u70 70) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3495,Z7754,Z3495,Z3495⟩⟩,⟨⟨Z917,Z4780,Z917,Z917⟩,⟨(R Z1788 u36 36),Z5727,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u102 Z2796 102),(R Z7094 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1155,(R Z4958 u76 76),Z1155,Z1155⟩,⟨Z2162,(R (R Z6179 u82 82) u88 88),Z2162,Z2162⟩,⟨Z3091,(R (R Z7283 u82 82) u110 110),Z3091,Z3091⟩⟩,⟨⟨Z473,(R Z4378 u90 90),Z473,Z473⟩,⟨Z1370,(R (R Z5152 u36 36) u100 100),Z1370,Z1370⟩,⟨Z2361,Z6776,Z2361,Z2361⟩,⟨(R u63 Z3271 63),(R Z7534 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),Z4698,(R (R (R Z721 u70 70) u94 94) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨(R u22 Z1515 22),Z5503,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2597 49),(R Z6979 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3566,(R Z7804 u110 110),Z3566,Z3566⟩⟩,⟨⟨Z971,(R Z4819 u90 90),Z971,Z971⟩,⟨(R u102 Z1900 102),(R (R Z5776 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2855,Z7147,Z2855,Z2855⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4104 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1195 22),(R Z4988 u76 76),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2189,(R Z6394 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3153 127),Z7395,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4444,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1399,Z5211,Z1399,Z1399⟩,⟨Z2454,(R (R Z6835 u94 94) u110 110),Z2454,Z2454⟩,⟨Z3328,(R Z7564 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z747 79),(R Z4739 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1627,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1627,Z1627⟩,⟨(R Z2670 u36 36),(R Z7025 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3618⟩,⟨⟨Z988,Z4846,Z988,Z988⟩,⟨(R u104 Z2009 104),Z5828,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2912,(R (R Z7188 u82 82) u88 88),Z2912,Z2912⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1075,Z4886,Z1075,Z1075⟩,⟨Z2116,(R (R Z6046 u70 70) u88 88),Z2116,Z2116⟩,⟨Z2986,(R Z7222 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z343 79),Z4176,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1292,(R (R Z5063 u36 36) u100 100),Z1292,Z1292⟩,⟨Z2252,Z6623,Z2252,Z2252⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z7498 u88 88),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4563 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z5275 u36 36) u100 100) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2530 113),(R (R Z6911 u70 70) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3455,(R Z7692 u94 94),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z794 79),Z4763,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1712,(R (R Z5665 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2744 113),Z7072,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4004,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1092 22),(R Z4910 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2145,Z6107,Z2145,Z2145⟩,⟨(R u63 Z3025 63),(R Z7251 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4340,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1308,(R Z5111 u90 90),Z1308,Z1308⟩,⟨(R Z2342 u110 110),(R Z6748 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3254 127),(R (R Z7519 u88 88) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,Z4640,Z689,Z689⟩,⟨(R u22 Z1502 22),Z5451,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2548 49),(R (R (R Z6948 u70 70) u88 88) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3506,Z7760,Z3506,Z3506⟩⟩,⟨⟨Z948,(R Z4799 u90 90),Z948,Z948⟩,⟨Z1809,(R (R Z5763 u36 36) u100 100),Z1809,Z1809⟩,⟨(R u63 Z2815 63),Z7106,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3739⟩⟩,⟨⟨⟨Z141,(R Z4064 u76 76),Z141,Z141⟩,⟨(R Z1177 u88 88),(R Z4963 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2170,(R Z6216 u82 82),Z2170,Z2170⟩,⟨Z3096,(R (R Z7287 u82 82) u110 110),Z3096,Z3096⟩⟩,⟨⟨Z483,(R Z4396 u90 90),Z483,Z483⟩,⟨Z1381,(R (R Z5156 u36 36) u100 100),Z1381,Z1381⟩,⟨(R Z2370 u38 38),(R Z6794 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3292 127),(R Z7543 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4716 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1519,Z5507,Z1519,Z1519⟩,⟨(R u113 Z2622 113),(R (R Z6987 u70 70) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3578,(R Z7839 u110 110),Z3578,Z3578⟩⟩,⟨⟨Z975,(R Z4825 u90 90),Z975,Z975⟩,⟨Z1911,(R (R (R Z5781 u36 36) u100 100) u124 124),Z1911,Z1911⟩,⟨Z2870,(R Z7163 u110 110),Z2870,Z2870⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4114 u76 76) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,(R (R Z5010 u76 76) u124 124),Z1201,Z1201⟩,⟨Z2214,(R Z6495 u94 94),Z2214,Z2214⟩,⟨(R u127 Z3164 127),(R Z7401 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4460,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1403,(R Z5220 u124 124),Z1403,Z1403⟩,⟨(R Z2478 u40 40),(R Z6878 u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3380,Z7577,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z757 79),(R Z4744 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1631,(R (R (R (R Z5549 u36 36) u90 90) u100 100) u124 124),Z1631,Z1631⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z7034 u70 70),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3633⟩,⟨⟨Z1005,Z4852,Z1005,Z1005⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5857,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2940 113),(R Z7199 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4857 u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5870,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2953 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4134 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1260,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1260,Z1260⟩,⟨Z2236,Z6547,Z2236,Z2236⟩,⟨Z3195,(R Z7409 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z557 79),Z4500,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1408,(R (R Z5248 u36 36) u100 100),Z1408,Z1408⟩,⟨(R u49 Z2510 49),(R (R Z6890 u70 70) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3399,(R Z7629 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4749 u76 76) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5581 u90 90),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z7042 u82 82) u94 94),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3978,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1081 22),Z4894,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2134,(R (R Z6059 u70 70) u94 94),Z2134,Z2134⟩,⟨Z3008,(R Z7235 u82 82),Z3008,Z3008⟩⟩,⟨⟨Z356,Z4186,Z356,Z356⟩,⟨Z1297,(R Z5088 u90 90),Z1297,Z1297⟩,⟨(R Z2263 u36 36),(R Z6695 u110 110),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u63 Z3237 63),(R Z7504 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4576 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1469,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1469,Z1469⟩,⟨(R u113 Z2535 113),(R (R Z6916 u70 70) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3463,(R Z7718 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4769,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1737 u38 38),(R (R Z5710 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u22 Z2768 22),(R Z7085 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4024,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1101 22),(R (R Z4923 u76 76) u90 90),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2150,Z6139,Z2150,Z2150⟩,⟨(R u127 Z3062 127),(R Z7259 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4356,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,(R (R Z5128 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2349,(R Z6754 u82 82),Z2349,Z2349⟩,⟨(R u127 Z3263 127),(R Z7525 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z694,Z4664,Z694,Z694⟩,⟨(R u22 Z1508 22),(R (R Z5469 u36 36) u100 100),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2569 113),(R (R Z6957 u70 70) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3542,Z7771,Z3542,Z3542⟩⟩,⟨⟨Z961,(R Z4811 u124 124),Z961,Z961⟩,⟨Z1871,(R (R Z5769 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R Z7123 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3758⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4080 u76 76),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u22 Z1184 22),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2178,(R Z6295 u88 88),Z2178,Z2178⟩,⟨(R u63 Z3127 63),(R Z7308 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4410 u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1392,Z5175,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6801 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3316 u124 124),(R (R Z7557 u88 88) u110 110),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u15 Z735 15),Z4726,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6996 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3595⟩,⟨⟨Z981,Z4835,Z981,Z981⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u104 Z2888 104),(R Z7173 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z4865 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2104,(R Z5975 u88 88),Z2104,Z2104⟩,⟨Z2961,(R (R Z7210 u82 82) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),Z4142,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1280,(R Z5032 u76 76),Z1280,Z1280⟩,⟨Z2241,Z6571,Z2241,Z2241⟩,⟨Z3200,(R Z7443 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z586,(R Z4508 u124 124),Z586,Z586⟩,⟨Z1412,Z5267,Z1412,Z1412⟩,⟨(R u49 Z2518 49),(R (R Z6902 u70 70) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3433,(R Z7642 u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z767 15),(R Z4754 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5614 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2717 49),(R (R Z7049 u82 82) u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3993 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1085 22),(R Z4899 u124 124),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2138,(R Z6079 u70 70),Z2138,Z2138⟩,⟨(R (R Z3015 u90 90) u124 124),(R (R Z7239 u82 82) u94 94),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4216 u36 36) u100 100),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1301,Z5095,Z1301,Z1301⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z6719 u70 70),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3245 63),(R Z7509 u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1491,(R Z5430 u90 90),Z1491,Z1491⟩,⟨(R u113 Z2540 113),(R Z6929 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,(R (R Z7727 u94 94) u110 110),Z3488,Z3488⟩⟩,⟨⟨(R u22 Z881 22),(R (R Z4774 u36 36) u100 100),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1765,(R (R Z5714 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2790,(R (R Z7091 u88 88) u110 110),Z2790,Z2790⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4038,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1141,(R Z4954 u76 76),Z1141,Z1141⟩,⟨Z2154,Z6159,Z2154,Z2154⟩,⟨Z3085,(R Z7270 u82 82),Z3085,Z3085⟩⟩,⟨⟨Z459,(R Z4372 u90 90),Z459,Z459⟩,⟨Z1364,Z5145,Z1364,Z1364⟩,⟨Z2355,(R Z6763 u82 82),Z2355,Z2355⟩,⟨(R u63 Z3268 63),(R Z7530 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4680,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1512,Z5484,Z1512,Z1512⟩,⟨(R u113 Z2575 113),(R Z6972 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3561,Z7786,Z3561,Z3561⟩⟩,⟨⟨Z967,(R Z4815 u90 90),Z967,Z967⟩,⟨(R Z1896 u38 38),(R (R Z5773 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2849 127),Z7132,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3762⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4096 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1192,(R (R (R Z4977 u76 76) u90 90) u124 124),Z1192,Z1192⟩,⟨(R Z2185 u110 110),(R Z6363 u88 88),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u63 Z3140 63),(R Z7332 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4428,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1396,Z5187,Z1396,Z1396⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6805 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,(R (R Z7561 u88 88) u110 110),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z743 79),(R Z4736 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5540 u90 90) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,(R Z7011 u70 70),Z2647,Z2647⟩,Z3615⟩,⟨⟨Z985,Z4842,Z985,Z985⟩,⟨(R Z2001 u40 40),Z5819,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2899 104),(R Z7183 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1071 u86 86),Z4879,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2110,(R (R Z6035 u70 70) u82 82),Z2110,Z2110⟩,⟨Z2978,(R (R Z7214 u82 82) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z335 79),Z4164,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1287,Z5058,Z1287,Z1287⟩,⟨Z2246,Z6611,Z2246,Z2246⟩,⟨Z3214,(R (R Z7490 u88 88) u94 94),Z3214,Z3214⟩⟩,⟨⟨Z591,Z4550,Z591,Z591⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5272 u36 36) u100 100),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2527 113),(R (R Z6907 u70 70) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,Z7673,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4758 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5647,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),(R Z7057 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3998,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1089 22),(R Z4903 u124 124),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2142,(R Z6091 u70 70),Z2142,Z2142⟩,⟨(R u63 Z3019 63),(R (R Z7245 u82 82) u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4320,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1305,(R Z5104 u90 90),Z1305,Z1305⟩,⟨Z2300,(R Z6734 u88 88),Z2300,Z2300⟩,⟨(R u127 Z3250 127),(R (R Z7513 u88 88) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z671,Z4628,Z671,Z671⟩,⟨(R Z1497 u94 94),(R Z5441 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2545 49),(R Z6944 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3496,(R Z7755 u110 110),Z3496,Z3496⟩⟩,⟨⟨Z935,Z4781,Z935,Z935⟩,⟨(R Z1789 u36 36),Z5735,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2801 u86 86),(R Z7096 u94 94),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R Z4959 u76 76),Z1167,Z1167⟩,⟨Z2164,(R Z6186 u82 82),Z2164,Z2164⟩,⟨Z3093,(R Z7284 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z475,(R Z4380 u90 90),Z475,Z475⟩,⟨Z1371,(R (R Z5153 u36 36) u100 100),Z1371,Z1371⟩,⟨Z2364,(R Z6779 u88 88),Z2364,Z2364⟩,⟨(R u63 Z3272 63),(R (R Z7535 u88 88) u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),(R Z4704 u124 124),(R (R (R Z722 u70 70) u94 94) u110 110),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨Z1516,(R Z5504 u124 124),Z1516,Z1516⟩,⟨(R u49 Z2598 49),(R Z6980 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3572,Z7807,Z3572,Z3572⟩⟩,⟨⟨Z972,(R Z4821 u90 90),Z972,Z972⟩,⟨(R u102 Z1901 102),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2859,Z7158,Z2859,Z2859⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4108 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1196 22),(R (R Z4989 u76 76) u124 124),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2191,(R Z6395 u88 88),Z2191,Z2191⟩,⟨(R u127 Z3154 127),(R Z7398 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4452,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1400,(R (R Z5212 u36 36) u100 100),Z1400,Z1400⟩,⟨(R Z2475 u40 40),Z6845,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3351,(R Z7565 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z748 79),(R Z4740 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1628,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1628,Z1628⟩,⟨(R Z2671 u36 36),(R (R Z7027 u70 70) u110 110),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3619⟩,⟨⟨Z989,(R Z4847 u124 124),Z989,Z989⟩,⟨(R u104 Z2010 104),Z5829,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2920 49),(R Z7190 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1077 22),(R Z4887 u124 124),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2121,(R (R Z6047 u70 70) u88 88),Z2121,Z2121⟩,⟨Z2989,(R Z7224 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z344 79),Z4178,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1293,Z5066,Z1293,Z1293⟩,⟨Z2254,(R Z6659 u110 110),Z2254,Z2254⟩,⟨(R (R Z3227 u94 94) u110 110),(R Z7500 u88 88),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4564 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1447,(R (R Z5276 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u113 Z2531 113),(R (R Z6912 u70 70) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,(R Z7696 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R Z810 u76 76),Z4764,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5669 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2745 113),Z7074,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1093 22),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2146,(R Z6115 u88 88),Z2146,Z2146⟩,⟨(R u63 Z3037 63),(R Z7252 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4344,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1310,(R Z5112 u90 90),Z1310,Z1310⟩,⟨(R Z2343 u110 110),(R (R Z6750 u82 82) u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3256 127),(R (R Z7520 u88 88) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z690,(R Z4644 u124 124),Z690,Z690⟩,⟨Z1504,(R (R Z5454 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u49 Z2549 49),(R (R Z6949 u70 70) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3530,Z7762,Z3530,Z3530⟩⟩,⟨⟨Z949,Z4802,Z949,Z949⟩,⟨(R Z1812 u100 100),(R (R Z5764 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2820 63),(R Z7107 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3742⟩⟩,⟨⟨⟨Z146,(R (R Z4066 u76 76) u90 90),Z146,Z146⟩,⟨(R Z1179 u88 88),(R (R Z4964 u76 76) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2171,(R Z6227 u82 82),Z2171,Z2171⟩,⟨Z3097,(R (R Z7288 u82 82) u110 110),Z3097,Z3097⟩⟩,⟨⟨Z484,(R Z4400 u90 90),Z484,Z484⟩,⟨Z1382,Z5165,Z1382,Z1382⟩,⟨(R Z2372 u38 38),(R (R Z6795 u88 88) u94 94),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3293 127),(R Z7552 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4718,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u22 Z1520 22),(R Z5508 u124 124),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2623 113),(R (R (R Z6988 u70 70) u94 94) u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3579,(R Z7844 u110 110),Z3579,Z3579⟩⟩,⟨⟨Z976,(R (R Z4828 u36 36) u100 100),Z976,Z976⟩,⟨Z1923,(R (R Z5782 u36 36) u100 100),Z1923,Z1923⟩,⟨(R Z2880 u40 40),Z7164,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4116 u76 76) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1202,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1202,Z1202⟩,⟨Z2217,(R Z6503 u94 94),Z2217,Z2217⟩,⟨(R u127 Z3166 127),(R Z7402 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4464 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1404,Z5221,Z1404,Z1404⟩,⟨(R Z2479 u40 40),Z6882,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3392,(R Z7583 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z759 15),(R Z4745 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1651,(R (R (R Z5550 u36 36) u90 90) u100 100),Z1651,Z1651⟩,⟨(R Z2695 u124 124),(R Z7036 u70 70),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3635⟩,⟨⟨Z1006,Z4853,Z1006,Z1006⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5859,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2943 113),(R Z7200 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21924 ok21924)
