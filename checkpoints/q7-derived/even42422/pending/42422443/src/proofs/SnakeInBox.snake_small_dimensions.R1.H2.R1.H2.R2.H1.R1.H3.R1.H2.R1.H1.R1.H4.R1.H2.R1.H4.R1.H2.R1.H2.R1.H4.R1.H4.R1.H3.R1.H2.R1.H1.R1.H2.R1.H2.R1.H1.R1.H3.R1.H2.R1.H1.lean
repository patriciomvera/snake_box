import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s31868 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244301) (lf 90117) (lf 90117)) (node (lf 10773348921001831055364) (lf 9297915703657241051164) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 136354475212896) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 9002758786880050085908) (lf 15638257831) (lf 15638257831))) (node (node (lf 11342520453) (lf 3473729) (lf 11342520453) (lf 11342520453)) (node (lf 12550758539) (lf 9297996775047603634216) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412361) (lf 111063492804644) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 13959299108) (lf 16040911055) (lf 16040911055))) (node (node (lf 1243039678052057092) (lf 3178857) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 134153036513428) (lf 113261375242286) (lf 134153036513428) (lf 134153036513428)) (node (lf 1098999269653364884) (lf 111063493083210) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986798647) (lf 13288128560) (lf 7986798647) (lf 7986798647))) (node (node (lf 85837127663781805736230924) (lf 1080959575597277230) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227823600260169882) (lf 1116998268757803072) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 945830694041813000) (lf 1827035) (lf 1827035)) (node (lf 139105067049149) (lf 134153572876356) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1204363) (lf 3490077) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 102265050841116) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 860280996443275272) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803303) (lf 9002902902068126203924) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1155085) (lf 3490121) (lf 1155085) (lf 1155085)) (node (lf 91276186993368266130636814) (lf 116559507521576) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1728595) (lf 105015708942384) (lf 1728595) (lf 1728595)) (node (lf 1153054011731804368) (lf 11140464678) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14295474325) (lf 3309941) (lf 14295474325) (lf 14295474325)) (node (lf 135801968418983) (lf 9298167915131978907694) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 16376127604) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515496) (lf 14764703792) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 121508719730829) (lf 12886237248) (lf 121508719730829) (lf 121508719730829)) (node (lf 2072765) (lf 9150539929242110165056) (lf 2072765) (lf 2072765)) (node (lf 1153045214564843680) (lf 9002893888271801679880) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1007711) (lf 120959835799626) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630814725) (lf 3375401) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 1008892084880998428) (lf 31338833174537) (lf 31338833174537)) (node (lf 58829979607051) (lf 860268902083624972) (lf 58829979607051) (lf 58829979607051)) (node (lf 7315742795) (lf 990883183660941348) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706439) (lf 3277139) (lf 13892706439) (lf 13892706439)) (node (lf 4362477609) (lf 7084369475098456277038) (lf 4362477609) (lf 4362477609)) (node (lf 120410953375891) (lf 105015306715186) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 9002956955159259398182) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416376969) (lf 3539325) (lf 12416376969) (lf 12416376969)) (node (lf 16711622839) (lf 123157516910646) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 6789068426640514777096) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410180968632) (lf 7674728341350577111096) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1564833) (lf 1597512) (lf 1564833) (lf 1564833)) (node (lf 96716463925156082222497824) (lf 15033172040) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990887) (lf 6936642381429482881036) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 16375513196) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134560903) (lf 3277107) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160359) (lf 783718698971414568) (lf 128105521160359) (lf 128105521160359)) (node (lf 100949364644900102929432590) (lf 81370236092436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639378441399517284) (lf 882806686598234148) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 3422724115) (lf 3244381) (lf 3422724115) (lf 3422724115)) (node (lf 16308986035) (lf 9150422825756193669166) (lf 16308986035) (lf 16308986035)) (node (lf 64327672045589) (lf 13154902084) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664576213) (lf 882806686598234160) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537361547) (lf 13087604776) (lf 10537361547) (lf 10537361547)) (node (lf 32439015923739) (lf 1116994970222919738) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766813) (lf 936823494652755976) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846119099) (lf 107764756545596) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319069) (lf 16913031292) (lf 1319069) (lf 1319069)) (node (lf 1630403) (lf 117661971955796) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 103363488743436) (lf 7852564549) (lf 7852564549)) (lf 17249018081)))) (node (node (node (node (lf 548871) (lf 3375377) (lf 548871) (lf 548871)) (node (lf 30239321546759) (lf 783712101901647900) (lf 30239321546759) (lf 30239321546759)) (node (lf 56630687899719) (lf 138555109113976) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781927) (lf 9932505108) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033271307) (lf 3178821) (lf 5033271307) (lf 5033271307)) (node (lf 12684976269) (lf 8265006128515753967656) (lf 12684976269) (lf 12684976269)) (node (lf 6510223439) (lf 1564708) (lf 6510223439) (lf 6510223439)) (node (lf 1974385) (lf 14764703780) (lf 1974385) (lf 1974385))) (node (node (lf 1220755) (lf 3178861) (lf 1220755) (lf 1220755)) (node (lf 65424767508531) (lf 123156980039726) (lf 65424767508531) (lf 65424767508531)) (node (lf 12618104422856248672326) (lf 14094426194) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130775) (lf 1044946171204288560) (lf 16712130775) (lf 16712130775))) (node (node (lf 103914386186381) (lf 1116988373153112110) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860061) (lf 117660629778496) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313297) (lf 74774038839304) (lf 70925010313297) (lf 70925010313297)) (node (lf 1153060609606975708) (lf 1098986069003436100) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1597587) (lf 3473695) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447522) (lf 105563585773596) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453641) (lf 891817738707189768) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789388457) (lf 8117504222524730900500) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10537246859) (lf 3359055) (lf 10537246859) (lf 10537246859)) (node (lf 96218744414351) (lf 131952670539816) (lf 96218744414351) (lf 96218744414351)) (node (lf 63227623530515) (lf 115461539381296) (lf 63227623530515) (lf 63227623530515)) (node (lf 1153054011731804368) (lf 1098969576328527910) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5838921751) (lf 3408249) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 7084387493895012302902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 1099005865245966440) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259417144) (lf 1044956066809086000) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8117414155484147122316) (lf 963877535526600768) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 532543) (lf 9150548936441364922432) (lf 532543) (lf 532543)) (node (lf 876647) (lf 8560226073697495678984) (lf 876647) (lf 876647)) (node (lf 2105595) (lf 127557308317776) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10000375941) (lf 3195179) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 116558702215196) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175328519691862294538) (lf 105012756086796) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7181262891) (lf 101158828245028) (lf 7181262891) (lf 7181262891))) (node (node (lf 5435940877) (lf 3359063) (lf 5435940877) (lf 5435940877)) (node (lf 1466419) (lf 7896026214343152943150) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 12819300408) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 882798990016774186) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416458889) (lf 3441023) (lf 12416458889) (lf 12416458889)) (node (lf 12953526441) (lf 7896134305132256542774) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605909) (lf 7674512142180183867400) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615707) (lf 882806689282687032) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564827) (lf 14362894422) (lf 1564827) (lf 1564827)) (node (lf 96718788228421268019740704) (lf 981897974504865864) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925315) (lf 81373255860236) (lf 1925315) (lf 1925315)) (lf 8658067521))) (node (node (node (lf 13355835527) (lf 3277113) (lf 13355835527) (lf 13355835527)) (node (lf 127555698237606) (lf 6863008542915004121128) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405666967751) (lf 882810540257738772) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 882808885621522468) (lf 7584211047) (lf 7584211047))) (node (node (lf 10134659219) (lf 3408225) (lf 10134659219) (lf 10134659219)) (node (lf 12416606357) (lf 7600923345159537033262) (lf 12416606357) (lf 12416606357)) (node (lf 12544308438262509879316) (lf 107759388057668) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905641205973) (lf 882808885621522480) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14698111123) (lf 1080956277062393896) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 123157785346106) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053717661) (lf 74774038741000) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889558125) (lf 115461338054716) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1843361) (lf 1135023667417153620) (lf 1843361) (lf 1843361)) (node (lf 55531042054213) (lf 136353669906516) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241477) (lf 115458116829196) (lf 15638241477) (lf 15638241477)) (lf 17248821441)))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 9150368772665060474908) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 98531217821735768159698950) (lf 9150566962934502342742) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243913) (lf 1098959680723877908) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476770955) (lf 3293509) (lf 11476770955) (lf 11476770955)) (node (lf 12617859212) (lf 927833887450136616) (lf 12617859212) (lf 12617859212)) (node (lf 7583965257) (lf 12818677796) (lf 7583965257) (lf 7583965257)) (node (lf 62129454063665) (lf 1044956066809085988) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537312389) (lf 3375473) (lf 10537312389) (lf 10537312389)) (node (lf 65424633258023) (lf 8265069182209072152622) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 115455969452114) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 13959299120) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914654638229) (lf 878307492667850806) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685107357) (lf 136352327729216) (lf 12685107357) (lf 12685107357)) (node (lf 106390194929471084095471648) (lf 7453313342881852227592) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1139548161054572732) (lf 115462009143366) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 8043645193033766928412) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 945830694914506760) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063144) (lf 127553281785876) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 122891) (lf 3490127) (lf 122891) (lf 122891)) (node (lf 1071961176664260750) (lf 8265096200508301541416) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020455122562727954) (lf 127556167467056) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 103365233573926) (lf 7852679219) (lf 7852679219))) (node (node (lf 1761431) (lf 3506553) (lf 1761431) (lf 1761431)) (node (lf 66524816023607) (lf 7600923349557583544374) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733373595) (lf 7305541231908302716936) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956283625) (lf 134148204101680) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 778273) (lf 1080969471201927232) (lf 778273) (lf 778273)) (node (lf 1581247) (lf 9298167925027583557696) (lf 1581247) (lf 1581247)) (node (lf 942115) (lf 127552476479496) (lf 942115) (lf 942115)) (node (lf 2056439) (lf 120960372670546) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 3359023) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 131951865233436) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314768011) (lf 891817738975625228) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250155) (lf 111055640854564) (lf 16846250155) (lf 16846250155))) (node (node (lf 5436219405) (lf 3490135) (lf 5436219405) (lf 5436219405)) (node (lf 11289668611578869858322) (lf 9297978763947629002798) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51132995625029) (lf 105015709368376) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329415253) (lf 93465736511530) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 101165137297544) (lf 837759151358033948) (lf 101165137297544) (lf 101165137297544)) (node (lf 16711622825) (lf 7600923351756606799930) (lf 16711622825) (lf 16711622825)) (node (lf 53332555767837) (lf 666607518889443336) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599027) (lf 7748569360841078079544) (lf 16980599027) (lf 16980599027))) (node (node (lf 8191210140627507527822) (lf 15033983072) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1153027620231151776) (lf 1117015860944044104) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876069) (lf 882782497342259212) (lf 1876069) (lf 1876069)) (lf 8657969249))) (node (node (node (lf 7305658333200028598407) (lf 3473723) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 8264961092519480180776) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 105013293449236) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927727) (lf 13153894436) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 3514795) (lf 12013723795) (lf 12013723795)) (node (lf 16443138197) (lf 8855301942174068244526) (lf 16443138197) (lf 16443138197)) (node (lf 134704470319301) (lf 13289119814) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549861) (lf 909834881834975280) (lf 16980549861) (lf 16980549861))) (node (node (lf 8043618171440365453450) (lf 107214061240366) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001394393259) (lf 8043744288718243676218) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135028616763703452) (lf 8117315064743311228936) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68726792364093) (lf 7453376426261984362564) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 352291) (lf 6715371533333206204444) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 131955757547606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 81367081975828) (lf 7047274567) (lf 7047274567)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 1138823) (lf 1138823)) (node (lf 96218610196615) (lf 819740898920677404) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035945575865442498) (lf 860264503768612872) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66527500509225) (lf 103364025614356) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476885643) (lf 3293511) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349415) (lf 1008898681950765096) (lf 26941189349415) (lf 26941189349415)) (node (lf 15034097870) (lf 945860936517435434) (lf 15034097870) (lf 15034097870)) (node (lf 111225898279995991730552880) (lf 828753594659766310) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14295408773) (lf 3506545) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957927) (lf 8265123225404600696878) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 15570821224) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 14093533232) (lf 2039929) (lf 2039929))) (node (node (lf 121508719763613) (lf 1135009369000796218) (lf 121508719763613) (lf 121508719763613)) (node (lf 1581245) (lf 9150512907644345892928) (lf 1581245) (lf 1581245)) (node (lf 141302345474209) (lf 103363220307976) (lf 141302345474209) (lf 141302345474209)) (node (lf 1056879) (lf 13288439878) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 9298023790048298139676) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532530700077023240) (lf 1044940126038065160) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1117024664621449384) (lf 9003056024455457079316) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 5301985295) (lf 3244369) (lf 5301985295) (lf 5301985295)) (node (lf 62125695688745) (lf 9150593959243499175976) (lf 62125695688745) (lf 62125695688745)) (node (lf 118211795902611) (lf 882810542271004722) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846332147) (lf 9002893904764476096550) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 3375485) (lf 14429642887) (lf 14429642887)) (node (lf 11511308769138242404392) (lf 9150449851752004452406) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 9224371956933029675210) (lf 630578721870413832) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812360888) (lf 108863597101106) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86441664369572614215221262) (lf 1116998268757762112) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1581121) (lf 13825065032) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 9003056017858387312648) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 127558113624156) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4764803079) (lf 3244337) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999369) (lf 8043744272225569259548) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053962173196812426) (lf 9396019212) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930661) (lf 127550328537124) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10035389090458612383756) (lf 3473755) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 12550856883) (lf 7600896323561772761134) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 12819333180) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724918087124272316500) (lf 120957688315946) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3959660571) (lf 13087506460) (lf 3959660571) (lf 3959660571)) (node (lf 16711688377) (lf 8855301948771138011194) (lf 16711688377) (lf 16711688377)) (node (lf 123709890978005) (lf 828737101985251336) (lf 123709890978005) (lf 123709890978005)) (node (lf 16846315739) (lf 127555697705016) (lf 16846315739) (lf 16846315739))) (node (node (lf 6509830173) (lf 16643981347) (lf 6509830173) (lf 6509830173)) (node (lf 581699) (lf 123159127523406) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 882782497342357516) (lf 7047258149) (lf 7047258149)) (lf 17249050865))) (node (node (node (lf 4899020805) (lf 3350935) (lf 4899020805) (lf 4899020805)) (node (lf 10994736881380117200906) (lf 102265856147496) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125297806) (lf 6375735332) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 945864778902454308) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161436819) (lf 3228003) (lf 14161436819) (lf 14161436819)) (node (lf 16443220117) (lf 1008901980485648430) (lf 16443220117) (lf 16443220117)) (node (lf 121510330671253) (lf 1098987173548294214) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 990899676335603760) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569877) (lf 963877534318641198) (lf 51131384569877) (lf 51131384569877)) (node (lf 7010609527555859234970) (lf 927847081589669952) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778331) (lf 828737101985349640) (lf 778331) (lf 778331)) (node (lf 114852565098911132447113276) (lf 115461874925636) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1466531) (lf 92369446043676) (lf 1466531) (lf 1466531)) (node (lf 116561454579844) (lf 131956025983066) (lf 116561454579844) (lf 116561454579844)) (node (lf 6912794663) (lf 747678905225494548) (lf 6912794663) (lf 6912794663)) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3260685) (lf 155653) (lf 155653)) (node (lf 1315106069256880132) (lf 6715398554930970476572) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 47834058006599) (lf 138553498501216) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 882786895388868628) (lf 16040911047) (lf 16040911047))) (node (node (lf 92368171745412) (lf 3506497) (lf 92368171745412) (lf 92368171745412)) (node (lf 15772115115) (lf 864783492264230952) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434569) (lf 111057050353700) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 990906273405468708) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981046450943836164) (lf 3211625) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 134153036562580) (lf 116559910174766) (lf 134153036562580) (lf 134153036562580)) (node (lf 1098995421161226388) (lf 111057922941002) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986667575) (lf 936859778536783920) (lf 7986667575) (lf 7986667575))) (node (node (lf 86322065875085) (lf 1080971124630487086) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548349) (lf 1135012667535720512) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 9127198728) (lf 1827031) (lf 1827031)) (node (lf 141304224719069) (lf 8560280149878373056580) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335435) (lf 3522845) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 8264979100320919928860) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 860285394489851912) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404841) (lf 111060607123476) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1946263563) (lf 3162443) (lf 1946263563) (lf 1946263563)) (node (lf 91277957943850287122169870) (lf 117659019165736) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 50033618231379) (lf 107764957872176) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541480) (lf 990883183661023270) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14295408773) (lf 3342709) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 9150666020136072118318) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 16375513183) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643749955258445950943288) (lf 15570108464) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6936696433977169445004) (lf 12885450816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16980091037) (lf 8043744292016778559552) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 108860778528776) (lf 843877) (lf 843877)) (node (lf 974959) (lf 134153975529546) (lf 974959) (lf 974959)))) (node (node (node (lf 9463472261) (lf 3424553) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 1116978477548503068) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328519692063694914) (lf 105012755988492) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742763) (lf 1044926379994693668) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892968591) (lf 3293523) (lf 13892968591) (lf 13892968591)) (node (lf 7583703081) (lf 819750794525327406) (lf 7583703081) (lf 7583703081)) (node (lf 133605361344659) (lf 882810542673657912) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315731) (lf 120957419880486) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805747849) (lf 3359103) (lf 10805747849) (lf 10805747849)) (node (lf 12953526455) (lf 131953610063926) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 6936642379230459625480) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 107764488110136) (lf 2056315) (lf 2056315))) (node (node (lf 1826977) (lf 123156241842248) (lf 1826977) (lf 1826977)) (node (lf 96718788228421268288241712) (lf 16107044936) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892547) (lf 7231790286609372577804) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 9003056064037875679324) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208302727) (lf 3309875) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 95668786282536) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912858300615) (lf 860280997248581652) (lf 114912858300615) (lf 114912858300615)) (node (lf 1639378441600868452) (lf 891813885987192868) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 5570207763) (lf 3277149) (lf 5570207763) (lf 5570207763)) (node (lf 16308920467) (lf 9297996778346138517550) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 13154115652) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549875) (lf 945857082320945200) (lf 16980549875) (lf 16980549875))) (node (node (lf 12550643867) (lf 954855485616750627) (lf 12550643867) (lf 12550643867)) (node (lf 67623924949035) (lf 1135009369000837178) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218709) (lf 9127100424) (lf 139103322218709) (lf 139103322218709)) (node (lf 9298289549712696230074) (lf 108864268189756) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12953329821) (lf 963883583041880142) (lf 12953329821) (lf 12953329821)) (node (lf 1663171) (lf 119860995244116) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 107761535320076) (lf 7852564517) (lf 7852564517)) (lf 17249018049)))) (node (node (node (node (lf 155659) (lf 3440913) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 95667980976156) (lf 56628540153895) (lf 56628540153895)) (node (lf 47833655336967) (lf 7896161339924160348238) (lf 47833655336967) (lf 47833655336967)) (node (lf 15503777959) (lf 990873288056373268) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3195205) (lf 5033517067) (lf 5033517067)) (node (lf 12617859212) (lf 8855301938875533361192) (lf 12617859212) (lf 12617859212)) (node (lf 7583965263) (lf 778276) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 15570108452) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295408787) (lf 3244397) (lf 14295408787) (lf 14295408787)) (node (lf 31339772698647) (lf 131953073193006) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672278) (lf 14093639762) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130743) (lf 111057922768944) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572230797) (lf 1116999921649516590) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311901) (lf 119859653066816) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555735073) (lf 1098953083654111240) (lf 53332555735073) (lf 53332555735073)) (node (lf 1153060609606975676) (lf 7748542346939895201862) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 7600923335263932383260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 909832137216704520) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899561) (lf 9002947938064399990804) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10537246853) (lf 3408207) (lf 10537246853) (lf 10537246853)) (node (lf 131403384971431) (lf 136350717116456) (lf 131403384971431) (lf 131403384971431)) (node (lf 63228026183699) (lf 1564720) (lf 63228026183699) (lf 63228026183699)) (node (lf 140753663492304) (lf 7231925408891845099558) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 1237139) (lf 3424633) (lf 1237139) (lf 1237139)) (node (lf 9076653868811560468630) (lf 102266795671606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139091) (lf 5460866824533992112136) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710125199416) (lf 1098999263142838320) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 8117414157133615890572) (lf 1008911880586788928) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516155) (lf 8265123235300205346880) (lf 516155) (lf 516155)) (node (lf 942183) (lf 115457848393736) (lf 942183) (lf 942183)) (node (lf 2105591) (lf 13959528528) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221601413) (lf 3244331) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128485) (lf 117658213859356) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291233317385788735498) (lf 860285394758287372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 103358119936036) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288457225) (lf 3408215) (lf 3288457225) (lf 3288457225)) (node (lf 32439284424723) (lf 8043600166933097791534) (lf 32439284424723) (lf 32439284424723)) (node (lf 8929206032956583854226) (lf 14966784056) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2007157) (lf 909820588183650346) (lf 2007157) (lf 2007157))) (node (node (lf 828750302433935496) (lf 3473791) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1581241) (lf 8043744286519220420662) (lf 1581241) (lf 1581241)) (node (lf 51133398294557) (lf 7748299118475156291592) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615675) (lf 108863999754296) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237135) (lf 14631067738) (lf 1237135) (lf 1237135)) (node (lf 869299194305118368) (lf 1008919572671742024) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990851) (lf 666609717912698892) (lf 1990851) (lf 1990851)) (lf 8658034801))) (node (node (node (lf 11208417415) (lf 3359035) (lf 11208417415) (lf 11208417415)) (node (lf 127554691580040) (lf 7084369471799921393704) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912858267791) (lf 12819005460) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 12616957988) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 3440993) (lf 10403094675) (lf 10403094675)) (node (lf 16443187379) (lf 7822284274044454305838) (lf 16443187379) (lf 16443187379)) (node (lf 121510330785989) (lf 1098986074036666436) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114405) (lf 12616958000) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550627467) (lf 819750800632234030) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 131953878499386) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520916) (lf 1098953083654012936) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 68727329366109) (lf 120958896275516) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15101075617) (lf 1135024766928781398) (lf 15101075617) (lf 15101075617)) (node (lf 46734143692805) (lf 138552693194836) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443547845) (lf 120955675049996) (lf 16443547845) (lf 16443547845)) (lf 9482761497348356702400)))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 9297942725255005323292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 9298140915524447191126) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642313) (lf 7674674278363839266836) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624254603) (lf 3342661) (lf 13624254603) (lf 13624254603)) (node (lf 12617859212) (lf 954855485617012776) (lf 12617859212) (lf 12617859212)) (node (lf 7584096337) (lf 7248535588) (lf 7584096337) (lf 7584096337)) (node (lf 111225898279995991999184944) (lf 127550597431332) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1286293) (lf 3441009) (lf 1286293) (lf 1286293)) (node (lf 93696104730989123407855654) (lf 9150512897748741242926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1098993770618060882) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 1044949469739221040) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506840682645) (lf 963877534855512118) (lf 121506840682645) (lf 121506840682645)) (node (lf 16980091067) (lf 138551351017536) (lf 16980091067) (lf 16980091067)) (node (lf 12987084341976450596896) (lf 101164197019656) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1153060609204125884) (lf 945864780647383110) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 8265006121918684200988) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874249) (lf 12818907144) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461608) (lf 9932996628) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 122887) (lf 3539279) (lf 122887) (lf 122887)) (node (lf 1071961176664227982) (lf 8855392010868080934952) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020456222074355730) (lf 7248535600) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896947) (lf 7748515307749944885286) (lf 7986896947) (lf 7986896947))) (node (node (lf 12282159251) (lf 3539321) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136297) (lf 7822284278442500816950) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139035) (lf 7453115184498247565320) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905641238713) (lf 101167015591986) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 221207) (lf 1080971125838446656) (lf 221207) (lf 221207)) (node (lf 1564859) (lf 9150666030031676768320) (lf 1564859) (lf 1564859)) (node (lf 106994141370981130044981282) (lf 9127690248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 127557442535506) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061833) (lf 136349911810076) (lf 31339370061833) (lf 31339370061833)) (node (lf 1053962173398212802) (lf 909832137485139980) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15772246187) (lf 114354578391076) (lf 15772246187) (lf 15772246187))) (node (node (lf 5436219401) (lf 3359067) (lf 5436219401) (lf 5436219401)) (node (lf 11289920815357227327522) (lf 7084387489496965791790) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327672045651) (lf 1098983324787834936) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867109) (lf 1098971775351783466) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 101165808402568) (lf 10469269532) (lf 101165808402568) (lf 101165808402568)) (node (lf 2039993) (lf 7896071256936496496698) (lf 2039993) (lf 2039993)) (node (lf 68725987057693) (lf 9002677715489687502856) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 114361557975096) (lf 16980599019) (lf 16980599019))) (node (node (lf 1318945) (lf 16107044899) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119008) (lf 1135030259721961544) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315726437) (lf 9395535884) (lf 7315726437) (lf 7315726437)) (lf 8657969217))) (node (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (node (lf 10994520702000933650442) (lf 9297978760649094119464) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131405532684431) (lf 81371108990996) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 1044942872669356068) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 3539297) (lf 14161207443) (lf 14161207443)) (node (lf 12685090965) (lf 9150449847353957941294) (lf 12685090965) (lf 12685090965)) (node (lf 117112149942421) (lf 13288333382) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549845) (lf 936856480001851440) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286173) (lf 11677319203) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 9298167921729048674362) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232471708) (lf 8560036922513145774088) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852675792889672658419804) (lf 108864805060676) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 417827) (lf 6862945485923151052828) (lf 417827) (lf 417827)) (node (lf 11953940565910645915652) (lf 136353804124246) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 882786895388770324) (lf 7047274535) (lf 7047274535)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 3375389) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 100066027552796) (lf 127005338443943) (lf 127005338443943)) (node (lf 963883583311200390) (lf 666607518017028104) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108807751488355205487820840) (lf 107762072190996) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624369291) (lf 3375433) (lf 13624369291) (lf 13624369291)) (node (lf 61026184060971) (lf 1116985074618269736) (lf 61026184060971) (lf 61026184060971)) (node (lf 16107839694) (lf 12819185706) (lf 16107839694) (lf 16107839694)) (node (lf 111225898279994892218925104) (lf 846767993437683750) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1745045) (lf 3539313) (lf 1745045) (lf 1745045)) (node (lf 101717107957911) (lf 9150566940944269787182) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553853078) (lf 15570108511) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440393785) (lf 990907372917112880) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 103914386137229) (lf 105564055601216) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980123837) (lf 9298086860234290741312) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 7748515291257270468616) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1056863) (lf 134153707094086) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061863) (lf 10469572636) (lf 31339370061863) (lf 31339370061863)) (node (lf 12101532530700077006856) (lf 105012488142856) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1925227) (lf 91262686642212) (lf 1925227) (lf 1925227))) (node (node (lf 11745222795) (lf 3293521) (lf 11745222795) (lf 11745222795)) (node (lf 4362477615) (lf 9298239969427482083368) (lf 4362477615) (lf 4362477615)) (node (lf 133605361361107) (lf 891817741525762098) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662547) (lf 108862791794726) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 3391869) (lf 14429905047) (lf 14429905047)) (node (lf 1405189058262908968) (lf 12214403126) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 8191345281055680184474) (lf 666607514057605128) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315284664) (lf 115460666966066) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1319067) (lf 1116999922857476160) (lf 1319067) (lf 1319067)) (node (lf 35738222010417) (lf 14227767368) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876163) (lf 666609713080860684) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 134155183489116) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617434119) (lf 3162419) (lf 2617434119) (lf 2617434119)) (node (lf 89464347826477860678582280) (lf 9298239962830412316700) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1695823) (lf 1044940126306500620) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 7248150564) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10035389090458612383752) (lf 3490139) (lf 10035389090458612383752) (lf 10035389090458612383752)) (node (lf 12282388627) (lf 7896044228741662457902) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158293) (lf 1098983325056270396) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936101522781798484) (lf 945853783786012720) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 6107144219) (lf 954870333855924252) (lf 6107144219) (lf 6107144219)) (node (lf 16711622825) (lf 9150449853951027707962) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218715) (lf 882780298319003656) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846315707) (lf 12348915768) (lf 16846315707) (lf 16846315707))) (node (node (lf 532513) (lf 16643981379) (lf 532513) (lf 532513)) (node (lf 614467) (lf 131955220676686) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 9395634188) (lf 7852630117) (lf 7852630117)) (lf 17249050849))) (node (node (node (lf 4899282953) (lf 3375425) (lf 4899282953) (lf 4899282953)) (node (lf 12550791339) (lf 7822257249148155150376) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092566125265038) (lf 105015306240036) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194287) (lf 13288128548) (lf 16175194287) (lf 16175194287))) (node (node (lf 7748434236364146507923) (lf 3260771) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103366442500244) (lf 1080959575597318190) (lf 103366442500244) (lf 103366442500244)) (node (lf 134704470204565) (lf 13557555274) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147479) (lf 1044942872669356080) (lf 8121147479) (lf 8121147479))) (node (node (lf 85835946946058649289785356) (lf 1008901984982138926) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150620029098) (lf 981890277923422272) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 882780298319101960) (lf 778327) (lf 778327)) (node (lf 114852675792886373586534460) (lf 120959433146436) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1315073083908046852) (lf 7822176177757792567324) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 125357547602052) (lf 136354072559706) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040927463) (lf 7231871355800711905300) (lf 16040927463) (lf 16040927463)) (lf 3211529))))) (node (node (node (node (node (lf 286725) (lf 3293453) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 6862972507520915324956) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 136355548954736) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911015) (lf 936830091722620948) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3522881) (lf 1138699) (lf 1138699)) (node (lf 15771984011) (lf 105564391079976) (lf 15771984011) (lf 15771984011)) (node (lf 5436465225) (lf 115461539381284) (lf 5436465225) (lf 5436465225)) (node (lf 16040714415) (lf 1044949469739221028) (lf 16040714415) (lf 16040714415))) (node (node (lf 1243039678521843716) (lf 3228009) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1499191) (lf 117659421818926) (lf 1499191) (lf 1499191)) (node (lf 1098999269653250196) (lf 13959422032) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130803) (lf 13556596784) (lf 16712130803) (lf 16712130803))) (node (node (lf 103914386186389) (lf 1116988373152940067) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026781) (lf 113262583201856) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 990866690986606600) (lf 1827023) (lf 1827023)) (node (lf 141304224522429) (lf 1044942872938086468) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1597579) (lf 3359007) (lf 1597579) (lf 1597579)) (node (lf 127005338427527) (lf 9150422815860589019164) (lf 127005338427527) (lf 127005338427527)) (node (lf 40136939708425) (lf 860288693024784392) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915945) (lf 9002920916466635718676) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1946263557) (lf 3195211) (lf 1946263557) (lf 1946263557)) (node (lf 91277957943850287122137102) (lf 119858042454056) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 63228026200147) (lf 108864469516336) (lf 63228026200147) (lf 63228026200147)) (node (lf 132507124957392) (lf 1044926379994775590) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 9298239972726016966702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 127556167499880) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259515448) (lf 884784) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8117288054694580748428) (lf 13087801408) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980091037) (lf 8265105220901695832128) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 111059801817096) (lf 876645) (lf 876645)) (node (lf 909375) (lf 8117513262709334491216) (lf 909375) (lf 909375)))) (node (node (node (lf 10000343173) (lf 3457321) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 1134992876326420508) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175256455500754599946) (lf 76972189581324) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960523) (lf 93461709930532) (lf 7449960523) (lf 7449960523))) (node (node (lf 927837190347636870) (lf 3342675) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7583834161) (lf 100067235512366) (lf 7583834161) (lf 7583834161)) (node (lf 8929206034056162730178) (lf 909832140437930040) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315699) (lf 127554489745446) (lf 16846315699) (lf 16846315699))) (node (node (lf 12416458901) (lf 3383707) (lf 12416458901) (lf 12416458901)) (node (lf 12416639145) (lf 136351656640566) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057755) (lf 7231790284410349322248) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615731) (lf 8117450199120411656248) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269911) (lf 14228414548) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 16643981384) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892515) (lf 7305577262904345001996) (lf 1892515) (lf 1892515)) (lf 8658067569))) (node (node (node (lf 13355786375) (lf 3326259) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160329) (lf 7822203205952626606120) (lf 128105521160329) (lf 128105521160329)) (node (lf 131405666967755) (lf 105013292957716) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 12348489764) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 3318163) (lf 3422740499) (lf 3422740499)) (node (lf 8929061901273685835922) (lf 864786790799114286) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12544308438262509879364) (lf 1044942878508122180) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662549) (lf 12348489776) (lf 16443662549) (lf 16443662549))) (node (node (lf 14698127515) (lf 954855485616971816) (lf 14698127515) (lf 14698127515)) (node (lf 94902964506261946789871642) (lf 116560715481146) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 123709890928797) (lf 990866690986508296) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 111063291478076) (lf 2072701) (lf 2072701))) (node (node (lf 15100813469) (lf 981901280086278228) (lf 15100813469) (lf 15100813469)) (node (lf 1728707) (lf 123159530176596) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 114358605185036) (lf 6778560549) (lf 6778560549)) (lf 17248952545)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 8264925057125391384604) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 9150548944137946316878) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266164902) (lf 1044916484390125588) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 3227973) (lf 9597722763) (lf 9597722763)) (node (lf 1540266) (lf 9298023796645367906344) (lf 1540266) (lf 1540266)) (node (lf 62128917192777) (lf 127556167467044) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 884772) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10537312403) (lf 3342701) (lf 10537312403) (lf 10537312403)) (node (lf 65424767508519) (lf 136351119769646) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248573974) (lf 1044950575089516626) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880279) (lf 1098989367538040880) (lf 16577880279) (lf 16577880279))) (node (node (lf 121508719730843) (lf 1135002771930857507) (lf 121508719730843) (lf 121508719730843)) (node (lf 1423205656064114716) (lf 123158187999296) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 12986944728738600452128) (lf 97865662087176) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 9445872513900345000124) (lf 111063962566726) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1089541) (lf 3178789) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 7822284264148849655836) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 909801897895477256) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803241) (lf 115458653700116) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 85771370446980) (lf 3440975) (lf 85771370446980) (lf 85771370446980)) (node (lf 855780147877691534) (lf 138549740404776) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438020456222141603906) (lf 778288) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990771) (lf 101166210285606) (lf 1990771) (lf 1990771))) (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 1515577) (lf 864791188845625398) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 630578717843881992) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554793) (lf 127550597431344) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270359) (lf 1008913531800387648) (lf 270359) (lf 270359)) (node (lf 516151) (lf 8855446067257749012544) (lf 516151) (lf 516151)) (node (lf 942187) (lf 9002956938666584981512) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 134154378182736) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221666949) (lf 3260715) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 119857237147676) (lf 31338833158153) (lf 31338833158153)) (node (lf 129207314800843) (lf 860288693293219852) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 107756703318052) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288440841) (lf 3424599) (lf 3288440841) (lf 3288440841)) (node (lf 63225610002451) (lf 8264961095818015064110) (lf 63225610002451) (lf 63225610002451)) (node (lf 8929206034056095482002) (lf 990896933730746424) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867123) (lf 11408900138) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 87970997764232) (lf 3506559) (lf 87970997764232) (lf 87970997764232)) (node (lf 16711688377) (lf 864793387868880954) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605853) (lf 81372987424776) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255332443) (lf 891813888537444408) (lf 8255332443) (lf 8255332443))) (node (node (lf 1564823) (lf 14631329882) (lf 1564823) (lf 1564823)) (node (lf 1153027620231151800) (lf 1117005965339246664) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 9002677717688710758412) (lf 1990819) (lf 1990819)) (lf 8658034785))) (node (node (node (lf 13355901063) (lf 3391803) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468488) (lf 819747495990444072) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405666967695) (lf 9932890132) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584210991) (lf 891820483057057828) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 3473761) (lf 12013707411) (lf 12013707411)) (node (lf 12685041813) (lf 7896071250339426730030) (lf 12685041813) (lf 12685041813)) (node (lf 134705007206611) (lf 909835989198389318) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114389) (lf 103361341259824) (lf 16712114389) (lf 16712114389))) (node (node (lf 14698111115) (lf 878301994572759086) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648939) (lf 136351925076026) (lf 103916399648939) (lf 103916399648939)) (node (lf 1008927827197329564) (lf 7748380183268449107976) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 68727329366077) (lf 127555966140476) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 303139) (lf 1117015863829921888) (lf 303139) (lf 303139)) (node (lf 11953940565910847266882) (lf 119861129461846) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 134155989721284) (lf 134149814779916) (lf 134155989721284) (lf 134155989721284)) (lf 3162371)))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 6863008536317934354460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118211393151111) (lf 1564767) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642281) (lf 101165002326036) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3162439) (lf 11476787339) (lf 11476787339)) (node (lf 1540236) (lf 963862685005971496) (lf 1540236) (lf 1540236)) (node (lf 12396716473473078771784) (lf 134153237332004) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 111225344864161882050265136) (lf 1099005860212703268) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14295474325) (lf 3457393) (lf 14295474325) (lf 14295474325)) (node (lf 93696104730989123407757334) (lf 8855401021365870575662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951430) (lf 14765514844) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 114356457701424) (lf 16577650871) (lf 16577650871))) (node (node (lf 103914654638221) (lf 1008906383028650038) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107357) (lf 7896134310629814681664) (lf 12685107357) (lf 12685107357)) (node (lf 141302345474257) (lf 8560117987306438590472) (lf 141302345474257) (lf 141302345474257)) (node (lf 1056891) (lf 120959567364166) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174565) (lf 8855301932278463594524) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101532530700077023300) (lf 9127583752) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1117020816129425576) (lf 134150351650836) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 385039) (lf 3178833) (lf 385039) (lf 385039)) (node (lf 8781505959233624260750) (lf 9298113868637915480104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953392339) (lf 134153237332016) (lf 120410953392339) (lf 120410953392339)) (node (lf 7718199347) (lf 107763280150566) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642899) (lf 3187075) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023593) (lf 7896071254737473241142) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003407855819) (lf 76974940848136) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956185273) (lf 103366038880306) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 221199) (lf 1116998268757737507) (lf 221199) (lf 221199)) (node (lf 1564855) (lf 9298239982621621616704) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 134149546344456) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 14093746258) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1543577607) (lf 3506479) (lf 1543577607) (lf 1543577607)) (node (lf 57728186064937) (lf 138548935098396) (lf 57728186064937) (lf 57728186064937)) (node (lf 981897982089117834) (lf 945860934504169484) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1126030764498567338) (lf 393252) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10035389081661311385608) (lf 3391835) (lf 10035389081661311385608) (lf 10035389081661311385608)) (node (lf 11289920813158002606098) (lf 837765193034842158) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51132995624981) (lf 882810542942093372) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867093) (lf 101166478721066) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 101165808386184) (lf 10940022812) (lf 101165808386184) (lf 101165808386184)) (node (lf 12953526441) (lf 8043645209526441345082) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556701) (lf 747672307484622856) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599003) (lf 115461069619256) (lf 16980599003) (lf 16980599003))) (node (node (lf 270365) (lf 16107462768) (lf 270365) (lf 270365)) (node (lf 1597507) (lf 116562057658446) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 990868890009763852) (lf 7852597349) (lf 7852597349)) (lf 8657838145))) (node (node (node (lf 2751537159) (lf 3522875) (lf 2751537159) (lf 2751537159)) (node (lf 10994736881380318601250) (lf 7084387486198430908456) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8781650092566125297862) (lf 105014769303588) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 107759387836452) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013756563) (lf 3162467) (lf 12013756563) (lf 12013756563)) (node (lf 16443220153) (lf 9298023799943902789678) (lf 16443220153) (lf 16443220153)) (node (lf 134704470319253) (lf 108864469827654) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443547861) (lf 945863679390810160) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537050976269) (lf 11677491246) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260109995) (lf 9298239979323086733370) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826911) (lf 93467615510536) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658288700) (lf 111063828348996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368227) (lf 7084306414808068325404) (lf 1368227) (lf 1368227)) (node (lf 125908377182341) (lf 138552827412566) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927719) (lf 936830091722522644) (lf 7449927719) (lf 7449927719)) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3391773) (lf 1335431) (lf 1335431)) (node (lf 100616656707719) (lf 7084387479601361141788) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035941177349128326) (lf 105012487553032) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108807456308923179341512744) (lf 8560172037099036901396) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624500363) (lf 3424585) (lf 13624500363) (lf 13624500363)) (node (lf 25841409253391) (lf 1134999473396187176) (lf 25841409253391) (lf 25841409253391)) (node (lf 131956429430990) (lf 1098983323848310826) (lf 131956429430990) (lf 131956429430990)) (node (lf 132507192074449) (lf 882796790993518630) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10537312389) (lf 3178869) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 8855446057362144362542) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1564780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440295481) (lf 115455969345584) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 121506572181645) (lf 107215269199936) (lf 121506572181645) (lf 121506572181645)) (node (lf 139101174472861) (lf 8265096213702441074752) (lf 139101174472861) (lf 139101174472861)) (node (lf 1013431976714698912) (lf 107761266884616) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1007735) (lf 114362765934666) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2483200005) (lf 3227943) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663433) (lf 927827290380369948) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 74774039224328) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 882796790993436708) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892706443) (lf 3162451) (lf 13892706443) (lf 13892706443)) (node (lf 62126769446959) (lf 9298275998224501112872) (lf 62126769446959) (lf 62126769446959)) (node (lf 120410819158163) (lf 12819251250) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662515) (lf 114360350015526) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659209) (lf 3416479) (lf 10134659209) (lf 10134659209)) (node (lf 12416639145) (lf 1116992771199664182) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675162) (lf 666607514862911496) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121531563521933496) (lf 120958225186866) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1319063) (lf 1135014321366990912) (lf 1319063) (lf 1319063)) (node (lf 35737953509409) (lf 14362001480) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876131) (lf 6272559594774731063308) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 15570141288) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4765048839) (lf 3195187) (lf 4765048839) (lf 4765048839)) (node (lf 89464347826477860678565896) (lf 6715398561528040243240) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 44535523139655) (lf 1098983321835044876) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639371844329750628) (lf 134148203610148) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 10035389090458612367368) (lf 3539291) (lf 10035389090458612367368) (lf 10035389090458612367368)) (node (lf 16308953267) (lf 8264979110216524578862) (lf 16308953267) (lf 16308953267)) (node (lf 64327672045637) (lf 891820491177246788) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641320661) (lf 11945787440) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 6107389979) (lf 1008913529384468508) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 9298023806540972556346) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 891787497707962376) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846250203) (lf 134152767569976) (lf 16846250203) (lf 16846250203))) (node (node (lf 794657) (lf 16644595832) (lf 794657) (lf 794657)) (node (lf 680003) (lf 136353267253326) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1044912086343614476) (lf 7315693637) (lf 7315693637)) (lf 17249050817))) (node (node (node (lf 9740205152082650513412) (lf 3408193) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745452171) (lf 8855274917277769089064) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092016033906830) (lf 107764957872164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 1044943972181000228) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 3309923) (lf 1220629) (lf 1220629)) (node (lf 134153036562610) (lf 1116988373153153070) (lf 134153036562610) (lf 134153036562610)) (node (lf 1098999269653364932) (lf 13556768842) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147447) (lf 107759387836464) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280084) (lf 1008913530592428078) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150620029082) (lf 1008911876090298432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 909801896485978120) (lf 778319) (lf 778319)) (node (lf 139105067245789) (lf 127556503011396) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1315106069458231330) (lf 8855193845887406506012) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1026937276495052932) (lf 138553095848026) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 7748380189865518874644) (lf 16577798375) (lf 16577798375)) (lf 3293449))))) (node (node (node (node (node (lf 155655) (lf 3326221) (lf 155655) (lf 155655)) (node (lf 30239724216359) (lf 7084333436405832597532) (lf 30239724216359) (lf 30239724216359)) (node (lf 43435608825863) (lf 138554572243056) (lf 43435608825863) (lf 43435608825863)) (node (lf 16577781959) (lf 945837291111579668) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885787659) (lf 3547567) (lf 2885787659) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 7822284270745919422504) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192783) (lf 115455096930340) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 14093533220) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537312403) (lf 3309929) (lf 10537312403) (lf 10537312403)) (node (lf 31339772796967) (lf 119858445107246) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 14966980688) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 990902974870536240) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572230805) (lf 1116988376039227438) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311931) (lf 116561118134336) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 1044909887320358920) (lf 1843297) (lf 1843297)) (node (lf 139104664395965) (lf 9003056050843736145988) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1335443) (lf 3440927) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 864776895194464284) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874311) (lf 882810539452432392) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803301) (lf 114359142055956) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1206980094170578948) (lf 3293515) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 91277957943849737030778894) (lf 123156577386536) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 50033483997203) (lf 111063492804656) (lf 50033483997203) (lf 50033483997203)) (node (lf 140753663541456) (lf 91266713255974) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 3691175955) (lf 3375481) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 9298276001523035996206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 127550597431391) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496543863466164280) (lf 16375513136) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8117414157133615939732) (lf 927848738507571264) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564735) (lf 8855401031261475225664) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 114358336749576) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 120960238452816) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221568645) (lf 3162411) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061861) (lf 113260167282716) (lf 31339370061861) (lf 31339370061861)) (node (lf 12175328513094792527882) (lf 860280996711710732) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255266891) (lf 97859890708516) (lf 8255266891) (lf 8255266891))) (node (node (lf 3288457229) (lf 3424597) (lf 3288457229) (lf 3288457229)) (node (lf 11216124835161333678120) (lf 7600878309163263246382) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8043744303020015894674) (lf 945860937456959544) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16309182643) (lf 134151559610406) (lf 16309182643) (lf 16309182643))) (node (node (lf 12416360585) (lf 3408255) (lf 12416360585) (lf 12416360585)) (node (lf 16711622839) (lf 138550679928886) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 7453151213295266594824) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615723) (lf 8560172056890246201400) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269903) (lf 14228676692) (lf 1269903) (lf 1269903)) (node (lf 96718788228421268288176160) (lf 16912449608) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990891) (lf 7453151215494289850380) (lf 1990891) (lf 1990891)) (lf 8658067553))) (node (node (node (lf 11208351879) (lf 3424567) (lf 11208351879) (lf 11208351879)) (node (lf 101166412513416) (lf 8855220874082240544808) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858300559) (lf 81370236190740) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211051) (lf 1044936275599491108) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570453523) (lf 3375457) (lf 5570453523) (lf 5570453523)) (node (lf 12685090995) (lf 105564793733166) (lf 12685090995) (lf 12685090995)) (node (lf 12544200348022960848916) (lf 107764958199876) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16980582645) (lf 1044936275599491120) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550627475) (lf 1080956277062172707) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665770) (lf 117660227125306) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218653) (lf 1044909887320260616) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732084845) (lf 114361826410556) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1581217) (lf 1008922877850550356) (lf 1581217) (lf 1581217)) (node (lf 1613893) (lf 131955623329876) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 8117504218126684389388) (lf 16443580645) (lf 16443580645)) (lf 17248952513)))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 1106053) (lf 1106053)) (node (lf 56628540137479) (lf 8855220867485170778140) (lf 56628540137479) (lf 56628540137479)) (node (lf 98531217785703672605851654) (lf 9298122896727891165262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 81371108605972) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3260741) (lf 10403029131) (lf 10403029131)) (node (lf 1392780) (lf 11274879016) (lf 1392780) (lf 1392780)) (node (lf 6510223433) (lf 127550328922148) (lf 6510223433) (lf 6510223433)) (node (lf 62129722499121) (lf 16375513124) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117108525670547) (lf 3285391) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508503) (lf 138550143057966) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 115461539594322) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 945870276460675120) (lf 16577880247) (lf 16577880247))) (node (node (lf 88521223348365) (lf 1135002771931029550) (lf 88521223348365) (lf 88521223348365)) (node (lf 1548475) (lf 131954281152576) (lf 1548475) (lf 1548475)) (node (lf 12987084341976450695200) (lf 7231952413996934955016) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606779068) (lf 114362497499206) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 872488965) (lf 3195173) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 7896071240443822080028) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 945860934235734024) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117024664621465828) (lf 120956211920916) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1171471) (lf 3457359) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260774) (lf 8265069178910537269288) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438002440724053245970) (lf 120952655151152) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 8560118003799113007142) (lf 7852679251) (lf 7852679251))) (node (node (lf 1499287) (lf 3473785) (lf 1499287) (lf 1499287)) (node (lf 35737953558569) (lf 105565330604086) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139083) (lf 7231754255613330292744) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775456441) (lf 1099005860212703280) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270351) (lf 1080969471201902627) (lf 270351) (lf 270351)) (node (lf 516143) (lf 9150593972437638709312) (lf 516143) (lf 516143)) (node (lf 876579) (lf 120955406614536) (lf 876579) (lf 876579)) (node (lf 2105535) (lf 9003002014245277368400) (lf 2105535) (lf 2105535)))) (node (node (node (lf 882786900221427845) (lf 3309867) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57728185999397) (lf 123155772080156) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410416439435) (lf 882810539720867852) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 108856349163556) (lf 16846250187) (lf 16846250187))) (node (node (lf 5435924489) (lf 3473751) (lf 5435924489) (lf 5435924489)) (node (lf 63225878437907) (lf 9150404811357684154414) (lf 63225878437907) (lf 63225878437907)) (node (lf 1744981) (lf 1044940129259290680) (lf 1744981) (lf 1744981)) (node (lf 66528306159701) (lf 990885382684278826) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 101165808402580) (lf 3539327) (lf 101165808402580) (lf 101165808402580)) (node (lf 1515689) (lf 105565599039546) (lf 1515689) (lf 1515689)) (node (lf 68725987057749) (lf 8117233999950018412552) (lf 68725987057749) (lf 68725987057749)) (node (lf 8255135803) (lf 111063023042616) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564815) (lf 15033720928) (lf 1564815) (lf 1564815)) (node (lf 9445602264933595545760) (lf 1135020364117164104) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8929278100447367282850) (lf 76969035464716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8658034753))) (node (node (node (lf 13356032135) (lf 3440955) (lf 13356032135) (lf 13356032135)) (node (lf 127555698237576) (lf 100066832859176) (lf 127555698237576) (lf 127555698237576)) (node (lf 131405532717255) (lf 1044940126843371540) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449927759) (lf 909834881834975268) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 3490145) (lf 14161191059) (lf 14161191059)) (node (lf 16443220147) (lf 8265006131814288850990) (lf 16443220147) (lf 16443220147)) (node (lf 121510330785941) (lf 945864786217418822) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664461525) (lf 891820483057057840) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14698373275) (lf 878307492130979886) (lf 14698373275) (lf 14698373275)) (node (lf 103916399583387) (lf 138550948364346) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135030266232520860) (lf 91268592222216) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329235005) (lf 134153036005436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 319523) (lf 1135030262339436640) (lf 319523) (lf 319523)) (node (lf 11953940559313576148996) (lf 123159664394326) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 747678904554389524) (lf 1892455) (lf 1892455)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 7084369465202851627036) (lf 100617059377319) (lf 100617059377319)) (node (lf 127007486173319) (lf 12818677855) (lf 127007486173319) (lf 127007486173319)) (node (lf 62129453998121) (lf 8117396136133673811988) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624270987) (lf 3211591) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 981877083783888936) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 12819152934) (lf 132506252353743) (lf 132506252353743)) (node (lf 111225898279995991998988336) (lf 134148204101668) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 93696104730988573316399126) (lf 9150548926545760272430) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999917328870719638) (lf 14764728412) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150697582724241866934) (lf 1098992666072973360) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121506840682637) (lf 13087752250) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980091067) (lf 8265069192104676802624) (lf 16980091067) (lf 16980091067)) (node (lf 123709890896033) (lf 828737105475076104) (lf 123709890896033) (lf 123709890896033)) (node (lf 1056887) (lf 127556637229126) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 9150449837458353291292) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754491495030974873608) (lf 990866691188293640) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1117024664621465768) (lf 8560280123490093989908) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 647183) (lf 3211601) (lf 647183) (lf 647183)) (node (lf 3288719401) (lf 8855446054063609479208) (lf 3288719401) (lf 3288719401)) (node (lf 133605092925651) (lf 860288695843356722) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577896691) (lf 882796793678037030) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 3219847) (lf 12282159239) (lf 12282159239)) (node (lf 1405158271937331240) (lf 8265006136212335362102) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 120410684874907) (lf 8117197971152999383048) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284712) (lf 107764085456946) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 188431) (lf 1116998271643877440) (lf 188431) (lf 188431)) (node (lf 1564847) (lf 9298276011418640646208) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 1044909887589253128) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 134154512400466) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617319431) (lf 3211569) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128457) (lf 7896134290838605381660) (lf 57727649128457) (lf 57727649128457)) (node (lf 1053955576127045770) (lf 12818939916) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930667) (lf 120952453464100) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10035389090457404407816) (lf 3440987) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 11289920815357025861650) (lf 102266258800686) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327135158341) (lf 945860937725395004) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306045013) (lf 107763548586026) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1269787) (lf 10469531676) (lf 1269787) (lf 1269787)) (node (lf 136902151184553) (lf 8265006138411358617658) (lf 136902151184553) (lf 136902151184553)) (node (lf 12839492374438441861204) (lf 74770012209160) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980598971) (lf 120958627840056) (lf 16980598971) (lf 16980598971))) (node (node (lf 4362346525) (lf 16107044931) (lf 4362346525) (lf 4362346525)) (node (lf 565315) (lf 119860592590926) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 7231871351402665394188) (lf 7047258181) (lf 7047258181)) (lf 17249050873))) (node (node (node (lf 4899020807) (lf 3277117) (lf 4899020807) (lf 4899020807)) (node (lf 10994736874783047434250) (lf 837761894499958824) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8191291231262545068174) (lf 12818186276) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 1098986069003108388) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 3195235) (lf 14161240211) (lf 14161240211)) (node (lf 16443187349) (lf 11677532206) (lf 16443187349) (lf 16443187349)) (node (lf 134705007206597) (lf 108858899685446) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513108) (lf 13153894448) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 51129237020685) (lf 927848737299611694) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260044443) (lf 12885491776) (lf 138001260044443) (lf 138001260044443)) (node (lf 794719) (lf 801715503818473480) (lf 794719) (lf 794719)) (node (lf 114852675792889672121417788) (lf 114362363281476) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1400995) (lf 756690504137375772) (lf 1400995) (lf 1400995)) (node (lf 125358554259650) (lf 123159932829786) (lf 125358554259650) (lf 125358554259650)) (node (lf 7986798631) (lf 9932406804) (lf 7986798631) (lf 7986798631)) (lf 3293443)))) (node (node (node (node (lf 1597575) (lf 3473693) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 837755297430192156) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575395639430) (lf 74773166325768) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751456828358694338600) (lf 108861583835156) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7453250302387237781643) (lf 3457353) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 113260972589096) (lf 61026049810471) (lf 61026049810471)) (node (lf 16107962577) (lf 105015306240048) (lf 16107962577) (lf 16107962577)) (node (lf 141303419314385) (lf 945847186716229670) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 117108525670533) (lf 3277173) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 9150593962542034059310) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 884831) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 1098993765584617520) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121508719730837) (lf 12885426211) (lf 121508719730837) (lf 121508719730837)) (node (lf 1548445) (lf 8855392024062220468288) (lf 1548445) (lf 1548445)) (node (lf 1153045214564941984) (lf 8560172030501967134728) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007727) (lf 115462277578826) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630683653) (lf 3260711) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128487) (lf 981870486714122268) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979639883) (lf 1098983321566609416) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255283307) (lf 11140382756) (lf 8255283307) (lf 8255283307))) (node (node (lf 11745222791) (lf 3227987) (lf 11745222791) (lf 11745222791)) (node (lf 7583703087) (lf 6863008546213539004462) (lf 7583703087) (lf 7583703087)) (node (lf 133605361377491) (lf 1044940128856637490) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 115459861659686) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416376981) (lf 3506557) (lf 12416376981) (lf 12416376981)) (node (lf 1515703) (lf 116560447045686) (lf 1515703) (lf 1515703)) (node (lf 9224371956933029609626) (lf 6567707497755597504520) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315186360) (lf 103366441533496) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1319055) (lf 1335368) (lf 1319055) (lf 1319055)) (node (lf 70922862534705) (lf 14630469704) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925351) (lf 6567707499954620760076) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 134155988795496) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9597689991) (lf 3227955) (lf 9597689991) (lf 9597689991)) (node (lf 101716168335497) (lf 7084333443002902364200) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929465358) (lf 105013292859412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639378441600868458) (lf 882803388063301668) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1204243) (lf 3178845) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 8855274920576303972398) (lf 12550824083) (lf 12550824083)) (node (lf 51132995510293) (lf 945863686705791044) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114419) (lf 1044932977064558640) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537361555) (lf 107213658587176) (lf 10537361555) (lf 10537361555)) (node (lf 33539064487979) (lf 12482838586) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733455517) (lf 909801896485879816) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846250171) (lf 9003002001051137835064) (lf 16846250171) (lf 16846250171))) (node (node (lf 6510092321) (lf 16912449603) (lf 6510092321) (lf 6510092321)) (node (lf 1614019) (lf 138552290541646) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 101164465455116) (lf 7315693605) (lf 7315693605)) (lf 17249018097))) (node (node (node (lf 11342520455) (lf 3440961) (lf 11342520455) (lf 11342520455)) (node (lf 15772016811) (lf 9150422822457658785832) (lf 15772016811) (lf 15772016811)) (node (lf 1712209) (lf 108864469516324) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 13556596772) (lf 16040943791) (lf 16040943791))) (node (node (lf 46731190509587) (lf 3342691) (lf 46731190509587) (lf 46731190509587)) (node (lf 134152768077972) (lf 1135002771931070510) (lf 134152768077972) (lf 134152768077972)) (node (lf 990909030104334484) (lf 1044946171204460618) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986896951) (lf 1098986069003108400) (lf 7986896951) (lf 7986896951))) (node (node (lf 85837127663781805736280076) (lf 1080959575597105187) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150619963546) (lf 1080969471201968192) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843423) (lf 936823494652854280) (lf 1843423) (lf 1843423)) (node (lf 139105067245757) (lf 13154222148) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10773348921001831055364) (lf 9150341751067296202780) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1026937276495052932) (lf 131956428636256) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 91269397528596) (lf 15638257863) (lf 15638257863)) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p31868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20e4423c2891da920e68168e6500c63ab411c8f5b03de01947a585f100a23b9414c88492005001602880631d5a01947a585f1003640b44608ed51cca190c00081ef03fe3d742e885bd0b7208e40fe882d0fde20e4423885b042a09e4002830506ba0b9479948c180c63ab40f785d11cca08e47ad88c103f940b681690611cc9419e1f7866120cb2234831c925121541860318ead03de174411c8200a05b399402880651e9620b43f7883900c63ab40f785f10472084c8168ed505323b92816cf5b118316dc2de80651e9617c40318ead105a1fbc41c805103de08e41098297050e20cc3fa88f507b2018402f81ff1eba17442dd8cc9199640b42d986411e9e11640b781d10286230470a505d8eda1b6a816c06100be3d746648ccb0d623ccc1b683730606050c0e841ff8ba217ac7328f4307ae01040ff902d106a1fe444883eea05b39942f58f430082174482e41ff83fe39942f58f43008207b47ad85d10b7616d4216842308623d4c7a58d9300ca10742318f4f0c8240b482fd04f040107fe73285eb1e8601041eb85d120be07fc1f7505f9cca17ac7a180410ba222443fc883520bb3f3c827c24b1dc940b641a87f9112239942f58f4300820f5c2e8902d1c2a413c1f7505b833a416602480aca0af116c2318f4b0be20164207504f8bd63d0c2f38f590b7a16ec2da8cc9199610b421184311ea63d2c6c98065083a0114235802b028603a2816c8350ff2224441687ef114639942f58f4300820f5c2f38f590ba216ec2dc85b51992332c8168f4f07e60fbc26784d9085a108c2188f551ea63d2c6c98065083a107c288845b08d6111c22180890a3e377c265804301ee02b40f081d0a05b17ac7a185bb0b6e413c8168458a09f39942f58f4300820f5c2e883f2a05b136426f902c9183230427084db205b3d5c2948f549183230448f902d0db61dac7ab503d9cca00e47ae81ed0ba2080c1eb85d10b7616e441688350fde1fe4451889107e640d426784dd09ae38547ab8f5501de132c28f85291e9e02243208448a0731c5409d832683ff40e47a7904f11221fe441a85d103fd40e681e85d1207222443fc883520ad40f60208e64a0730f5c2e885b5010a009400c90391eba179c7ad8f591cca19042118f4b083a116c22388a30fde20b44848fcf0c2e197281cc3d70ba20fcc26785b9004a00846648ccb206a135c70a8f55099605b482c8f4b084a40f481c5059804a16e401084cb0a3e0f5c2e885b5010a006420e845b088a228c3f7882d20af399482ac1ed040540f6212903d1b25413e1eb85d10b72009401080931bbe00ec1f984cf209e3d2c2118f590bce3d7426e84d71eae414e7aa90518a52132a827c4cf0b7216d4012802100321074231844f1ea6132c2168f551eb2135c2f38f5ca09b228c49a8888a0931a2424d41ff8126377c01d809d1daa07c482481ff1cc9412e7a584630839412600c8011046201ec0418d92a08f3994822c039040541067328085004a00448208e1507f23d6c32083db0bd63d742e884f909e63d5c7aa876b0a42406c7f98448a0833d6c2f58f5d0bd23d642e881ed007a40c441887f312164102821c0e302014106320865d207f1a34772503d82da147c00c8011010608c40428cc91996050c09e81d1012e02547a78ed507b607c4324903d1e8640fc2e88e65007211240ff88a3126a20b281fc02500220fea81ec64907b608c422488a30fde20b4732803b03e217940ff503b87ae40d470a8cc919960fbc01d80352073377c6c9808d206f050c09e81d0a06b178401f84e307e540ce26d80e3020540c62f18202a05f1c5409d8518a05b147c2948f5507ba1abc07184b0a05720cc814c90f1029409e41987f5102a0402812c72d0e621efa811c04b07f5408633c86a6a03f06fc0de82b30f6e0ca280ec67b0565070e0e181bd0a321efc25b86510b9d40662bf85a08d570f8c80c46638c02098418e806b0459197e33185a50cbd1a9635287ad0d55406e3208660a033194c04e8456a02f1d7c1bd40e981d603a40e84901920220e223cc68508f140561db82b09f931614342847c8f27060c0c780a903a203a47e447918f221ea43c94fc983ea02b40158183031e3f22809c12f067e052a808c58508f122664728898a01f1e9c34c8943201b2514488500b926a228a7fbc7ef1129001600280031fed402644a8901926a240227dc3df09f5401e49a8846a00b225c4525003800a00043218276a00304c40e84fff8fea23027fec5f1081d3fee3f889029ff317a47f74ff786be1ac416b48618fea218244bc7f1112d20ee41d893710b93fd6453884e9fe7228c49a8908909321241094ff1926e20ea7f7c3df07f513ee2f584fb07fd0ab61db82ac914f1fe44534849907624dc4244e699be639841798e689fdb24d441c485f90be24944254feb91da3fa648b880c9fcf04d409c802a9fcb04dc099802a9fc704b4095802a87a30ec41e84fe1816a0aec06d4fdf80de08b27eec86b128a24e21e3c3a9078d3f6e3d787ad04fa0ac27eccf4309a23d527ebc16102ca11627eac1f5003e170c1174fd3884610c46d14fcf83da07fa4e6c9cd094627224d9c7af0f52058c1be4983930626cc15f896e93070b1415d89829f9b3f347e78fd189262f027e7c48d09062f627e6cbff091e2f0a7e5c0671f9301ac0e84fc780960ffa7e2c1df0789) (ReplayFast.packedGroup 6 0x19d42e750db876a04bc19150d983b2154486bc5770f9a163c86ac72121a723ac495c92d125543462bb81d90aa2163a318c6010c61132636384c8a19f0f941ef8502a19b058405481a29d831f643c54eb98b061bfc85a87110a3538067008ec109b23ae2865ceff1c22136478f50c983d2053a264c0f90991431e2bb87d50b1e240c1e350c587c6194c2e750c38afe07a43ed859e86fb0ecc1be50c1837607140a550bf83d2167a85ed0b1217707840e281a6a17303bc26550b79d0e134473850b580c608b2859c6090c0a1efa16ac1f305a942c60f0814aa15f0afc57950ad87ca03bc26450ab8eae0df2854cb9114a60e145b647fb8fb21fea853c3e509911ff647287fc879f07d4300822887370ec40f3839b079d403605a83ad0cda1f4424990410d3221468068850a14b02d4152437f87660dfa851c3b30eae0dfa850c567093d0ace1db82b28c3f175c30f509f855e4276341867f0b9d426e0f8808704f1426684c8f7d08563dca84cc431084a3e5a1e9c7e907a5425e21885d707e1425680387fea1271ec43d4873ea1231f143ba508f82621462846c03b11213f7e0dd81c5029923e60f8808b04f122462ee83f2909f2394448484b837607140a9483d81c600f426d90272061205e4728816903321e440c480d8b7e17043b146ff8c163f7a093c49303ba1f442bb866d075e02d41ae88e711da251448b882510a2250c406891507a20a9406c80db0d2e1a6413885f300ae021c01786430ba609e4427884b11ca24943fb88f9107a00342d98215024e1bfc0dc87a702ae1d0c1bf43d18cda0ebc15f80b505450e761ce87dd07a1422e3e483c4a11315dc3e884930b211e4e054879300ce00aa843c3d70bba0fba842d007105916863f485a0a1071cbc39a87bea103022c13b4f8984fa09fc22c485b926a216a2d0c57f03d616820aac1550bc6177c7c441559cea176c73b415182a206f40aa507f81f213323f8c7f11115228e1d488a2a0fb00d41f7507b8126115283cc87b20ef251442850759be208dc6fc507391d2207649e881ca0e304c40a9506f8fa215dc335846120db1a64835d00d115141a63a987510b9d08ae0fa822aa0c3024c22b4fdf83ea3f7a82bc3b107a5414e0da80d8a09f1d542b0878ea08f19b415c8698a08319b410382a488f316140618478a07f024c22c44bb8eb212ec29e503d8ac23cfe1d2879093bf193c2e7490b8aee077c45185911207220c477c8f111dd23061d6832f1147077c1e44847875a081c33682a5036e0c5240ac74f02ba0da2400c3b30ebe1fee33a87be8ff315fc2b2859e87f716041d987610f7d06ae02683fa835306a40dd81aa8feb16cc82386608403176410047f3905e1fc649b87fa8fdf19ec35340058ba200147ac85e91cca3d0c0f68041040600147ac85e71eba20d43fc88910fe23cfc41687ef114617a47a18f5b207a377c1eb8e65008217442dd85b907e6230426784d720823d547a784cb0c82147c224808b108d1fc641a87f9112220c43f9890b000a3d642f48f4307ae399402085e71eba3d6c2e8876d07e6198482086411e9d07fe02180ac800b00146c98e6504a2240c3f88f4f0ba23d6c3208fcf10621fcc48581ff207e196a0ffc0051b26399412889030ba2413c7ad8fcf10661fd440a88310fe6200441687ef11461fc47a781ff1eba16ec8298ddf0096277c1fc50538ed63d5c3b2864107b602244ef8449014e147c81dc1730ae1277e267876b1eae13ac27c8f55208638523a0c1ed105a080239ec7410f561cf2481c0331cc91fc681d81ff1eba16ec2db87f107b20f747a58f551eb6116422b85290a6a118c7ab8f530ed61a2c4ef89d7112b1f643c447f1a07600146c985d10b7616dc7328f5b04a2115c7e7882d0fde22543f890531ea51fc634580051b2610cc2e8882f10621fc43f98903121618742d4865ca0a7415c231842b1e9541468318830a0970674056504189c6137426b8e151eae3d540779040a07700146c981ff1eba17448258f43086240ec0028d930126377c01785d111221fe441a8e6504a23f3a825c0051b26024c6ef802f013a3b540f88021003207fc7ae85d10b7616d47328f5b04a2190c7e7882d10621fbc3f988f51216033c7a990531eae41447aa83dd0d5e16cc2f8904aa0a316ec2dc84eb20a1414e3b58660a09f07fc30785ec800b00147ad50418b7616e426784d720a500160028e64a0770f5c1f7803b1bbe023c81d502d8b7616d420e4005800a07fc30785ed208240b2823c909126a23d2816c0051e9e024c6ef809d1daa190c0f685d1208e20c43f98ee512163cce346865c800b39948278004833f1dac27086da800b0014732902d1e86067c70a803d03da174410088330fea20542de85bb008e00ac06f804707f2133c080419f9cca07fc7ae80050b7a16ec8168f43008e00ac0768f330d62037c2e88f5b20c207f40778f55033e133c1fc41fd83da07f2830d04f1cc941160f69044833f0f7441688330fde1fd445e891f09621b6c82e851f0eca1dac79f8f5709f2067c2b8505f8c821972816ce6500820f5c0f681ff1eba174482f80451c2a40b481a505f9cca01040f6800503fe3d742e885bd0b7600ac460902d91221fe441a905ea00705cc08148c187ae40d41f98e1509ae03bc7aa48498c86197241cc1e1029d00168168f5b000a3cfc73280391bbe)) (q (ReplayFast.packedGroup 6 0x44ba89fc1e1022a069289ec16f0ec214fa89dc7b70a351a6e1b5827120291a5634d87990d2944e60eb91378fa60f1a89ac80f1105159e2b3911ea2671f541e3513182ee3832897d089225b41cc0bf512b8faa0f1c4818590a25304bc0a75127816e117a892c9150d31448e33591218806118248dc8851235447e0f2859ea23b100c21c511ba116020a88cc66b0d31445e4778918a22b19ec80a51138d0a4052888c6730549443e30090b4a21b17fc31a510b84e24426050828ea1973acc86551078bd20fda878c0db10221a6240fcfe9103d3ffe7ff888ea1cb072c0a950a5923e23a21e9c3b107a5427e4278828a12f042c0a7508b80be01840e85081801a20a283ec1e720ad41be0dc88fe9023204448d5067816e036a82ec7c70aa6163a820c67b055d40c643a88f2a03f09c41b5500d8eea176c3bb41278766049a0e1c1f703851e4e0248792835b152c0d64ffd87ae419a158c1f505613ae60fa8eb8908f0edc84f42b98572211a7f0c2c32019067e2ed819e9f8b178c82e4f8985724102485c3a91215121e243906e9c030ecc700494f8afe43c24a6c57921c9252e01a90968ff71d4c3fd4949875e42924a2c3a9211520f60f6883c91230f5c448493d87ae41f249dc649210124de3f386a6926b0f8c7c4492d8382407a492c3d91ff9245e01e903091e3178c82a420183da0802460c7d511812396021808285a307cc16841fb83da07ea1e4c3a907910a8e1d782a284eb07c413a427983e209e213bc1f104ed112e1ed844a91b7076c7f045918aee164218ac3ad062908560f78214842307bc108421383de084a152c3af05490a861d782a0888f0f6c2234317875a0c5a189c3ad06250d9e1d58366854f0ebc153427383e209ca16bc1f305ad0b4e0f982d2910f0ea47e243c587520f121e1c3a907850f061d483c087df0f5c1f743ed87ae0fb21f9c3d707e512be1ee84ae881b0f64206440f87b2103a208c3d9082112b61ee84ac89670f7425945278af2149a22fc57d08bd2216443888490eb221c43a4811910e20420dcc8f1037120864788820916323c445848a191e2236a407c8f1101d21e647888a0906f21e441b480790f2201a432c87910c90036472800c9177239445d480591ca2012461c8e51185245648b8914915f245c457489f922e227a429c91710a5211648b8844918f24b446348cd925a233244ec92d1139247e49e893a91ab24f446a486d927a21b247dc94511f51fde4a287f691a7251446948c9928a2322454c945115121ae4a2886a921f243c48f48e3921e238a43bc90f10ed21a6487886891c3249447048b9924a22e242cc92510b122de49b88b690af24dc42b48f5926a23d23f6c9350fd922f649a88bc8f4f252c3d34947929e1e9a4a1c9470f4d23fe4a687a691fb25243d348fb92861e9a2d9c8fb0b6523de47b85b291eb23d42d9482b91fe16ca414c8fd0b6506e641581b8904f20a40dc4825904e06e23fbc825037100363fb800c8fdb1fb4006420383da176c1015105809a13e41ff436587560d921b4c3ab06d10dae1d5836a8a4b15e429245098af61422285c57b0a1514362bd850c88c315f4230444587b61112224c3db0891110e1ed844289630f74258458f8aee163a2c6c5770b1943ce0ef90f2a1c70ecc87143fd87be0ff21e9c1eb07a542fe2bf90bea16b07d485a4fc787be3f1a847c583211d43160fb90c4a1570ecc85550b987ca42e21cdc34b073542260ee908891471f5445148f98c9223e283dc3e320f541fe363907ea07f0f8c81f503587ae40d2822c5df20891fe60f287f8902b0eac40a506187c641820d5c3df0355408e1ef90228977160425d501d876e407280bc3b3202d0abe1db82ae856b0edc15a447d8b0a11f229cc5810a710fe61ef83f887ff0f7c1ff43f787be0fda22ac3e308a9114e1f1845288ef161423b44758b0a11d223dc58508f50c961da832486530ed4194432b876a0caa262c3e509890e061d9838086f70ecc1bd437987660de2116c1f5045908a60fa8228845f07d411744cd87ca1332263c3e5098d089e0fa8226883f0f8420f451d8b06147228dc5830a3514662c1851886470ed41914327876a0c9a7edc0bb1fb50b960fc82e4850f07dc143441d87c2107220cc3e10831106e1f0841a88af0f8c22b445987c61162265c3e5099514562c185148a2f160c28b43cd87620f321e5c3b10795167e2bf859e8a8316042a0453d8b0214f229dc5810a7514fe2c0853e9faf0f8c7eb459d8afe16722cdc57f0b350e761a390f483c7078c1ce502f8b0640ba81cc3b52071440e0258ff88cc707d433144fb809a13ea880c67b0d510ac6113822d0c0a0ac2421c92d10853ae60988eb90299234647888d090cf24b443350ff80ce074287ec67b0d45380613d83789bfb37f470050fb902e248287cc0bf017600aa1f8c3d707e143de2e1801f045543d61da870b025e0c9a879c5770faa163a878c5630b3d3ace75984db09ae386a759ce2d09c63de2264c3e5099137fe75a84e31bfd37f68788dfd09c63aca878c4db09ae37ea877c551218d43b60eb838521d705640be41ad82b215ec87284a311a623544a2893d1036232c0be81ad0a1543a647990e782fa208e4438822a18f077c86350e582ba1d3c2518524a1c71d5c1bd45938aee164a1fec04707f943863008634a1bf077486b50dd8cee) (ReplayFast.packedGroup 6 0x4a941d983b5076e06ac8118fef001e0044009802d044e08bc11885bf0b82180414382e5183234646788c8918d6326c65e83d900b207b42ec808701c2003262dc2510401314e2e082e498a34a946784c4780660802621c45b209130661d983b7050e316c6288c191886311c215805908ae080422d882d1fee2492006c00d1f9d312e4618834988f316c6208c511896314c60c8c43188e0f640f980e100b2022c100800d801a20d2953c2e505fd4a961da83b72547182c037822ea5433324690871f1a314a7e2ef905520a2406a94ec5e903554a6e00c80aca53320b4418900b20c6111c245865ca52f472c0be52958bd24412949c4630d554a46294903ea51f019420f528d81161924224528b8112029a944d02720a94a162f59284a50f1aec37b528589ee3f1a941c3b3076a4a0607c86c705c949fe2f48fc68cb7418c32d485f8002000c13c885f05ad49f6294857090c71ac4070927d05aa218c40b8100a4fb0cc408090fb0db149ee2e98f32a4f30d7c84dc643213549de2f583fca4eb00f4815c10120563f3a939c4230be2187a938c5ff083d49be3d787b90e7549b682a86d924d7243c4195269808e3fba933c5e907f9499635d90b8a4c73fac915526186a6046c0a7525f876a0edc92ec063044d471624b91c4a4b70eac3a588faa2bb1f4c0ed82c522b949664428946a4af45e47e7525583ee07d415752538fce0d52928c7df0c5a1a8a360c6c50d81493e59b848f165949363a58776a4970b8c07d86bb05fd47a601590f923d1492601e81faa48f4054159827f0436173a922c1e90262167c3d5851aa4871bec39052418cda124415f8698a47f07142a051b1817246c291ec131029948ee3d587b70d45117e0ee80b708be164a467c0b7119e232445788e708c21e6491543cb83ce0f2a91cc033049a178c91bc07d0fe71fcc7e7523582de1d8429e50a58f8e4292919c7e10e7548c62b287e1223d48be89a83c886d305643a58368a45b1f5491551c983ba12248e4522b83ba123c2c94d958e0604a418a435786ae3652914c55302fd489e41b882a9b6f3cb46db82491d25399e1268e589b2b1f8c82b4d799af2365473382491dcd365612b82511c9135e66bc8d9504963562912cfe500560b6c19352239fce146a896c1d902b6151c896858ea4431bf418a51198c2a446290fc6fb0e49487607b80f303a1486e25a8502a433459409782ed029d46365568a79231a27e290bc1e50aca167290ac3b302c60742909c7a90d4d484634280c308f5483e5d78b8109022e62899c1df226545663a791588c73076c1e887d320ee21ec1e446378c6e16d431c505383aa203c4109052a41b3fac06c49358d0a444c06182b3126a086410d841f08f9088605f82210565042e08581190055209e41380d8a2ef07748bb80daa41712d428c520980ae0852903c49b23ef1a148fb520583960caa901c7e90b3d47b68f6817c88bf117c900c8af11d947fe09d851aa14b163c8528774a3fb02dc05a8b12a3f743e415951f987ca0f8c29d51f781860aca8c0c163034d425e84b815302a204647f1509780fe02047f19097005522b68c088aca3eb05a40e851f380e6036a8f8c7a90f5a47be29f81c72021207e06d881f02f925064a0817ea3db208443951eb840a25228f4c27d2029149e1b58527114221ca8f3c15b0a494696230845f0be2469422451e5880210e28f1c4b5205d478613d91138186444a8efc807112547767fd888aa3b71ed43c751af876646ba8ecc045211600aa8ebd0a50b1d475602383f8a3a7181c20f512b83be44aa8e8c16f06f9473e46688eaa39b0f1c0bf91cb9042220a8e4c0b701b1471e8bc83f0a38b1f9480c51c38fb21fba8e0c8e70b25159e3ed8566a37f09c48c5c159231546f60af8161005546ee098851aa3170e248c548279fd2209a8dcc61700f643c28dbc40108c146d63ed87570f1d46ce38687bea36319cc22f51af8eb60df4360c6c10f7d46b633982a2a3573fec41751a99fae11f28d3c88311de164a8d2c8a71051468e3af837ea34307840a9519f8eaa156c3c7519d905a4152851c27b22b6071c851519b82b20e140bf519987161f241e3519783aa464c338c3890ce1465605a82bb01b1464e2a987c70b21464613d87a90f5a0dfc0e3915aa31f23b448a8fe911ce41dc16180b50cda411c4a4824501b5049e15f8126a31b05648c5c74b06d546262f583fea003160c8005187923e21f244fc89f11d9461608881070055460e45888fea3032334286517f8fd20d5234dc0af036a1a6a8bec4b5211d45ee02583f8a2f320dc44951779fd6164a8bad077101145ce0e5814aa2e3156c2cf516f84fe19528b6cfe5065145ae05c8460a2d31d842a0435583ce0d5482b51678a8214fc25a8572a01b100c380c70302521432338c74b02b20eac2a987c703b215dc47388e910d6207448f836b06d205f40bf87770eea403404386430d62038432e8909200e216c47a827705aa1c0433888faa2cb04bc19351278cd6449a8b1c0b708c210ac34c5161857602d48ae515fa0b20a3a8aec3c7226a03628adc27b202925064118940a2b305742935157850e0a3a8aac1bf039605328a9c12f0651414e829817ea2a31804115514f82ca14fa8a6c66b08bd452e03d80daa293182c20f514782b615343a48526a28b177c8a1d04522834144330512f83b2))) (q (q (ReplayFast.packedGroup 6 0x4c06f801b107a08c4815483d808200340809029010620cc61782371f9d04160209283001a32341738105046620f4654410587660ec47e78897106a20cc66b8817121e041436d8389071629d2646c041250608c47e788971066243c6878fc505ce335a642c4d91a1131ee11a902a984f037c6134c4f85d6348244bc8971f9d3096654889789b6038c813461f8c3630842e382ed0c3e313c61f828c8c3f0ba400680410c3e248c41b8fcf10b308cc11a8ca08c3f315c17682e9184216e42e385c105e24a0c164861f112e1c6461f88591936336435686db0092010400681ef11e21dbc416900719560a64612893b199a33140ce8c69812602b2612c00d076e0ec41dd829902362baa42cc041001a34a46128cdb193a08d47e7883110b218bc3448cb507760a641634c3f87660edc1674897a5060bc430f8c210d5a1b64690461f9a42135c684461ba506003411c861b008231a41788c210d5a0ba41008835106620bc3fe890f1ff6187c44b8057086201f230fc00d0be6183c63d861e912f30bc61f88971903135c36c4c7b8846183c006820504d231ea63fc71f0db131ee022808300ca33c2634cc6b0c360104006823904024a0c6848835102e038c26c81008c37003411c81fd106620bc4878ffb19ce31ec673800d0be608e430782050f7a1ebc1d8861b18d233ac17782eb19aa330c3518ca304d20eec5454c69a506337c38f86af19860b9c1748cd518d2136c7e24c7d83fa31de828865c98eb1a4430e4c5fa00a111a629c6bb214d31463b8929e984b334c1788cb6801b325c612800c9877067468a4c398b8e0a1a613c0e307660ed494182e50d7a344a612c3b5076e0f3c1308263059b07340e08152801b00341668c250bb2175c63e4c2599ca179464642cd992e0034166461fa542187a611c83703f930861d983b5129703b417249058a52131247bc05900f9225e61f871f18491a3635d80ef09ea429a166c2cd254a225c66e8ce518fa339c2f8868d184e10ac1288033193e3f3a346d2a519ba17c492f825f0462328c661868d0e3e07f48d5861a912f0b344828c511a32225c648804111ee30ec92f825f046233447e7871f105e3fec93948f78082320244bcd1919121ac41d983b5076e23dc1188251044e08a492f8897003216fc321828718412416166894b191a349465f8041250624146118d0c98570684056494ba54a252c63f8cbb19ea0104941890519de308e11884d71f9e20d442788909297108c6119283120a08c44a58c911a1e010426b8c1da38e3f3a4a5c90504624a0c21185f107ae0ecc1da83b711ee321435784d7129608bc2df85c105ca0084076828718be31d401f81f10c86427c1f8494b88460f5c1d983b5076e014400c801b00c60b9460e85c712960a1c4448c7503e230e2482c3b3076a0edc11382290036314a47bc041256d0b3695283b3076a0edc16688f7120a308c63b801b00c60b942e086bd045233ac67c8c3f192a08c401a8c2a98ef308c1da83b7044e08bc11885ef18ee31f467381fd193f20bc7fd861d18f71a346514c7787660ed41db822f0b820b94076822704624a0c63b8c911a1e31c4020820109b2471a63bc3b3076a0edc11785c105ca03b42f7822704624a0c63d8c8518be136401f83f111163fec30e868d18ed31ee0208ca50401308e95283b5076e32e465d8c7b1982010461182270462080411885f1105e3fec30e868d193d308e0208063184632061288c2ba55e3f3a482c3b3076a0edc4828ceb19721af417282ef0042006c11785bf18530a1c1464905a54a108c2188c7f197633e467a890505de30a4956828c91ef0ecc1da8ce5191a34a465f804125061af417282f11a1a037c63784d925110b361668d18859f024414342cd859a0b3c6708d1d120a23da614c04119024a946158ced24be108c1188ca691ef010495288f70462497c9588c291fee108c44483eea56f108c95acfcf194b20d442783ee91ef010464092a51f9e20d4417884f1ff623dc3468ca508460fba47bc61d084633c244bc90500820f5c64081f311ee20ac44b8837256208c410052b1a54a0ed41db82270452497c02880190b7e30a461584570846116c4924c81a54a0ed41db85ef0be208bc0318c28920b190402092a520aa20d4418884f20c60fbc32e842325690b3e16692a518fa307463f8c910846497c2f8823118ee1a3430e890520c60b3c82f8c80859f4ab44248c74859b4a941d983b5076e4ac41188251044e08a463e8c7f1922014400c85bf0bde00d4218828718ea0b34640845708b624947fb888912790b3632183d703e60ecc1da808b07de222447a87ed059e0b3459552b1a562314295ac68d19494ac69588c88a56716fc11752af806a4aba958c03304024abe2158059106a1ff403e52ad87660edc680c653013a0a1a653cfcf105e329c7fd868d0c39312e62584ae987317c41ec8d00801b325c952800d0ba217a42f583b7076a16d41148231045e018c1d985b700320a1c2dc801b05ca30e40288d1919e20ecc1db82871936322421580331a4207c42f883d9255a08044168d019fee23d449286490c86116c22b8d00a55b1ac465e4c39987e30ec6148c39183a3084611864307b217c40f686b111ea4aae41681fca093190c47a400d801a4122954c649088d41269348c32801b003464b4c19858a0afc573400d80e6) (ReplayFast.packedGroup 6 0x330e07784c699830f9483f4cbf80ca106a65dc76102de0dfa41ec6410bba20f21acc1e706b2415a65cc1f504d132de0379148996b0e4c8554cb18fbe1cfa654c3450651329e8ee861c994b01741094ca3816606e2650c6330c6a19e48414c9d8c02327a64cc82d2089325e0448641253132562ff841c98df1d5429c4c5b8a422f8a255c1ed122d067e329845880ef012c023804d005a00442f583f50bd201dc0cf84db1b6a0044016819f09b612ac6f64c4b874a0a52623c2571cb912ae008802d0956067a621c6411026310c32e49258eca197a255c4db095518461478295071e0a1a255c0cd1e4d067e7188d4d0ba237240cf85b70ba237dc2558e228b6715ac0b285728957115c1288fcf105a3fdc22d8ca31c3e033c2318e26833f38cc6fb8641011209447e7882d106a20c4805880520c6204c22480cf014e1974330845b0a3e15240b986890eca126c2b88e2880ef16e42db85d10b6a00b40098011001e0f742508c97033e16cc03b8dcb1b7637340f686af18b620b441990071fee22f44878fc51b8218446e3864111ea17c46e2841f0a0e12ac6df89251b7a23e4817835d05c924962dc801306da40bc172461188b2115c28f845b095a328c283841f1b8901de03b8e328957094435780e71896311a03bc5b70ba216d46fb8c9904a23f3c4168ff7124a38ac03b8e2508ae118c22d8ca31c4101de1288fcf1062418c416900b03da0f74044864100ee18442558448924b09447e7883120c620b40f683dd0d5e249471186118c8223d432e86111775249635782511f9e20b445e8ff708b2115c28f845b096212b40038507083e249470f4813811232822d9c5b70ba2354469d8d531a561abc822882d106a20cc45e8805121e1b6c36c8fc50eca1dac38f8d431a9e35041738d3f04e6147c22c85711a8e05cc945419f8b6e17442da802d0022003c63788131ac61abc07183dd03da067c69c8c95095e12c4283851f083e11646988d330be2190429085b31a6e243c81486db20661d9481d419f9b661abc0719045105a20d441988bd102e243c25890330db6067c28f81730eca15c46d748138d5e038c2db85d107ba327440981ed04a23f3c4168835106622f440b890f096240cc36d851f02e605dc3b284590ae201dc7d048138b6a204a651c5f1085601642074ca18c82111a409d043102622f435780e3095e141c20f8e7b08562eea64ec6af01c6374c1288fcf105a20d441988bd102e243c25890330db6147c0b987650a9a327264fc319045932762b88dea98df37b46da80e30ba200b41ee8c991d1e07b41288fcf105a01dc6378fac80ef02243f68077177531be5dd842b1f4631bc7cd4c9988662eea492c42b1249325e7188fbf01c6174401686af1f7a3a2c0f68c95122e12c441a88330a3e205c48790330db6067c0b987650ae23ee264ac1ed118a20dc48b4c91a04e411240cc8c5020320640804c858f621eac63dc6f10f1531c604d809d06fd31be2db85b508c61074632c01908ad217e01c80331a5d0de6140816b06f1084607382d704224152168c85f0b4e07f4416900710b60b4242fc2d310be218441981fa909b00f41af80e104f221348038861105a0b5c2d3905498c708cc7e74c498a5242e2168c2d305a216b400582788b470534132814e820b322467085a30209187e61387248b47179402084cf189104160828ce08423216c41641a1834220b47e785a70b460b5441d821083433fb442d861e820b041464481a118ad082e0f7820904164202627d1990fee21ea0d0c2750342137c63541a184ea31ac68a84e3189e17940208c631f9e20b48038d21034200340f7878719560a6449d8c8524fa33ea631c00d046608d465a82f5194131760eb91cc989f0a2464d4c4d81c2409a139c0e704e530fe2f2804120a909d62f28041189109ce35a84b0820b336462b8c89020a338417d8301197a01042f290551062418c416885b200e313c1398c63187e31c431d85b70b8e31943308f330eca31bc39986f684e70d7c626827504e616b400582d6989b31340064c4f8082179482a882d10b6401c00680e1189e0d7c16b85ad04ea315614c8caa989f01042f290551062418c64d8c3f0c7616dc2e38d1d0cc21d9437b873319563ccc68c4c4d85323192624d055106a213c1f94c418f9e1c941e48c27910a24ca612c2d710ca20aa44bc3b3076a0ec442cca1b165e0e14595461f842216ac16a4105820a322230dcfed0425041608285e519c10416941800d0c36187c6708041020a315462080e309b2216462e82eb18f6313242ccce10c3e186c0828c41250631540208897001a08cc6244105a506003463581051a1a2164612823319613096020889690b34a0c68684d901c601040068d2905d631ec6674105801a041438c8c25184e08cc42c82eb1969309e9418c85184e01041d983b51f9e20d440b810302e630bc17286bd1a413096020928307660ed42718c251f9e20d44198817121e1b6435682e501be400c6174c25808200340f78233184a245a082c0412506003408284cf09b2138c68985e70d7a0bac37b8cc70eca08d47e78d0f1062418c330863b0c8630fc64c41058082041442c8c4f1f9e20d44279034991b0e7c1814c4f90b20104613902a985f004c01080ac90b32164006483d87e6419432e4105989e010494183b3076a041435686af05ca)) (q (ReplayFast.packedGroup 6 0x4d163e186d50e494d0e24288aca6834cbc2e7533f9c36387c2128d4ca67b0d4436f923283d707ac1ab533ba376480c846533982c632d299bc34f21194cd610c8070a667184c97c53318236054209cc5190a2a04e420e532f87ca0f8428a532d83f20f9436385cea6570cfc8b2532985ba0c9a993c3530e754c9616e9164a6471d3c0ae85249cfb39f42128e729d8b177c7e74e61816e22b2395ce61049608cc76244b7896e423a393c72b0f2e1c9a87dd0fb04a635e2579caf315e94c861ad8cb0a63f1204572531d82ca069298dc34f04dd4c6636a8774a5a72e2409892d2a62f03140e8458d890207642a8858c97bf300c5e3848117bd4c567d48f7708463e3a926c0b9115b04a44564af395e61b5457551d7a3ae4932456c4030e0622b26b9c24b046635ca989c71f1f514c461248e8a9c87095c11e82491c854c3e36a84e4a61b0cf4981530b8ac2453a984cb0909122c02983c4990d4943a63e685928b1b43a42c653058042006c062530385b240e2980c34b20f941ce094850a8b1f41cc2c752ff8f8e153c2c752fd85b20c0297dc1bb0a7922b64568460a533154c1c59298a5f30cc492352f79c36387c2118e30a5eb085c19e82689d0b0b6465a4d9f9ce609246cf4da99b52095c1258d609b533a141248da89253247c49452f38fa2164a978c867062942660db84609c73426471c52ef886210ac73646f58dea17b2976cf8f084a3dda975c13b06514ba60208fcea5573fb4955461b8c3620b2973cf7f08463e62972c6f10bd94b8e36a872aa5c3123c3e692dea56b010495a465b8cb620c296fc1dd0b264b767f580d4994b17e465252db8bce0c0a96cc6131f51215e42b882f1f9d4b5e6d98f7f084a3e6296ac47f203131ee3d987ad18f54b4e200851a8303154c8a4907303014b462718274a59f107405f82aca59b4a9403786851ccd4b2e1b682fea593095411d8e42a58f01ac11652c580c21472961c7cd24bd4b066b18e81085e39c2952c06f045535566aa823f1acd3f4e6b1823d1c7d240605d92a4842717cc10989010c3938e66d88fd31b39387670e88e11c714afe17785eca57b0f1466eccdd10fd4aee3d687b70e7d398e0688dd29cc33a2c11f8e3e9ab339847318d58a57307a480c52b79ac639c42128e7a9137232444d4e63884a398a44fc89f0b254ac60188d5aa55f077c92f52a581220ab2950c4030a194a2e0ef928aa53343cc48187dca5171f548d387dca4fb487426652738f5a1edc39b526582360c0a92fc8f70b25495e10b8ca8a48f1bf4394522980ca32523f8c7f1127948668698592a427058c1be520d9256244a901c0650839329e65383ee9ffb19047fe51ff8206002c05351f581c2350a64fc5b90b6a0c6464f801b05c947a60af80fa8f2707d43c94deb892237aa63ec5df18f9084635a8210992300e464851dfa4aa47a28eed09d248d47363d992129ffb17747fe4c7f8baa31fa8d6c5dd19d934be01f8d2e919f1214467445f8912117a8d5c1d92451466e19f9218a2c3076c8b04dc783ba371a8ccc03d1f9d465601d83f2a037177480d4639858a18e28c9c1db2329448e24191229f130ebc7c451258bca44928bbc7e720ad38a609b8e28995304bc654485f8082217a1b4c38906d1458e0eb9198a29307648c9508d83d241c249dc7db129d221e1eb908c83e307c449d47dd8faa221a27ac4f524c90e6e3ee839aa24b01041f74951870e0e2c4a85117802a005c86e4cd789b6335a87dcd79048e09546b3509f953e12245535089810e190c13b50858a52116283fc71523fd41262fd85fd0f7d410e2f49268a057157c8154cbb84f632ea81dc091011a4052819c59124021182815c4b5204f059429e41e583ca1672802c5c30b7618ba801c06d08353e867d0842f08523dca7d0cda308423672799c1c5037a0692733c603083938de3de87b70b0604e428d8e3380d207425ecc48f090a2f62715c48f09222ffa714c21d0651389612982591ccd38865cb848516f937966f28e21019e034c6ed4e219a6a03446c14de59e22369c0668de491c313742718e36917f238445f4deb8cd602dc4418881101e22c448a916301b5373633e85ce9b971ecc8084dc7857e02d4249920d2111242e3ea890a9b8b02dc245866b08c137060f592029b7f1af437b4dbd813614c422c45818b0247d21acc7e306b136ee376873c9aa30d4c0a74d4f83b205fa6a3c1d72335335e01e8cd69a871ac416a4d418d76133269fc7cd2259245e0f68917210a24ea44cc899106934e62f58fc69a6f186436c4d33808634c604880ac9a5f13641f94c25a02a08ba3a0c1ed184a23d40018740983b010460e4c5b89a2316a695c057246d31d62ec824b18e9251e0f885d32091208e41189469a531abc36c4ceb88ba33aa692cb59057e2b4a689c3f323be029a687c85b05a5207e0ea881e9a1b402c40942138be6015c122821299f3077c3ea83c9120643ca67ad18308c133c624480b722ed33be2bf8585093133b63b8901a99d701742fc840e99af1abc66b903291ef434c3944825919a20923f9c7f311ed339e2c18585197d33962e384cc820304044494cdf87461e2a66ec92b0e5133461628cd099b7010492b83f299af43ec36d4cd5864e0ca416e821f0b9d334e05c91ac99a31f4c33581db0916333e66283c8999b445c34c4cc78fa60f0a662d1251101) (q (ReplayFast.packedGroup 6 0x4c9433c90dd09324e924c5c7bd0f764e4487f822e930f12245ee4979972225c615d8b0c92df28dc15d8a1092db4b742c8496b8f664db49c190dc91ef3f8c0a947978f9a23da3c4c48517091a1e13181528b1f03e426544e78ab61e220d9c7ad06aa06ca240c12f272106ce1a787b70d0e18a433a81b3264a4d4c8d5911721ba0b3c012828d073e02b222fcd31051906ce3438b1d03661a1c314860f0f661eb422f936d07423b043c7828d0d96150c0fb90dd132226b456786fd21bd117e2fd834f0d0e18a40d9845f0cf21ecc33284810f86139c4b88b7d165a266c5bc857726ca0eb437e90dd11ce23ec92d8749169a47445bd44e78bf60d3c34386290366117c24086790cea183c3d984e70f2e4dbc4b5858f0dfa26449578a1692d728cc4d68bb28b1f163c05a87c30142123c91592df11d601cc49582670e423f5436a92af14591e5e33287970cca269c9578a2b145d163e4b792af140d139e2fd834f0d0e18a40d9845f09021f0c33c80a10cca1edc0ea84e7166e493c5608b312456154c05a937111d640cc96f8b35118e1004212936f0262147459984a1261d139e2fd834f0d0e18a40d9845f09021f0c33c860f0f6619941d686fd0b1e02d44b5936f09ce26ac5cb89ad173a43742be86d50aaa4d443908b57124e0e3c5d588fa92d7139c3cbce211749139e0b987c30142123c273458f8cf219945778ae926de2bac57990d8890319e405089bd17622e0c57a8b9b255e1f3424080b509cf4b7c039826716fe08ba22fc6790cea028433287b723fa261c5d789bb17022e645db920f03ba1f1c91592af21ba2ce447588e711da28dc9b78131118e22a47f485531742118406a8401084a1474250932d0d76139c07e82fe83671a1c33c869d0c5217ec30787b30cca0aec4c581b326da0e8414681f721ba25c44b689770b1e02dc242931f115a25e20d9c6870d3a1eb495c85fb0d0e18a434e898b0576183c0508afd0b1e4abc0d9845e8b1f0aec4b8896d136e25f222fca03141a26dc50441b38f9e076c33c87b30cca0e2c9d38acd12d62b1c2c78d3f08be06cc0ab8acb087a15044b690dd158612043cb84bf15912bf65688b2115fe26de37e8331162d262e15d867901421ecc3d6898713164abc86e8a1126da2c9c95c838b0f920aec57e8b13090a47f40ed86650f6e2c7c4db8553253644b409884011cc22c6a343c34f0f6e1a1c33e93ad195245948d58263059e0a341768150a75b0d3c9c585fb0c5e1a1c9d585b90f7a1eec5bf8c2f045e099c02180ad017a0244047828d206e4a9e1c792a6a7570e7c0898302a75328d415f8a06a3571ecc3db838f05b246ac1be52af8f664aba9d3c6fd06624af29c1c3a118f54d0e2498b8ea55f0e7c9c18bb2a5371f1c8194b1783ba2c5a92fc7cf255d2c5e3e6848f24bd2b3e4dd82bb131526de8fe89b705762ce45cc8485170126de8fe8acf15fa2c4c9a18b16930f26dc15d8986933b2dfc20e497192e20aec4ce4bb3873e2ecc1465213892642be58582bb171d2ece0fb82cf2426173a5d3c4251f352c7634e87ad25712bee94d8afa95db2bb415f82bb174d2c5658e82c5274d2bb657682c516292c7e58f82bb175d2c765d682bb16392c8e8578bb305762c8a857c2c5215d4e9e15f8aeea5370b1415f8ae48047005401180ac96ff003c94d4afb95f60aec5bf53a58c521a928e8c38f23a14e8e1d08294a74300e4762539f9e963d642118f42a3af154c8eb539d871e0b641bc42dd8dc60b7417e539b873e0a529ccc09925d9227e44f8438a72f010401e8e1aa72b1f3c1e25393870e288250fc387143d4af63e792bca72301ac9bc405980b2015c75d538f9c52489276cced905323b0a9c6cf6d1ec210c46cc52ed8c9a0a1a7d0cfa125da369a7d4cda71eee10c47d4538b8bce4d229c4c60308314e0e326828ca6db0e843718ec0a4474cbc91149a983ee0a3a4d3c9a9132226744d3936d12dd06060ec81808d0f1ef43d987bb0f5a41249a485b70d0d2ea62a68bf69457281c5158a1726da289a5d2caef174a2e5c05c938296732e045d48b99115a2ce29c2c7bd0f661eec3d69384a6f31ef43d987bb0f5a4de29c3c64b08ad4e16137826b068a4de29c1cb7d172e22b459b53818f7a1eec9bfc08f011a07429bec04d09e60ffa9bdc0690839426637d8403213214329bcd0b3045d4da67f1936900554c7e33b86790f6e0d3c99d4e61897e1472574cae915823984577931f15d139867308aeca17b0784089834f217a069c040807f02be058401581f905f532d616c8cb523570714193458f8aa6163c8d553778a9a2e2a5d5c74b0e922d5c8e88baaa6eb0e44909c2e1242523de87486fb11ed4dc6240840326e2164a9b9c5fb0c654dc6900916aa6df19dc33c87b7096e04c4997851b21ba007420e536d81721204456536b86960f4a9b4c10902954d9e19f9324a6cb07742448592a6c709246b7536183ae0e2c4a28c272689474617091d0a6bf0c9c192813704554cc61a79330a6bb044c0a8535b86a21bb491953598dce1cea9abc5590b3d4d5616c837ca6a707d40fc8324a1a7434c3934cdf8f661eb466f5351a4b61d2c1c489390ee94d3e46a8942a69b15cc7dd534b8aaa0da41c4815923d94d262fd862ea38320740be4dcd8dda1cea467c6811b991e5e05b8403119e118428688a90f2e47029a3c2e106f9) (ReplayFast.packedGroup 6 0x37fe38793669b5b1d6c9ba4da18eaa4c2a25bc70d096d366e38a92ea9b0f182c95241c38382070a650c58519412e7624891b896371ecc3d685fb16361e2a5a2c06525892cf65ce8b45167a2e425a2c32f066a2d126b9c32f167d2cf61998b2e96371bc458d4b2d9d4a08d472c4a6d94da2cf419983351659181630292cc967b2cf41978b809aab11a47334d5384723a626a7ceb5046a39c2692cee71c923a646928ee09a973bdc78884211e0135162fd85e90c6534fe12d884310fd335666a89f89a632e3c5b5838514a1349611c8a0c99ab29e41c28a8488a7192c2294cc581320dcc07a8170997309d47be4c9180ca399a63dc14103a1316e72a8f2304723a825dbc06316692ece0e2853c976305ac4cd4baf975e384426e8e02975f138426f8efe97570e847604b69870a2da211fcf59047e3ab25bcc60504512bee13d899a95372de457d4a6d95062a6c1988a6c974b0b648714ba19bfe3b1a5cecaab150a0cc45374b9b9b12094472d4b9981c232425cbca8512162a9a538ca8914e20cc455c4b7b81164aa25bcce431ae635525adcc3f0bca01048e34b579d663a3a5aacc3f22f244925a9c30306320c025a8c5e31e612ce62ee85d71d252cde2ec85df0bca3e1259ac60504552cce5998d451a96135c6a94b339666138c26c8dac9667368426d8d9a96633bdc79384e31c112c9e6c3824f1aad2c7e35786da963b135c41e4b1b8dce18d258ccd831d422c4e11b8e5496233c0477b84251b052b6e56d8f1095ff128c78c4afd9e02360c2158f2295f7360c79182451d4103e607c830095e7360c72a82511e452bbe6c98e65046e3ab2574c33516ed2b863d987ad0f1631ec37190dc95bf273c24689d48d8f10647338a170d8e14b471b4add8c32185c6024adb9b0610bc77b4ad98f5a1edc9ac4ad59efe3f0426b8fb48d8f399c50b801b0995163e363858e95a700f46a24acd85f61e1c17f4acb8bba0552564cf011dee108c7914ac18fa6331489c47bb8f7a1eec55fd21d098d28c637d92bc945f4bcc3098ccc9457184c34c4a178f6e180c09c9388941f1f4c1e44a0d8bca4ad2503c6e7060526e67908ef71e0a316c78c49b7a34e228a4c8cee51e461c7c793498b83be1f542c989032265246e48d913693030cf49a98cd492ff0bb402745098df614221cac27b02c60e541bf49778e92056c2a6852492df09ec1c7828c90e30e843d987ad0f164e0c371909c90db4524818918a90a7482c2b747dda54e0c0a38dc08104dd0d561d2904e854f12dc9a041b383661ef43dd87ad069e0a54147838f0c9a0a1c9cc8021012a0a9c0f481d1025e4e444db8267206e406434e938b26920bfc2dc82e4854f06cc147864d052a0e3c143802527323404138838327460d3c9cd89a90f5a0d5433287b713721c6c3ee86890cf225bc3e1897707561d2c4bf8a33159a2bbc5cb918b0afa21c4436885312860a9c37e820519522b2a4bfc7c30cf21eb41aa87b30aee25fc47389810a86154c2a2853f146126060ee8a070b2125fe3a587c30cca1edc435925b23160d9c37e82c922ca285a4bbc7c30cf219dc3d683550cca1edc5a88a1d16ae2b4c2be80b7091207542a983af0b2240cc473840120ee0a9c1028ca904d22ca431486fd1322173c51581311cc11f7658a93a90aa634948c5815910e623bc410914901a2353a38dc7ad06aa1ecc33283a90576076c16287c912fe19e44b787dd141a2b74588918b0e9615f4435886d10f624e44a193950e361dd42a1854d15911f7633c86650fba076c98489770aa6282a4bbc74b0aee1f244c547dd8cf21f240ed86650f6e281456c8553016e12242c8929b11e6100444287dd06622afc0978ad50a36100c56d496f963e25dc4b7497f858a0aec58a898112fe283c56f8671231605642a99149145b21cc06888211a9d26e63d68355136b2e4c15d8b0e9317164447388e911e6496c48f88850eea1c6c3ee49898daa153c85249878aba447a4c2c05d0429260e680828e92ef25dc4c3914892ef25dc15d8989130a19c45704977936a26e43388b5a83671eec3db89830cea19e44bb80a903c206cc1a2812f1c5203145609215031225f6167828c836725dc4c181b3131625f44db498b930606cc4bb80a9131526464c88b52931707844db828d1316058c976497d83c202a40c4898a92ef06cc51681e9130625dc3d6835512f928b60d98a2f004a28b24c8cad3016a2d344568b5092fb25f44c84acf8aba453a4bdc9ab057625ea4d6c87b272925f64be82bb13592b3605b80b516212b2e59b82bb15992b2629f8b18958f4ddc5c94ac18f7a1eec9c09316945f2dfc51780ac930706cc3d68355130625dc58a81e9145928de613921e945f02049c24a2d8f6e0d3c98d8cb9136e010c0979381271d26ee7a993131f59266e1c7837e92ef1eb41aa81b3137619e450381dd13361f342c380a10b2623b47f4897701aa01cc98d4a2b91f6496c3a48b5492ef19e405b80b512ee2642508c1dd21d1281e2448b0105762e124c5c3450cf219dc3de87bb131609ac03f8141262d26f60ef859293771eb41aa921303ba266c3e681b30b2626ec4768fe903ba028498d807301aa02d458549bb9336161c0d987ad06aa2bec24f92d8936f09bc134806326f1269e137826900fe08ba4cdc1b30b0e1eb41aa8b23159e26463db834f263609a465c807f26f2))))) (q (q (q (ReplayFast.packedGroup 6 0x223464540cf89c231b203bcd23019e125468f85e91a361744219820100ee155c68584cf09d633f468b93ad11be319a100c433084e174425682011916155c1fa8c3519e6342c03284cf09d6345c62c8c670072238c9d44557a3aa30d2100c5d100ef01dc35783f9099e080464544ad8866109c2e8917b099e322c34786af040312b42ab88c5117a13e441b891d040231b2347c5b50b6e40fc8bd8d0b096a30d49478cf28aaf155c68b4201807a080224ac6910ba2347c656868b1916092c347857d0aee1252445c57d0aee4e12348c0cf0bd2346a0f2c55d03c91a3e45c81fc819f033c67144438afa15e42bb8691092a22d445d900b120e110c2d48c7487e315f42bb868b09290fb60688cac819f348c9d785b907da223c44488931116402c41b80cf187a307c9d68041112230b46188529081a12ac60d40cf9112402c2db85d1006a0fc434793ad019e24f46228c872522320a49ec893106e30fa447c5d1127a30f460f8041210d222e44788e3111630f461b84dd18cd222e44584dd1a2d222e44788e30d1e319c0698cae8d1f034c65943ed9a464ebc1f6440d89de42e21f6c3ed1112449464543ed917a0fb426b84ac87db103480593ad0b7217443478c1707da222c4474c17899e137468b8d0b189233f2445c8e318ce345c6858cfd09de3122347c40d0afa15dc60b8c61206a222c45b84950d1e31e2633c5790aee4ec260bc40d111a1a3c8928893106e12ac633440d8ba2324c02083f1224a2224449900b106e3fdc688840d182e12ac6394c17982e16f42dd857d0af215d402280ef005602142228d030136025c81b440d8afa15ec0288065081a33da1f8c4d707e23ffc256c5790af61abc25653afa75e34de67188bf885a346a100cd370401155e2bc857b0d5e134c2ab88bf0959155e2bc85770ed6134c2ab53b5812600aa9d7d3af19c54ece048802aa75f16f42dd85b90ba215d421784211a3e30d46798c15191648a403280411122342c9d783f3206a133c26e8c6d2172345c02280ef0a5a00ac05e9036a75f019460a85bd0b7615d44448893201620dc9d68cfd08e212ac636804501de00ac04d9036912315e42bd84d70d5e4ebc44853b18ed6155a9d7cfff09594eb62be85790c82110a9d4c8331f9e4e66118808291bf402c46f539181de00aa9c4c709211d4e165e18bb925b22f0245cc8b9106122362be857711194e0e35a82d4a70314b426584c70e1a46ea9bdc14323b1318e2f28c62a5e7118c6ae51cfa5e6473c2864d0f8fc242fa168c235060e07ec168882d0b5a343a9bbcbc109122ee29bac3b50e161efa18ac6f90f6e0c5410282b2a6e30b043e98d52833f02740cf4d5d80de3572977c1e90b393f2e31386210b9d39f67e5822e98b7316c9778e7c9abb182c20e4c5b9ace356c2118d5c8e571cac62d536f8e22146a9b6c5bf0b6e18d2936c5e324d947b60ac91ed23154d9e355934108ad4d9636186bf0f7d4d4638687bf0d8614729a0c0bb20292236892888d0929215e64a85ff26f601bc80e42c790ae0b1a99ac60104593f763e1874b23163f743ba488d917222328a5c6b90d6e1efa51bc26121c11dce0ed87cf146e0f222a4c7490a921dca888c2c103b612148a5411d821a047487c4ccb8fbe1fba05cc0b9222133266658cc903a14ca60f487db207240bc2cf855b0b1d26de3e981df091a26da920c7070e0a173a408c4910fa6236c40892408d2f19ac2458696a45f076c91753259eaa3d7426b8f42a62704bc0f4870b073a0d1c0a782f124654c3e1a9834f0c6d4c2e1a39152a45f48bc06d53098e16495a507c2c5141d4bb624b92d98cf21f9435450478fa24b627c4c44f08f9214630a87cb016a411c4288f88a5d71f2c24992d911d623b4495891525bf1c8496ec7a30d314b660ee84930b2508e60068c8904723462966c511258b01b420f52bd8e12146a6a9c66d016a2e72596c5e907fd2a2e6c18f2308623bda533ca5f14ce0aec54542439aa62cb412782431c754ad620c9389255f181c3df51c7a38e18da5d3cf81174e36d252fc2c5057e297a954ccb705661a149c452a78fc2167a952c111020e0edc87c81d102c2461294dd255005643e403182b29d5f08cc1238eae802b005400e8082a49f01fc99a4d418a0a350427f524b83b60f1a90fc39f022606a28f5d07723d545e6309866d22f2490a90ac6f9195137ae0ed87d31bd60f1a909c66d054a2144515c7cb1455426633587cb0c261a644898919119a426206cd22f01b1483e097814aa3fb172c8fe5099916242628fec5cd249600aa8b5d16b08e9474635d84c4a38f099c300862ea373170431751ab8c261ca28d3c5c126f52ebe5d78ef91e56138c705515d8106017c032847a9dcf122c8ae4d539dce354c7245179a41a1a628b5c41f00d240428a7c0650105337666e83c8a2733be478d84d91c1544c602683f8a25b15a43c851178f661ea43514a2f8f96123451750ff8f521ec439b50e98dce0e843c850df8f9e413e0ef89b6a063189c31090689fab188c31490689f8307a47c2c7e120313a962f284d901c649d274cc5ff0c653a4e1c389f29bbb44c46ee4e6794ee27dc1c28a829cc327d4546838914e9390e5e98b7d0716290271bc6170d2938a6906872099af178c66b4bb185022ec259cc5e516711d463a8936c9c431c3c994494f83d2253a708c67322d5) (ReplayFast.packedGroup 6 0x1dc0d885770fbe1f9c2ae84b52056478c90588bb038a1134862853d0b9e13dc0fc89ed1356270c4ca8d370702254430793a6892b11fc06787ab095a4cbc45b89cb098216643d687a900ee15dc24a87d90aba27bc25a85cf089a22ea24ac47f019e1eac256932f116e272c260859900ee15dc24a85cf089a47c43c18e2b17a515763ef87d90ded12b625684c1916e033c3ed87e10b3201dc2bd84c10aba156437b88911779157623f92ee898322dc06787db0fc216643d5807708fe224c37b8891178a130403b8599019e1f6c3f0847f116e1eac44986f711221fa436587a103621e6c97785430aba28ec5bb8bc7071624a2260c077019e1f6c3f0847f116e1eac44985bd265e1ebc2ba832d026207a4977908d211e053c260852d26f602f480048b7920e24740674599819e24243f487db0fc2166403b86bd0f561b2c3d0857903621e6c2bd847f116e304c5d18c1125de150c49e8929065a0cc48b28b4a927b15e42bd838307160e1c52c89b316e124a63ba91872729242648385999212033c3d480770d76166429e81c50f5615ec2bb851917dd2426067847f0f5201dc35d859911c714f40dd859c8b3322dc2cc84ac917f461c1e348bb88ea2f5c8084599916e033c03b87830a8615ec23f87e50fd215742cc921115da2fd45f880770d961e840d8879b0af6292c5c4838b078e461c8484599819e01dc2cc88b70d7617043d787ad0f5215d423f8bd7202214c496281d0916f033c03b86bb0f56423a452c8e308f5224603b85eb0bce34da445d249007a3132350c33126c1033e23f92b90aee15ec0678bee8a3b05bc3b0837c888717fc94740cf8886033c48344738bce1a82067c0cf037e4b52221c0cf037e11fc80c80cf039e15d403b8473229615dc23f851d111611d41f189cf08862fb2446cc270e45222e3d8850f17ad14760e781cb0aea11fc3df851d07c2104c03b857708fe273c44785e70d4222267158bc08a3b147429a84748b9b24244244473819e072c3db84730a3516f62de85cd0ded11be494872087e3179c37b40cf819e15e423f902115bd08062f583f6819f0fc4221847f08f6104c808844d07c601dc2ba857708de08042e780cf0d6e073428c42018aee08044e7868b83d24712237c3e30d7614a42e7859b139d110e03b85eb0853338c03b8d1f0bce11fc45f888b0d16346a1f8c0770aee11fc44884290bd60fc4294846f0b362c545e0442980ee11fc44886bb0f6e4cbc33e86810852173a1f8c0770bd6179c2218ce3117e0fc49d68cff19061a2c44643f1a016222445288b707e24494647444380ee179c2f58d0319d2349c649842d088632ca448c7b7179e14642378bf8885319e4100c9d5092226fa067c88f0f7e4044386844d0b9d01de214847f257211fc49e8429019e1eac44980770fb61f841008d230afa22ec5ea88911a362c549148c16917711fc49e8429019e1eac45d88938ab2482c0de859c80ef11fc03b893d019e1eac99789cb08521f943f08892939717042e2841317d9224e31789ca819f10a42bd80cf11261f845f94893885211fc95c40cf885224f403b8d230afa15ec23f889317c21b5460d859b2032156c0df8c0f019e404260dcd2317c21b54214857b0fb62fd2067c0cf18352f86214893d0af611fc5f085590b361f945f8849117792f862bd8be091271c64214893d1a4615ec23f87ad0b36156c2ac8892819f133c1ff804d019e345c2948c6d09b6342a0b4c1690055306e67184d709ba342c2948d1697ef0d4c0a8497b8fae4c9a214c0770afa15dc4bd8bcb17ee2c549348cf3085230d225fc4bf183d2fde60d8bf6983f1c3409c4c1b8402307a5fbc5770afa25ec5e58077083a480c60d497b8aee25ec5e04bed919e11d423d844d03964dbc2e7497b97da24f425684b500ee25ec1fb8b1599c61084679497b97da24f425684bf07ca01dc2bb841312f611344e785ce92f712b45f6893d096a01dc1fb89cb08fe11e4256841317da143c49e83e500ee15d42bb8c1519c610bc61a8c2d202206fc58a80150c6a099413191771b3632b44bd888f17ee1efa00ac7df0c5a1efc00a888e962b15dc3178633195a0d5c58a4c2d8f5a19e49b9934904ca1cea5f6cbed0959307e2ff8d1a9837003c7f78c1799c610bc61a4bf9838a072c6e5854097db24f423f8bcf17da1edc3d9846f247e14625f6c13117d92fde10080771a4606c42bb862f0fb21f9c6018b8d1682347c3b693a718012fb623f8bcf127a14643d88bd72022272c23f8bcf00ee146449e844d07c215dc4e783f497af071c2388540979f145c28a81cb0f6e11ea49ec907127a2f362bc857b17d924f649e908f08fe1eac95c43c5a3960f1258fc47f13bf1f6c95c493d920e15e449e87e515bd272e1008d1a927b241c49e847f07ca01dc2bc85750af6406456f81c1163e19e49b2901108f62fb44e5850f0826277c3df4b1f8afa15e45eb4adf977e12445fc493d88fe06fc80c891d8fca15e448e8491177d24762bc8bf8920f15dc2bc8bf691c7072c28e48df838e150245dc07707ed22e664b9044916b05bc8b4489397e62fd436a8be091232f3436a8bce911f1d643ae85ce8d2319e4808468f8bc6134c3b78b1e8aaf01341ff44ad8af615dc5f7449595be270a1fac5fd0e1a173a1f6c04b18d108061f68c591a3e0804671804b00ee3fba100c68b085a)) (q (ReplayFast.packedGroup 6 0x17cc4cc874083df07bc68a81c10f5e167c0428cd90342326c1af82c9001a0ecc0e483b5076e0ec4635830105f6069c0bc86cb065a287450a8a23140a247418881df0faa0a641a883c90c3e28920f7c00919c213ec0f7803318660214164814705f907be68a81c10f5e167c0428cd90342326c1af800d039a1ed41d981cf03920b4466482f71a421e3435888f10bc61dbc4198b73121e21dc36d8551071906860428cd90012338400683b3076e340467d81a1007a00e46358c57059e34742db8cab0bbe08cc0fe883120c644146768d1483430edc1d98d0119f6347432083db010a3364164800919c200340f785df18a2415468a8835106e20140d08d2106021ac441585f3252a34620d0c5df001233849428c570112241c3b48c6a810b322400681c1039207340e7808505e6332411a830705f234842f1800919c207f44168fed10b6350c00380e7042a34242f984f31a32499c0a94085810a315c6448c6b007a347482285df105a0a3c070800d07660edc68081a119f634841ed86410112083a042cc8918d600f40048ce1001a0a240258c9b073e32ac68e823305323b14321882d200e09dc04280ac8013002468e40dfa0aa20b442d9007010e0d7c13c821111f216b46848cfb05ae1aec276852901be132a004c2031a42002465e928305e232246848c6b09b209d2004c20d001202841f381050406348417c828c8013083464d8c57191217dc66c80870076190c1018d210bba305400681cd039e0e9c0e081c9233a401c84d908906c20d8c14c829d053e41148a18835106220144279063014e0fbc32e82f503aa1f145ce8cc9060e00222fbd279200e3262106c2031a4217741f383b3038207241db8d0119f6083466c87670bee200c62b87ff0345200e1db83b31a0233ec0508c89020a314461d4767808232222fbc20d19b20edc1d98d0119f6080c69085dd0bee1d9c62b87ff99121da60448641208a450c41688352016201422480a70a3e0e2427a82111a111d9e1db83b31a0233ec32082031a4217740068205059e32242df85b720aa32ac418823320c631f493d86891a3218bc31987331a66099a2fbc20d19b20edc1d98d0119f60f9c63580e10bee028408245f78c82315c0448175014e1ffc4018807201640a448684490206406c8d6851f099e1d942b88d14841b083463580e10512315c01d82031a4206861db83b31a0233ec00681cd039e07040e482f5191233246558235060e238c0d0420d84060be469042038bba0f5c00681ef182a0ecc1d383b7172a135c6849283197a1ac4644820319b2083464d8d01051233ec62b8641117241148a1882d0ece1da480588f5102617e42fb85f5016e33d2106c20319b232240208b9509c631ac26b8d09250632f42ee800d0c864154416900710b608346a1800b18aa09da106c00d039a073c0e081c9060e0bcc6644203991201045ca84d71a124a0c65e86b10d9617741eb800d03de1ed41d987af076e0e0c3b682030f1620b4418885b20c6406c67d92ad1936190c1af89d511ea0834571420f90b607bc35880e111ea1fb41078d42972b09d464445838b0646ca5b8c5c10b7218d2516c55322920564516836896971b041724b498a0a42142814b1589ee46220d7c38f19750376022939081af035c0d780dc96271f2c43f88811256245496e872895db07141be4adf8f92056c2a68c5c94b302dc7734a578fce0f324f9c75b268d27be1608335114527b61618207016a19b44a4917501b52756358835f05a5273e373873c93971c2c39f49c3857e19b43e89047092633324dfc52b098922e62ef88b8934326944d0802a9367185412d49ab81ce4e0a456c4830cd622b24cac6250c56173a4bdc58f09ea0bf24a8c5d70bc23efa4a0cf431eaa136470a4827904e3dca49ec5b5083d24a62df85b70c5d21261db87e50cf61efa359c70b064d16ae16d832281cb17a4886405ba1ba1a8a004c03903f620b48039089053a190c2ef883120c6216c7f6883703de21240ea87c501ca0854004805b0d6620aa072c5ab0bee0b5447f80e503711ace359906e923b00341d983b513e6081c50a4909840e2cba483c03702ea029a481c5df18ee4e82471c641057e31f246ac389169d232e2f9861c91770cfc8a948b78ce64932449c6e712f522463218660911329245f5855317c9209e7cd84d71f211e860028f5d1eaa135c26d8f43220a38523cdc6af09611ba602580ac8dbb08f4589461b8c363f3a2dec7e70d45166e6c380c31ab916662a981d9214915de8238903141d15d62a591e68abb02d441344c191aa232a25fc6e90dba173a256c3b70d061efa214c2f905ea053a0f2c2ef2071033e2ff841880ef033c03b81e5036313dc10040cf819e15f42bc84ad03622f220f2c47f25de13020d8c42908fe130403b81b10b8215720d8c47f098207942ba85a1019e01dc3d0857d03621e6c2bd85770d721aec25f8b9514ae16642ac88e28b33303c60586cb0aaa0e2c7e08c0d1bfe24a41988b48897f033c25f457788fe13042ae80768aeb1f6c2ad859a8abb07a480c859d1f0a1e0c2ac86f682d305b40b4453d80864ed2260c577019e15f45ec8bca895b033c60b8d3724522c5222bc09708ad12560f0814c870325043ba40cf819e224426085771781033e26085771112125423f80cf0f5612b499788b7139613042cc87ad0f52) (ReplayFast.packedGroup 6 0x544b486ff121a02146ae834700e604ec200834308c6470c2cdc2c117250d0e23c847f092e1b6c16083430f9a2e42068c6f5010a00544b486ff1aba24341a380730802034423f849702761b6c3e38343858207745bb8bb51721070e1608b868277079c3f3834320ad034609d86f5002a02144b4859b222a09fc37f890d175a070c6ae834700ca1a9c80889370d4a1f9407290e10bce020c021804508b2259c19f8b49136203441238f5f1e8a4b4470b40d19d0603446ea49b18eca1b6c2a7888892cf078498e46db85822e321b0c555149d04ee00a808512d2166c37f8bcf1aba2eb48ad890d076e01940418043052a0d84353901123861f9409d90010a62303a09dc13b03c209521b0c0650106010c14a80470b36445413f890d0dfe04ec5e78bad22b635741a383b719ce125c4b390fd0fb226c40e8836102921b6a4d8c18d04a9259e5b8869f12ce1efa37ac015010a25a44868bad1aba0d1c03984010dea1a9c23f849721fa183c4d849678f02259c3b149b1954e2a3c55587cd14591bd60328015010a2eb492a89690b36243437f8bcf222a020c30589b104fe0a9c02381c31aba1bd402380450d3e179c5a490109363019400a8085175a25a42cd890d0106010c3ec87e70fca1f048ad834700e610044d8860f052a0e0c55389fd14f22a145558aa10e96077c4c44a2d83ba227a4feca9d03ba123c44f49b192d21bfc19f8065002a02144b4859b121a1bfc88a8083008e010c09d8c12935f0e1c4c44969810a00548fb922921fa1f9498349678a561462486ccb723ee32fa1a3c065010601145d683b719ce1f7c9c49365068e06fc6084347a4aa0f8480e91150c161bfc13f83471f962e8c2e741c38022453a042c015038648a488991f7221e17fc9478637068240e416d890d05924c0c138829527364e8c1c18399262626bc4b38085058a2a0c53a89f51512123c436496792d2259c53e8ab713fa28b455d49af85862ce459b82c1135e26c45ac8a35145b19c45164c13a0721b6e13f86db257e0a520e1c1c310ee2dea608c1311aa1303e0098011031a05c25bdcb7b15512fd67158a8e90a732e4745425590a615ca0e1c72b196e1bfc09d8bcf0a3200546ae91130c16166c0fa83b719ce01941f081c30292459413f825526592e8e375873c84ab095400241c383a2026406e833f029d00565fa801510ee22e200acbf51b0e005439540df85820adc573401580ca020c021801526da2e8a00ac00901be17fc9478131175a019404180450086004c67383e10ffe189c9c487df002a4d94265814f03860a3a06fc00900ca020c2ff92290086004414a828f06e232842db80de981b1f9c9804c0ba6ca132a5fcca83057629825fac87717392fce3f2911e97db47149014be1a53227da5e9c9f925322ab25e7c6070e2a4a3a5e5c7d10c26227a5e4cf771f5a138c7134bb58c32227a06fc38f01bd1ffe3038709251d0dc63288371050d08fe3ff92c9047d2eb633c8c909747037c5cfc38f052916060048580973b2a1415d8a62972b4dfc98b4b7b8d120b144714b739cc63a0259cc2c117692cde1608bac95e31f5c39f4aeba3ee4e1c57548e391c62a12575c6ab055d2ace7388e8709b237da512c13508a9288e35d84ca943b2cdc59c8e750ba639ca50ac109029d28160f092a5029d27560df814e93332acc1608b9e92430b0c1628a86923b37a426b8dec921b07dc03283e100864eca43bc34b10ed241e15b82c115d523c6294850286c7171c1b148b985860adc45c48e385862e3a45cc2c115e121de1cc83ca909b0b6c81c48199b7e0bea403cead05323b522ebc03b0bae17cc65346db87c207d430586db0dfd200e3ec86a88fff092c75747b5941a39923cdc67b03651dbe1cc8a568ed30a54048828c8ecf010c14a47419d1e39ac17c8df68db738842e7468f96f63fd40f8461f8bca307212ac255048e3a2a2fbc7e10e121cfa22ac7090a310ec605b91232402411a1d3c7d921f90e3609792c686c709fc423436183a20524193435f8c9e14bc22c43118c4e4902168c19f2226115214fc5c10b7218ba14ec22d079e019c80a4279828e098c88790f50c6909de27c913084731abc936420f90321e6a106c5290995080e10b82b283df1c2c98540d7a26a035a0e6c2d90739068637d91aa82ff05641c4817e820719e420a847a81bf00440219156810b0b0c1628a8c801300340e681cf038207240428cbd250634240048d1501be33640818c6b05d20bc46448cc91a4208d434785e31846248a081cc89010a32f49418d090012345426a80df19b205e4071800d039a073c0e081c9007a040c8148817106624843478d2105d6332411a924881bf07240428cbd2506002468a81c11a1200340e681cf05de0bb41738c891a4231ac66485e309a6037a004c085197a4a0c684800d039a073c0e081c9034234840048cd905da0b9c6448c6b1992178c26d80df81c608d493a4009834234840428cbd250634240048ce11a3a1db40f78c6b19121abc26d80de83df30842dc91048343021465e800919c20ecc1da86bd05ca004c58a40df8bc600f436d926b20a90216644808519b20b240048ce10342326c0f7820318d60c0401e928518ae021c06f85a51099080e66c8c9b06be0024670800d0f6a0ecc3d784f91a3a0a4c7e385df0c864a142f4878b1a42346411c86b10eda))) (q (q (ReplayFast.packedGroup 6 0x1b661f283df1ef21ad416480cd0b76170c416883310b6243c4d58c7f060e3df413c8eb48a43051c06642d787be0f544e083e11ee60f8c7ba83e51ef239c479b85211f0220fc70d83e507be3de435785e305da0ba47a182d70db2248c41b8861963a07f216bc3df0e321c7c7be82d7200920fe35785e303da00f425580e3105a20dc45e84af09621024205882b0b9311043f6452187be39c417893971c3614841ef83e51ef2038c944452187be257216bc2d71ded0f361e68ef689ab07b42ef8641244e41521f4c9c1019a007c1ef801707c60f942e4808304620fa47ba8f791ce2148446283e507be3de41f08f73002e007c06680830462134c26a8f811c36051c7ec82f11e6e279c2ec8f7d04c63ad41f58307107e21844d549e787ca0f7c7bc801f002e033404184d31f02135470d82f11e6e039c0a38fd90462279c00083e507be3de41f18f750a420f847b986b503fa20b480588bd0966100c22249e7803e005c06683df07c23dcc04182311f9e20b47f683eb1d6a098c4f385f105e23cdc4f2c1ed07ca0f7c7bc83e31eea0f5435a895b91ea19047bf43eb80ba17e410a830705e23cda1f4c0171382007c0668083046217241ef83e107ca256c85b84d109ba137c1f483eb1f223edc7168aed1f9e108c4168fb31fda098c75f805d0bf2085418382f11e75256e00b801f019a020c11883e512b6265c743495b802e007c066808304620f8c4ad89971cfd256e4ad85c8932f179466d495b8a42256c1f283df132d23164ad84fd09fe0bc479b8273118a20dc0fe895d8bbe3dfa4adc3e307ca27944ae91f9145a14e44f481bb0f52167c4ad4b1d848e3bda4cbc11b09fd17264e083df07c23a247bd8f9508463ee41ef8f7b008217941f08f95019a007c01285c9002e020c118826504c63f3c7ab8f211d8620b402e85f90c363fb414b8ed9042a0a1c1838f3d06da0f2c7b5495993a21b2c4ac838307c60f943c389e10ade166445a874b132d2bb606683e51eaa051c7164961824e124c8c743cb87760f2c014495f84c643da3f9c025002e412a36ec3e307ca3e7c26c8e2285af0cb41ef87f31ec103364e082d707be0f8471c895f1b3a08c406685c31efe16ec317868907c63dd43208e7103f700cc2ef8c771f9d03364af82d70dba0f7c73883511e860f347b089a512be08c41ef82d71b3a00cc0fd882d200e0f8c7ba86dd019a0aec6f181f105123b5a4afc3df05ae367436e8961049239c248ec5f90c350b5e16b89c0904f136448e82f91b911f8e73582491b310f361c183bb00521f8c1e647f394ae0eec01443398bba417a16bc2d707c20f7c36e92b70fe60ce46188827084a35bc4c28fed105a318a413c33907be0f8457692b686731fcc1ef83e11c7216ec2e183e307ca0ce41308a370c661ccc34492d712be10947c688271079257e1f183e51b56369458e8db486730f7c1f092b70bca1fcc16b8e390dba16ec2e183e307ca257c6d58da51b26091c7e7882d106620c442d890f10d2418c4d58d8d06721c64317868920be4b5a19cc3e51b561b7419c83bb1b320bb41778c1b1a5236d24afc3df07c24adc2f287f305ae38e436e83e3084a09247c68f4b12be3f3c80288330e3221a419d42d7860a0f841ef8e390dba007c2e183e307ca30cc95b87f30bca0b5c21282491f1a3e4479c8aed12be3f3c35a822d200a20cc13089a50e32243c7a583bb1ec63a9470f82f9104e1b647cd42d787be0f8495b85e50fe630cc1828e390dba007c2e183e51b56363435a82d7045a08c413089a51f9e364c1dd833110663664752890f1a9a0be46408db485af0f946d580e70d6a0f8c6d283e11b4607b436e85c907aa30c46b78fcf00ba20b43f68fed10b6022c0448ca505ae35d469a829706ba0b3a619c3df07c24adc619842507ca0f7c61a82eb05d22ccc13a4c35808217941f28c33084a36ac1f083df0dba364c1238fcf1066243c61a82f105da36d46cc84d70d5e3f1496b4c358dba30cc2128d93048e0f946d58ea51a9930ce1f083df1c721b742dd85c307c60f946d18f8d1f224adc124895f15da18cc1308f4b134a0eec7b18ea505da387a576c6dd07c2368c75d823d07c63e341ef8e390b76170c4af8633200a0d44133495f8d123e643208c7c864b0b6419283230f622bb23f9c0350082358a36ece551b060f7c1f08b110dba08c477b80351e0217943f946dd803e16ec2e1895f1caa1b74128824d1d423c8c772822d06824382618cfd304664d8a616c5e51f9d30a677b8a0d1ca9308e37c86fb265e2722610c3df07c60f947ba84d71f3d1fc63f8807c983f1ec43d4873a983b1f5c9ac49858bf2261260dc3df07ca26867598f811c6a13647db42438f621e2a11fc23f048500a6014801f004a005c4d04c178de61e4260ac55b12b9304e3e580b7091619ac161861521e1269643b89a493cf0f7c1f28fb91f6613447be495d87c60f94637495b92b615542a989e692b7256c2a7895c981f1f7c87e4bd389321fba5acc68507c20f8c061847c96731c2c6584b378e124cba55dcfb11ef6135c7dd4ab787c20f94544c1310a2d29f60618c28946b19e423a4a2d82ca47e24fec0c31f9126c60f08113034d25a616c86b280b716d42e0862100b524360af810d034d1bd636184c4868f2f4c55343438dfe47da068d2cb060500560688014810b1d9c04140158dea) (ReplayFast.packedGroup 6 0xe1c92544c18982253236cc48f21bd008e36c802313511b661cf81f705191ad60fc81f70726438a337c7cf245d191e3f08d0f09da1cda322c77b0f2a1de22f8c4031152232423087a325411296252922c8b9b1f3492345cb8c02098c85a45c9812641622e1ccb7179e454a2ddc7070c1916c6898814c8b5f011c04145a7815a4164021923c8b4b00043ad875f1f95152624b8fc08a4b22e453345238002072c05e80c102a603740a745219242266226ac8e305822dea259c7d3199d12be8ad81c71c0112a63ea904e87e71c0c1f944498cda1122253c8db22ea2522252cfeb11b5112e15d80b88893081415244478752056c6274445806a1fc2220c757072e3b02205c6fd06621c92204c7b10f19101e3a581df135d10161d0830286d71bec9a7894c85371f3c0ae874f0af20eac37d894d11ba2284442887511fe0f1c14d836a87e7128c83943eb8c320ccc58b43e98cf21a8a1f2c7db129d0f8e3cd86a287c31f2c8bc43df871e0f5616c82fa879b1b2c1e5c34f27550e461c89180877f0e2487543bd8712056407e817c867707840d18337838a053a187c615201d0b5e2018e1084f31f4c15e8698847300e411c4273a52e492a127c1d702b605f211dc7490f921dd210ac215048e08ec71f42159caa08d475041f18bca4ba2066c5e10d6226ac43289231901009618389ab10ba3fc44c2401f806e218a00bd04d1025002e0f890070b99000e7b184231ed9000606683e513820fa40008003002e0094118801f0846002c7aa8e651bbe1fcc752824e801708c406683e107ca09940a3800b1f663a94718401f819a0f841f28f911cf63d2c0a38ea51c3d005e0018001138203342dd83df0b860f841f280171cca002c1328635028e1ccc55990cf138d005e066801f002e4e6400082150076033400f8017185a20b47f68083069e005c4e0801f019a020c00183df07c24e7c1318ee51d5a09cc652424f9c2a099471842158006033400f801707c23d2c014c34f0105000e4e083df07c2000c0148ac883db4c54210842d1f2d00a6000800307d203341f083e51caa3c6478085e50082009411882631f9e3a84416883500ba17e47f6884f042a0c1c76e8ea51c120bc43f98f271bb6135c8ca4025819a007c00b8082801739ec2118e8a80070cb400181ed001600a42d381ed000201041238fcf105a20d4402884f0b4e00041f280251ed21abc35a8f6f1e6a0fcc26c82f11c3100962d3800107e6402c2d885ad00020fa42a189c1004a0f5400b83e107ca093c7c88c2b1bd202242238449014e101c0ad874d0a4a07543f688dd01fe439a127c5ad004a005c2528449011209e20f6c00107c639fc7b285e50082091c7e78835109e0fcc61086dd05f23e8a005c00b065a000c00083e91382033400f83d507c200a40f685e50082091c7e7882d106a402c47a8805109e093c16b8f631bc2108c2fc8f6d1d62098c47242d7804a005c1f9827998560f944138de8849f00041f4854313820f841f28089014e112422381d5090a031c0ad84050cde11847c888ab1a5e4702014c00107d22704012801707c239ec73584231d16093c6158dd300523a32127c3e51d0e136426b8740805300ec2dd85c3107a1a243178359058a00a2005c6411d1a190400583e51f69002e127800b0002091c02085a51f9e20cc43480e7105a402c13c832d00060fa413a84a7088a15f44d283bf05ad093e00082471d4a0cb400183e9019a09d412781e90286078460d89591c31093e00080410b4a091c7e7882d117a09d426784d707d220cc434824f134a0ef40738279065a000c2e585bb05ae1be49978337061e0cec38c86fb0dee264c8cd8f6e861f22f412786410b5e0f54381830f096627ac29184410a921fb4651893e877f1be499789c918461c0c19d43378df2308c44989dc85af191432386410a86250c47f891f11de1ddc87989e113a2305455b89cc84f30cb43e083bf20fa00a2139c01f002e0aec041802904d20d640f391772009093e2bd85790965039e1d683a9066d000e1c183ca8003039c1f283df1ef2000425282731ce207b41f18f75138203341ea83e11efe04f40a385df0c82145c7a1824f11ea20b4430400184e60f7c73880e703da0f947bc83e31eea0f847b989c1019a0f547bf85df0c82000c16b8001027a145c12782791052230c45384b30806112a13cc6af0d6a09e216bc3df138239c47bf85df04e60f541f083e31eea0f947bc80cd20aa20b409e8517049e13544f286af04f33cdc1788f80800719042ef800b000612a482a84d5105a1014805844a84e70f7c7bf80e718360f7c7389397099e0f8c7ba85cb0b76177c32090551062418c13986f70eca1982139c9c107be0f8c7ba83e51ef239c4073939718360f5459b824f09aa1ad479b82eb05de25041e68f60849f0f7c1f08f73019a101420485f90be2278c75a8f7d16b2257a073c3df1ce225741f283df1ef20b5c07386b51ce207b41f18f7507c23dcc4e083d5049e4e5c82a882d117a09cc25784090816172447a424f87be1b647c083e51ef20b5c35a82c91ce207b41f18f7507c23dcc06685bb07aa170c2908f4307d609e47be85f1049e07f44ad882c87d739c475a8d4f25560faa36cc3e507be3de416b82c91ce20f8c7ba83e11ee6270406685bb07aa170c2f1883f1c3614847a186d903fa093c6a782791ef9)) (q (ReplayFast.packedGroup 6 0x1ef43514dcb9ed6137c70c4dc9801207426dcd2bb24a136ce6ba87b115e136ae01187d913c61a8a6bac6e70fae1e2a6a8c01b14bd353e0e381bf034d34fe0cb818b03a134de65d86c1060134d60f090009a5f05240a08cc89a5705240a081d086ff47341bf46a9a5761aa2694cc9b045d349e51681d081db03b40154d2382b61d241c04839933220e240bc07f03c228b40d348058f561edc3534037806e205c40291fe9a430a3c1b782949a3f178c8cc4969a0a225a209cc709027134763208902897f12fc6444d1b8136025c6534d199dca39941198eac966f454c0f785fd0c69007600d801d0032188459b4d1783de18d42fe88ba9a2b02dc4124d119a7e0f22685c83f128533de447853e947f18d49b68ca507660a1a2d2c3b30b4a1efa0b5c5530a8a28fa0b3c16b02ce00aa557c485091e2aba289c51323a504ce024813d0286332467b80ad0306327207dc13301f5342633682bf145520fe1978207107d341e24784a89a0b06fc8b94d03876a04bc0e84cff8fbe18b487e468786b61f840f4870b025e07bc343873e976b1f340ee807b176933f60848117115533ee1fa922291bf11343ae88df08f9333e6678249049636e267bc023199201244e080ac99eb1f6c8b84cf38a1e14ac2968cf28b6347542d84cf38f7e15fc6aa48258afa0eb409488252019324e2aa8c9299df07a4676c131029d33a645582b499cf01ac03381d099c713b48e84ce18132074266dc74b0712166266cc3510e79333e72e8f2f04a2362a4f0c35b02a11ae619e89e08d6f1bdc66786b70d721a7434f87be999f46e437b4c3b8bbe07f22bfc57f18752ace2bf8ab2940b15fc5024c578afe315a570c57f15c12e562bf8b94981715fc60540018afe00025a5c57f169512b62bf84ac957f15fc55f4ccd8afe4d42664c57f26fd32f62bf9364997715fc8a54cb98afe4ad2659c57f1cf932be2bf911a995715fc9ba4ca78afe40da652c57f20911b062bf86c0994715fc90e49bd8afe26f2650c57f235d32762bf908a8ff715fc3fd4c9b8afe42ca3c9c57f0f2532662bf9082992f15fc81248018afe2002074c57f01d11efe2bf87be83a315fc0e84b27865a389487d8b2699271f0c98c43c583ae0e141e290ec99230784799814e991f15fc9b2927c99171f6431686e704862bc2644c9e90e7510762bf8c3b083930961b682d91849321e031826322a116162e085b90c6515fe677857f0b0a253c6834947806608dc69546af8d5e251a641c4f724ed32061308c9c98ff179c3998a3698f718043194a458042133250fca1f1489040681a803f02010c3e37d87cb061d31e65c58545172531d600c808298e731bc52a8545149931be2a3855317f931b63db925098d70fe41fb800f205931a605b867305760a8a633d3a513561a9a631c7b70f5a1a0433e8c618dbe1cea50fca1f144d079617a81e498bb26fc5334c598e0641ca62bc099029231ea62ac11b17ed1b7e37586df0b9d31463ec896b0d4d313e05e80c10215313631689ce98931c2439d4c4583c244fc08a8336987f26640a64c3d897a043c27f4c3b80da38ca61bc16f0ec20e3c9aa44c982de1d8491a84c906f930d651681a498671164327878e985b078486081a298571c2c60e4c23818200aa610c33f2251306e1d181650ac226c24c4c1dd131130560f0811302992f661c98283190a173a5d2c0ab0152264a258c0e309612dee6d98f7f085e3eaa5accebd1ade10bc75a4b378c4e16944478170963b3a3441ec83d1cfd2c5e3aa878a95db13bc8564ae18b9e1fec3174adf8ab2167c0de920a956f0e940d44ab38c0207d42f38731204a452c32885ce940b180c95744c189820fca000c0011409016e000805a94cf00048fd4871800221c2188c00106210d8e000836281bb000406e49958002265225fc001097d14f6000853c911f000444743f580020fd20b4c00102d1297e000929a945b00048de4a0f80023f524f5c001206127a60009240823b000408e49e7800245b24f2c0011f9523de00088f693c700045704981800226024b5c00112d52786000938e93bb00049b449d1800242f2467c001119d273600091de939300048ee49c7800248924e0c0012309042e000810a937f000484e49bd800247624d7c001212d26ae00090dc908f0004423479380021e4a4d4c00120d126960008fe4933300047f1499380023f9a015c0010055173e00085ce92db184c92144538d560b4422993408d871b0c29584cc92d31dac32f495f8396044c0a747c783b21f1a41bc1db106d25761628dea8dbb1f2436e42798cda09e21f5c6fd07d5256e1cb90a292b30e2c56f41a18f9606822bbc1df0aed253e5ec93769293076c9b84943816e44424a0c0bf249d248e1f2932892430b0c52f490f868225a2471c7d51379232636189be8207030408142038cf6080a462c7e70fdd230e0ed8a0e909315fc42445ab826616aa45cc393174901de03b8d049157000401190f88d8f180c36348a783ba25b23e3c7c723ad21d63e7933290c71f0c97148618e0a4cf242ec62d2641213e3e792f8907f076c4048fe920ee22044a48799106f0aec1e448298fb6467a152d13320f20a92413c7e525711fce08990588fe31f943fc47eda4c6036a120c2411c7d1e5609892bc8f1b02dc917477b8aa644aa3bcc4cd0a011dde05b866e8e9b0cd430a84b28dbb) (q (ReplayFast.packedGroup 6 0xd0c90850e7a14e2682660c5711982140a61ccc3905c9088e13f82229f7f29e4542838715593ede2df85b70c653e5636f8f2e9c633df471884e31f7d370e01c803d1b853dee0cf851d1a013a7e2688fb69d3b390c2548a26969b0e2c5a64df99bf23a7426c8e9e9cd72f942498be6957b3c9c77b84dd1e412ae67b08b551cd5108e7dc8f7b08463e524ffc9ff15722af44368a7e9dd3392c5068ee8a1c72a3c5e2861517853bbe11089cc89c33e1c2708f829d93294430a8a529c77392c5aa8ee8811738ec5aa8eef1de23a74779808b1d9143765f48aa10c2a2f9a111c2230b9d43566048b910716294a868c5050a06156426650cfa15234c430a8cd4a1333c9c7908ef709ba3fc271fc0231c7d40fe17a82948b4b1f7c2d24d0b8582342a645c3511915148e0df8522888f075c2234f8d84c63e3241fc2bb107d34262488d08976b123c5da440b8f9e102a61ec55f187925b63e5896c94cf49545334871804621c21b1c5b706c5120e24190989393008c4e448478046211a3adc75b207d41760ec905c91bf19f446f50c18f9a434285ec48b224d25060968940a16f14a427585b708b200842dc84caa16b008c2e74c9b840a326a139c1d504e5111e2bc8446a1671f2c88c44a78576129a005c5dd00152f2e2468bca81ef03dc9c04fdd87123f726a9c2c31aa542961c491ec8427091410949c7a6a6271a4f1c02313c5428e16084a892132b9c4848a84973b2e445c986d5170d037e06f8b9ca13b03140e8509b8242416284bcbe509122f52848c1e1219a20e2727c0a90055386e7bd8f8109c2386a722d28105064cb271dce4f1ca238ec729808b1c893d260118f4898af025462b508b8b96422680e8a6599fa2752483c90714c931460118c50894b123c2524a65950e0aec53242b7856e0b045725087932e3dda841c043015a31d60088c74a097412c553507d85822dda83ccb930aa628a26f0c02313823782839d3111b6141be5988ff0a0d31f7c34e801d0f7d345e8708d16a0bf091c6c15057851e0db414a5051844640726d7cdaf1e42095c7dc4aed8a822bb467b49e7a6a6279a827c54109d633da826c3a11ae903d607a81d0a09738b45564c618c421f7c63050498d560a3a822c7df0e753a4e553928b150931861888c609cc327dc54e838b150528062a98bc693eb28044fa4a7594ea29a41988a7e950348ec39f4a019cc20e2c1c28a8093eb280474989f4a07f0b841bd50378f222c5c2b64d37820a34da6e9c0a11ba6440c08250318b8e19447cf87bea05b264c28c4b63870a2d8a7a4c9ab1e9140a601189eb0e663b02751c9eb1d81395e04c8286986330c46c28ea3046e395a812c39f1bc140162c39004994713fc6518d408d871b0c28248b7965e2b9c5c48b77116e2e12803cca3181538fe3ef8e3ea00b22242a7855114a932660048c989c7f38fc3514af18e122bc27ffca0f0f7d3fde44789ab0f7d3ec67d88d9a8b07160c3df4ff593d6326202dc7df00b51f1e1c487c69c831f643c74d7199ce08aa6b2cfeb1dc930c67208d710466359258ccc3116313fc677b82751ca9346612b824b1ac5085610a8d189fd7364c1248e649e8f092c5ad8f469fcf0e2c9454fe58012325a7f1c7b30f1d3f663e783c29fab045c084802a9c7f19d433b8e3e9adf1af44d5465b8cb6415211ac24d046a35ba7e9c2050452326e0068c9a9f9728143c24fc9953a2a642a989f69f8f2e1c4c58be49e8b0b649954b27964e35e20f6d31503da3dcc2138f7c9e7b2a3c7e38af6999b33349b785ce826b04d47a24bb78cf62eda1a3c347150903ee16d80fa99d727fc4f8833113e9317e2da85c10ded192679e88f688bb264c4d28f9e81171924045845d18be33aa7e3c20716753f164cc802b01d2053a574cbc515d22a3a39cc7df00b648ec35187390cea1b7a7dac5eb1fdd3ece553898b1509080637682009f63357483f4a8d823644c2539ca73151a0cc455e4fa397822f1c51d8553178244ac5bb46c38d86140a7cfc5fd0e2d3e6e5648a6d1dc93e6684290ca8d8b1b1417e4f97a6de08ba5a8c5df16a127560e589d49f23072c33182b29f1b005483f85ca9ed3481480e4f65893e48427b1cab30e75040627181009ebf1f3486a922a9eaf06ac0a84f4d8a1e1efa7a4c6550b9d3cd679a82669e8b12e428b4e41849208f47204f3d8092054274bc0090f7d2b2e3e587288bc317842f28acb1d2d3cee049847c9e6b180465949dd822e2772799ccbb197a140a797c7b70f5a1cea773c7150d713b663ad875f13291d06738874109ae3a1a76bc5ff26dd3b16004841c9d7f1ec475f4d979e92365c2128f4c9d874b9c7de4ebf8caa1c3a75dc7d90d453ad6383822e9d1700247454eb3a5463ac681c8cb69d5f32f485347858afe107a350c6fd0d411e063c087849d4b06fc67e90129d171c3c3df4e8980ce08b26a8c0191aa139fe085814c9cfb17048534be195062a745f08a989cc72a0c9458a989c7f1b7c9394e338cf6008c1db87df13d21efa716c9f910da29e2713cc9b045935460078d508b07160c38885ce9c4b32f4711cca3214d1e163c287be9c3f138c2708f7a8e1f1c4c38785ce9c3305a429f4e178c9e1efa700c121226137b67458e71084639ea6f5ca0f0f1d378e3db87ad1bc537a60df81cb19fa052a6f1c67f18c1144e03685129bc307840d14dd38f5e) (ReplayFast.packedGroup 6 0x144487d40e78ac6305a03bccc90159002e09c83bf0c42189c00587e501ce08140068ccb0d3a3d3c3968ab319760a7414682ef0d664d7c0e5807681cf0efc0058d0f0246002c1df86210046212c0a88d65059a07a47e081530d3a04b40739233183e0c44011811313ba2eac2b882852236114404f412380160efc31086270fca008c25f85c70d16373406781c10b3e06ec0de81bf00e21bb40ca84fd01de048c01584cd08a233da0e0c00b0fca0efc3138621004612fc1b18dcd0cea1a9c34585c70b2e15640e0926f0236323a0e0c6ed077d04e600583bf220e440c3138fef051e013400986210fca008c25f85c70cea1a2c3298651195604e4256859f037607048278d750ef112b60d887dc82731c2409c84f124650ade15b8bf8877f002c25685e90fca008c9b68b710c6a43844d585fd07ee408c7f783bf00220a3c14a8371147d12b6256800b07a6212c6b281e91a062cf2256c0050c6a17fc6c98f431e96109473243bf8fca410425682b304f606fc2cf893b0ab21d8a1ceca9713ee2a0c54e8bf912b10dfe5248b87070a2d92163c5df18ee41520e9ccbd0989033665d83f0801705446b282cd00161804066839d199608a434e91151fee3d3a066c151022e046c59681510212045c0058601071a054c0f081d301fa1dbc6b280cd0ba216dc2dc85e7000a0b1c186822b003202b430842c78d121bfc1148a6d052e44544b792b71f4209c44a5847f07420a2442f8241162227fc6758a7114e60b1c1988553214a29a2186c67b1ddd0336870800a80ef008c11191148017054403b86270356054408d802300ee016c31384f510961dbc6b2901d073a002c63081130b8e042485382350cea18ec3ef871901fa0b3434480e7183e41340fd8b4b13ea03344838ad518fa1d02066cea11e4e3b7477b8f19060e03320fdc2831335039e17c8ff70519002e011807700b6189c27a8d65203a1dbc0a8810918c2046c2e38675214e3d0c7728f5b1eaa241c00584d71eb901de0a8811702362cb40a881130236042407e876f1096008c344823500ee1edc34e86790cee25ac8a980e706fe29cc6758a710b72154c5368fa116f62abc9608a171b4e3e9c10681fb0c823e72073cee51daa364a03bd12902a2044c08d80770fb20e8481b407782a2359480e83bf226a08d43b782cd00ee1a7c18680e6877f4db486d82ed051a449c14a40e796e2044c08d80fd19d629c45398f9f03aa154c82e87bf11d21d0c40e83bf01ce27d453f898914f5039e089811701cd0c3611a81510226045c07e90711b36074c6758a7114e6154c82e88e9103a0efc53a80e7871e446203bd135046a05440898d65203a1dbc34488050d4e01dc8a987c119d629c45398a6d20ba2dec5ac88e7258230ec63e882d106616a431e863f1fda21a407388fb061a2974535920909490dfe3b7880522a633ac5388a7303aa154c82e88e9103a0efc53a8023071e27cc1bf913b8506173a89ad12902a2046c0848d65203a1dbc1668f431dca364c7ae8005120e135c76a8f550d3e3abc0988ed70c6944a60a88113022e0be488cc45f0529252e17e894b060535be177828c9997189c011805b0fbe332c40286a7079e4d7c6b7873a9e9f1f7c0118c1f0e7632ac18891190451002e00487df00461a2465d800b13c93b560698f52801700243968ff70c963b54403800b1e9d449e1448325059d44960868792a2470bb43b4511b81260a1432a51118cf60884888511984fe0a72888c9c700422732887c67b14cd155e2f4855692d3177c4b48fce8f6b1ed47a1506b803641aa647c50321a24c14647510d993635c2090c12106053a6e4a38e9a8c37144c23e405780ae186a7fbc1f71aea1b7a1cec7df073913d601187df02a204c4838870908aa31240e086bb1fee13d2872c7b10e0a3d226b2c1bf21c90e761ce870b05e21cea6b1c5ff0f09094e6ab8b5b1af509066b28d631aca094c1204e659cca2d547a14fa988f63df606091509b9b1c246e64aef994a173a11ac23515dd18c62f486309bbf1c3c19442b58d0a0ad2219c709083d10b67d484331b6210b46ce4433886610bc7be45d79b263d647a184311b263ab47ac8ddf1e8609142eb42b581860ad287fd1a30b9d43ee28185050a1e095214ec601053941ae00c817119cd417e9af83ce9aeb19343288c96983b35d43d88c1c8d2f03c4172460982e215fa126c69720d63712120cd83049a395211ac2350481145681786ff0a2a145c30492c69ac7417c6b142418482358a87cc5370a0143de37390ff2099372e6e58f609f072f1c5bb838b14753a467c182751d212dbe5b78b93070a295287acbc119f22dda879ca9d15060e1c53b41998332107a0bbca9d071627da01bc177006d43c65b58b8f070e301a871c38f25f942162458b84908b26cc30a8845125e2b2a6e1cdc320a906664068a04831b06640c681d09d7f05a42a040e9801203a20cac6ed0a0906260ca818903a103d63db8ebe81e303c407a4f778cee183270ec6f30605272e3f089ca9c2f42142e3820c99cb3bdc70484df1e4114a62818505169214a46724adda1c62b745548613155537766ee8f2891c33ddc74044e19c3a238427048f191e21412325c64b1c2d3f0e6558e269eef28347bb4ccda27633326e1c0411b85238670e88e109be3f0a875c7e10e6d3dee2b9921b0add2bae5758f7a8687)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34a2330cef31e063c5c7028f150c82198249ec93d1fdd388e478819e8d7f143c30386bf0e2d384e4e0814e8f171eb43d9878a942b04ac50a4deb833e0a326f3c2f905290a061c7828105152bb657685709bc31d5c5a6c7db0f1503de92280f715112816502841e95d72d345754dcd8c1e273a6cfce131e8213647a84d359e6a09ba2f0cb3f17d20cc45c341558bc20552520ca411316289a68ccc2316691d6e80b875a8f5f1ebc8ed46618bb61984832903498ef2c449388a8a821726640854c739842053c09587dc8217042c0a74711997e480c388908e962732dc1364af395e6346483949a58c262c4a3adc75b0b9d0cae141828c863b008c4d2831d06552d365a68d9e8973008425c902c8c3f3bfc30f8e5c98df085c8fb4abb96622aea3b9c6d50ee52916522845889a313742688f1e855f445474482ae87b3171479043d787ae0f647b848f9971a0aec58440a7801232ea043c08711f2029a5f6c2bb160d17162e28c73149d2ea65329114827f0514024813f022601da3fecd991eda095c775407d9e36135c79540078ffa001c03e42a78f720a9a3afcb7f18ed17166378ba88abf07a45f6436380ce34d20e0c55f038107ee3af81fa80b7171402d41f980460d8a076c1f901d925863e8896095db223c576430f8af60c3a691c64d206107260e490689867153469146b78bce1ada5ecc09318651ad635a8bd891eb199c33488f49b6b047c087802a9b5301cc102826c9b1b0d149074d8b915626fe4df90148f27081400687929327433405588388f731eac3dc42399d063ebc6f382391f4923268168993119135fe09789818e1e2602295c4ef0a55300e09790c897532ea46014ac7a10a2e3a53fcac714511ef60d58a7e839f073c3de901088ef404423b8681083d335e66b8f0e9af32e4c1628c069ad7018c2d74a758dfe27f453a4aaf88f2361c5574d4d94e6233c8084d3b83d248f25fec54b17f934d6154822699ef313c23d4b7984322de24a8c219139906460048ca48007000c7b041858322061464e45e38bc6254473b85d51ce533ce5bb82c5178533ae539847a99c3265c77d4ccf80ca3552665d0871d0123263d588c891f3425447c4ca1801233ca647c009140931de0118c2f0a7924ee3ed893b09962322632cd8d1e6e109479c4c47855a4a8a616cdf104ea380a130c26118f50ab688982ac98474aa405f80c308350ab61568d5d0b6a4b3a5fcc4ed250d2e5672e8ea9046e362a1fac3f523752d665ac82b28fc71f8c7754b838012388a038c07100552dee6678e95188e35aa5bcc2ab13992da60ec859296cb0ab46c34b6383d239fa295ccbd0a552d6667e9154969b095c1258d5a89a73bd477f84d31df12cd6889819f13f92cb689c8f1909a23bda01ac035007e34ea575ce4d1df609446bd45b38b6637842b94ad5815202ac0154abb9dee187c72a4ab1815202ac5584ab5840a00348924ab183c2270461f4aaf88ee11d40608b34950f39745068efe863b339c18e909c855b444c6ae8847234e0ab253fc569156d29ee6d48e531e2609446bf4a6ba41a2b2a50fca1f14d62d341ae8389143d29d66c3822716f2019c23e4a73817a308a538ce2b1fa22f0a4c4c0f1169510263d58408895b36f425648c98f7214620c9c8c913123f2c2968abe830f064c0c381d08a5710342958f4d14e1295e52b8f6a8deb1d5437a45e392a2178c2ec8f8694e332f48564a6d93f2155455649ff93fe2aea535cb63170527fe53584dd13fd29ae74f8f8094bb2fac5c3838716c9295e7b784dd1ec1160e09885190f56160a524c6150d29160e3d887b70b0515761d7855c8f731ec43db87b90b0528fe15a86ff13f927fe2698f7893f73e0c7d1437b85b23d143d8837a93c72e345b48a4e93bb2704858418d831a15ca32ec19703162e5212cc2590cb917462e88c2c92cb21a435249638d1227ec4b2896315622ad48cb8a7a933719041634541911e15024c4c1c7039e3f2a434c3e9093118262478aa68333066400c801b0c110d8680283611805217e0f487e50b3d20ce3e692190f9a1c82278cca1227613c2362cee1141a39222ebc6c50bad201e3b49058900b07a4907477993521e2a20ec57f03a2107405e802a8e832cec5bb833117891bbe3ec86e193c61a9a2ebc39f0bad01c64cc80708d8b044c2e8463f8e1e454a31ec3b31d5e22d22ebc1131859174605580a9133242c227ac09519c113c665090fe899b106420d85bf18c912fe0118dea850b364c1428f42897b2ddc15d8af688671c1c21944ad88ce0742228c70721c90fbe362894a877f023479d42cd9a9a138c6da42b7813a2baa005c26700150a162128f4a84b341941f74213889e00aa0e0c4bd204d05de5438cf91561002e00581c1040a003491d911710960a143b78d6502a2212c005923b19621a9423f9117038205dc87e91150fb209f41668213196e38e45368117222105de0a8884b1b0e38e415b8ee51e46360c536935d04b2046c0bb42cd9af23d646c98f430862398c1c1919121e50a163f281e910924432109c205001a008c28a91bb1a6a01bc37f92f3021645948b3858e82ef2a0c4fb8a93153243bc0bb8e851ccd0706005923b196235943b79153203a070453680df1515070600586891dca3d642eb8d931eb63ab47a185d30862084c14b8807056e0a2452b41398dc21bbc2e741238a06) (ReplayFast.packedGroup 6 0xf2443f8883067e24ac4778a1b0dfa1c8c36585630f22278c2a18590945f0d4c60e49c389221c6434488d519aa433c19a88c310fe2204421891500f638dc06b914504b921d638c87a30fa61a2443a8cd5219e0cd43948c27118521d63368a0b0cd6291c8fb821714360cc4461887f125621d451d43bba152077c615857707760cc442c8a3b0c2628bc4e1866b141631bc5234c4d98de282a615d0a9058a124c66a833521bd20ce3a887d9004636ac633847f1065224e46a8b6f0dce0e0c121889295b31f5c373896b175627ac3514acd959a127a3f6c7cd00f61fb2566c8d516de0e0c14a876920b20a34011896b0fb21a8c38c89e303b233543a88b7709324db41f582cf10b247dc11185e716a5076646a8b6f14521d443ec81d90706008c6d58c8b18ce12fc9d18769215211fc82d8dd3106525ee6e383d1120302841388292907f4bac4f1431391aa2dbc23f83830a8602845148313065a0d3c4fc82c11216293c2b18d3101ae01ec51d456385820cb423f84971476291c03d80b70cde294c81490f68abb125c5234313945223545b7847f01420c4c4fc85631416464c2ae883f0f43294c615885886270c4c3d04563876e28a40ed88d516de0e0c4fc82c10ac6416c18186cb0efa1e0c373887121521efc19a86f91881158e4fc83b7185e2dfc46a8b6f002202442b18a530fae1b9c1db8c1f15b23f0c674456394520b040ed8a2111aa2dbc23f85430f9e0cd448583c9149e220c2cb85630ab6228403b837f149a25340988a4a8f431e845058267120207fa3d0ca2911aa2dbc23f80a12326203c48c855d14a631346988dcd04f1157623f8a290142464c7f4888111da076c2a187cf0b2220dc52783310b2e225c42c812f184204cc0a943139452076c51088d516de11fc0508205001a0c4c2cb855b149a15e40ae87a11c56282c2ae81251992416c0a747a191aa2dbc2b1837f14520e0c01182170436286c56690a906621e8437886e310e2173c14686530f791e862ad8563060625ec3d04acd8dce21844a54313840a28a40ed88d516de11fc01185430142278c3ea859111d623b447988671fd222148c98a0b042e286c1898a53189a127a189cc2f16fe1bf419888c306262944164896b159a01244e648d591aa4e4c51448d58716235265dd09325763f0a64bd15508f514561db8e85184632f428a4bd98c4609ba5e4c26315df018c4724ab794ca0aca53ecec704663c9a40bc2bb1605035e16280d711851ef63a9916e86ab1ef462585eb0de60d523dec3a5052a0e94896917a8cc30e9408283a78f163aea0e8c9fd074e1272082c661074a04143c893a3033a40f489681d10ace0c042c790a10462441c53889a119951de601187d70c4a18ac3bc4107820e47a2082c6e7020a4e8a357c0090e2d04160e8938b1252179c01180a122061abc0ce81050e2d1abe2b381d114e2127c88185e70c5e198411886af04ca17fc7d088e08d5f07442f3862f0c02198413383a50046074433086af0156205a357c5e70c5e180405486af04cd198633086e703a218da3d7cef31e2a3814781803f1ff9090e3d582428cc319841d2828c8cc3312c1d28791033a40f489687af03a2159c0cf81e30eca127c5388661179214823d7d107220617a43de47178f061df465d8aee86ab02ac1ff41d18ace074424c83a50ddd07461d282950f5e0d542b491070cf21f641d28023014202ac0548197020a07447608ca50f7e325c2f38cbb08ba168c31a40fb8e2e131407d41d18f5e0d542b49107014204140cb818b015219e41d280230eae1d4c1af8a7d03a211f45d28d629353123c5f243558cf21f641aa83a500461e443c78ab70bce26a45ec85ff1a9e11f23d7c7d9074a008c7708edf09f61ebc3c784bf13d60a54055818f030632bc76a4ee1874a1e440ce82949dbf06746254ed58bce438417b800a89a727ac88b44d1808632ba03ec4d309a201f201cc039006634b2756c7e721f9186e0e5861a979f29cc5e789e69d5301140a74e9f899e429c4ff4bcf8f6e2f3c23e46af80fe27021eec3dd0d5d3a168fb88569c930d4c3768c1e8b3b16742cf87e509351c463888a889aeb08148fb49a5858a269446142a186f60c941388205054131fe1a28b13842e080c2d58ea515c3020445548338fb2183c311862915c21de437c86cb106517c605b90670be2202215ec2bd123609e255ecee1132e3922434c28912951cd60048d748d8f1eb47f14605a4e22c4a26bc3a11b55083635287df10d107c60f881471d3d07c60a38ef71caa002430281f1132e30a474288311622418c36382f71e4e2af426b8f190e6a0d4426782f71e4e135c78c80ef1e4a0a7c1068f0520361db41798eea8e6b1a7c34e852a8d8f17fc36385e70e6618d2363c735099e3bdc0048f27157a135c78c852b0d3a11a42c281450d8d181677b8e55001208c458c8c7f1e4e426413a8b5509ae2b6c5888f190c0a14ac39ac7350d3e18da74fcaf3151630a256fc559096a2b7c2cf87b125f53a5636a90d325fd3a1656d8c289d07429c85680f3029d39fe03f884a8a8330bc2e390a70142008c082814f02a20714097875f0a821c5c3fd85709ce700cc91b4e659786122c5dc4e639792332a723c0130036020a062c05f018938ae50582bb145135de79990d09a533b7c6bb82511c8d2a4e54b8a930a9627da18fc7bf063e)) (q (ReplayFast.packedGroup 6 0xd3c9d183a11b5612fc3b4828d20b60ece6998150872f18a41d98397088212fc1958716867b0cf41ef459183d24d5a2c1c34f07661d840b78c37071e2ec469a851d03fe415a2bacc6d10b9158e19e8c8d05f60f7c6df85b712fa4e6a2aec1050fb225922a5c679093115161d687c30dfa1e9a2a0c1151071149e5e3850b8a8a2efa284c033007a3522272c4e50f9a1f3c5be44e597a21f545c041cf839e1a048aa9010898b13143e987c9180d13165c787c51725073e3409011039606fc0e384750bfe182c0e784c504d21392274cb8f180a0cc45a144e59d5232ba265c4cf21cd13163409011017a11e42df86110d0211d420b8029808600a21f1cfd50605034617f80d1250101ae3f283e2801b08140068b7f00ce01ac69f432783960c9c74442b1a22a0ac45ec822e89834a8c7cb4421826e0c8a1f9cb7f22a104ce004813281eb03d48b243bb983242ba1dbd2b3050d0dfe0ae852686d737442758dd48417087c31f403b8076344a0fcc023156107ce1cf90cc83b31ac40f9820b105621946a140e7845a170434b40d58996131485c8e47247902e618780e7070a224c85480d5065a0d3c19f8cd510b21bf40ec8b85017234c426a90cf158e29ac85940b9861e039c1c281d9170a02dc06a833f10b20d3c66a81d51126056446a8b6f0706008c3ec896b01720edc87e8f9116ee215c9b68825171246ec6428ccc81732b9c06f8909017221544078b7700f6121483341d983f207640fc830f01ce0e1444990a9092e2b320fcc30f01ce0e1406a833f10b20d3c66a832d112642a446a8b6f070634c486787cb03f22b9c1db80c30d0a2ddc24883eb00f62e343ed83e503d220a41bf90071716152c2609247171224c4544887923c907e64288fe108fe277c5c640d581aa0eea0ecc8d516de277c18780e7070a075444990a911aa2dbc4f18acd03b2470c66a8ae701be2ddc05a8175891e1fb206ac30f01ce0e1444990a911aa2dbc36586f306fe0dac0fc80d513c62b341f990c103b2470c37c87a311ce2b9c06f91eb117503561c281d50706248c4148b7717122e2c37d84a30a96253446b88d9119a231c7f485090a1613a427281b702ea109421080d483f30dac46a8b6f0de60dfc365830f01ce0e1444990a9070634c40fc892310522e245c5854b129a235c495896d16ed07e618780e7070a224c8548d310f9623545b786f306fe1bc41c1802313c6124c5b4855111ce41dc2a08d7f12f62b9c10b81f88a8334c4365889321521354867883e86d70dac18780e7070a224c85488590dfa23545b786f306fe1b8c37883830046157466a8b3d07e607a44148b77171618642a584c1171204c450a8f5926da24ea1f9c8d516de1bcc1bf86cb061e039c1c288932152278c56690d90c1e1a921b5c30f01ce0e1444990a910b223545b786f306fe1bc436583831a622ddc3e586fd0756008c3098f5f171a1c844148931125e24ac5c588d1114224542bc874f0a9615d41f991591a1223f42508b89087a2b9c33287bd076e160a189d1f715cd039e46a8b6f0706039c51790a881cf2d7c5a780e71a620b1418781d711aa2dbc1c1861309220dac42c831319aa270c19a866709650dae0738d3109222d3c19889a486270d3c38c831306d64bd456b436b8922184c16280b5102236a49094313825e0d3c011892913021bc41b540e7861e2d3c0eb88d516de0e0c01187d90b2242a42b18859067e04bc377860f0ea6278c07381e91246441c5b386fb0ef233543118629097e2604189854127451de63e78335058233723a9cb5f070623545b785912152158c44b830f169e075c419848f19aa0cd485146ef870623546d58b6e8b230d4c3d08db28ac70e0c46a8b6f060a157466a8b5f169e0cc418781d70f9e0b041e4887f12561864427455d8ea2008c1a78dab0c4618a418993a3051a1da42e782fb185e09fc61c417982f233e21ddc38311aa2dbc1b5c3030627201c9d1430f94520ea451088d516de0e0c2c8855d1a621f4c2b190a90776293c3ed88751052039c526837f0af21d3c377889710b20c3c3a9878f0a860c4c1b58a4b0e2a1efc326829286d71d3c2bc836a861f23545b783830b220c3c378879106260a52187ca290aba34c42b190a90776293c43a88d516de0e0c4148a4d0af228843a786ef10b20b142c8847f0752008c19f89231afe292c1878cd48ddf1f4c1d483310dfa49644614563945216442ae8d31058a1bbc46a8b6f0dce0e0c3bc8cd50ac63072377c8d516de1b9c23f838321d2090c37789ce8abb23545b780230aba2b6452946ef8a8643ac196890b13c5157646a8b6f070636ac46a8b6f0fb216441c1855d0f1e0c4c9d1455d94521f3c2c8847f11aa2dbc0118a0f19aa28ec160833500f6437c3c6855d149d164646a8b6f07061bbc2c847a180461b9c7514591945234c41c188d516de164466a87a10776277c52747a18dce0d44391c7791b65164651488d516de16441968335065e1e822c8c231145234c416287d3144223545b783831186220448a85912152433c43a87230d3116462c886171475164639188c319a216445234723892228ea2c8c7d70dce220448a8883114209e4505847921d22c5c21e854322b229322b1ca290582076c307832d08fe158c69884b3145221d44498a528ac711fc51482c103b6183c19688d516de0e0c81490a90f9e) (ReplayFast.packedGroup 6 0x2fb44da838b001207a41a7811b2662308450a8ced208635dc79986cb0b9e30cc691910882ff04d406f817f136a1f6425f417f81be033c03c81351c56075c3148623019a133c01185532532417447388e9053221ac40e828b19b60da40bf90ed0da6007a09ac0df019a008c0f08115073e0d3c4c9939a80f3033406780791c561fc447c82810f560cac25e848f05ae04d437d92d28657033403c8e2b01be0bbe08a931b073e0d3c15dc08110f10a0606680791c561fc447c80cf01be1a5c0d986a708fe0a0415d91bb17121bec25e86a305af077416b42bb81be1a5c0d986a708fe033403c8e2b0fe223e40ee80cf0df212f415d82d78c1e4b0c7af832d0d964eaa15dc0df0d2e06cc351428181be1a5c0d986a708fe10043518135819a01e471587f111f2077406787cd022a078406f860f097a48ac44f88eb00e6233491e8d8d17121c04597407995ce0ebc06680cf01be1a5c0d98135080201e414088f90fca16441f292ed0d4e2e2c4da8b851aba11fc2bc87c30e9219cc70888af0a8a1e9c90a8b2e850301e425e80cd019e008c06f869703661f3491588e711a60a04098923b0e4a14648be82ba8503033c3e684bd245623ac46681350802037c5c48cb705ae1c046548b2e80f304d420084bd03aa2b9c06684cf019e1a2406f82310c1e0a0447c87cd2456123c44f88eb11ce01e444e88a9086a38444cb8b851d023a34231883c8503037c3118135019a157c9984135897a075406680cf01be1a5c0d982810df21eac353847f05ae2e2425b81310e2a145c09a923b0c1e0bbc47c81e9248a13bc2d142efa5863d7c19686cb02361f7216bd23b0af6037c34b81b30f561a9c23f86f9097a2b9c1d780cd019e0bbc47c859107ca1a2c5c589b5170a1d243e182d685df037c31486230c1e033c25e869703661eac353847f0df20754066868900461f3491592c3065a0bbc1cb8b9285df268c4cf802306550a0625e8ae71346267c06680cf0d12008c06f869703661c944da87c30502188c31482ef11f248ac195c67105322d3a177c009075e1f942c891bb0d160bba140c009019e037c34b81b300461c944da87c3097a2b9c05a83af019a0a0447c87e50b2246ec97682ef8d4e1efc5e68b89170a11fc3a186fb05af19cc8c182d685031f0c4d1899f0d12008c915867126360d3c08d8b4f00e601fc040838f25c20bec05082df050200aa15dc9b5094225dc5c54299871e0a543b4832b0b9e1b941708dad20b20c02145c2bb15ad077e91d8724819f1a5c4bc40cd8046037c34b81b303be0d3c1cb8b93173a033498d871b04d201fc0678e2b05320a2c1c78b4f19b601ac5c6428b801201fc1a783e3060604cc09e814309ea0a2a14cc34f0e36317c4d3923b22ca1ae41778768819f00241cf83cb022607845168c5f0ac632ca066c0df0d2e06cc011834f072e18a4066839f0796044c40c40cd8c1e1a5c0ef8b91170e037c0d98023069e0e5c5ce8b931c5607542aa80cd0f561f9447c8cdb21ae2d3c37e8f45165d033600481df170e037c34b81b300460d3c1cb8b931c5615545c88b9d15ce033406782631f7615cc2b881e90b063b1c5a782991fb9033e0ef8b8701be1a5c0d98023069e0e5c5c98e2b0aaa2e74067934c83bf008c06f869703660d3c1cb89b503be205a1cbc7d90e4a1d441d08dab27461ec47208769072e0414617905b03fe0bec133832105c9077e34b80df03be23e4035800901be1a5c4b886d503be23e4067807f0fca1d943e78023036603341e58e2b03ae0e2c2aa86a10f2e1d2c7ee8159070309c48848380819f002406f869703661f9435384970eca12f41a7931b211a441c06680cf174d077e34b89710daa037c1a787cf0046077c97f840711d624ac205879700fe175c98d8e2b0c1e0e2c2cc879d0e411e5e15d8ad7158a0cf619e939d1fa91c9600487d91ffe1a8a34bc0df0aea0eea1e6d28b0f2e0aec3ea83b901be0e2c1c38e2b15ae0f3434b8b0c879b2844475892b11a20f3439248d18dfa1bec562930d16091e5e15d81df0772037c011860f0c5a25c4945925f0f2e4a641c186fd160a38ac14a8769158a02ac77344cd88c61332463c009008e49a48ea8c75195e16dc2f584591b7a43e244bc047229d224e08d90c890f3008c84848758b8e31845b848658cf248447d448599a1a20b226ec4dd1c691a4e2f48e9882431bb4090414b80fe052a322c881122a21f448f86590d2617543224855858a458a3bcc6190ef101de004804b00ed214603f808102cd213e3b481ff052917662ef85d91e59152e2a5849e87bb17cc1ee483f80fe020401548338efa1e0c64d482b8c02417a403cca50e7d083e231906081c7038c10747ed9c36387c26f8fba8faf002464e47c5801201da284cf99175d00c62848df5006235821dac3b50e2a1fea3decd5101051e862e08dff04591d3e85b84eb07fe00440098e16800f00f468f9275000e20d22b0c5690ac2163a2d3c1311992169a38bc6e70e2d0dfe3a7837e8973004c25c44e78fb6139a083c12b020d186e3db861a87b702f47c443d787b60f5a3c8c22d0b8207d42da89bf044d1e3e74e8a408ea7091c7a345dd83ba258212cc5dd04b113c601184f08e47008c6c5422383ee088a273c75509cd1c5e1a883a10e451bbe383873e8d631f8439f89cb1d691a5e63693208d0302048668540897f))) (q (q (ReplayFast.packedGroup 6 0xea43a5934b0aaa0f1487683091045031e162887700f2007c0638b91020205ec06781e901962fda067c00900f221dc16280c7172204040d6817b19e6124400f8023171a1f4406781e10bae0e7c4e890cd00e601fc040812105f6150c52f85b301e2028405788a6835b0e84503417b90ee0b140638b91020201e46798491003e008c34186850cfe1b7c24d83cb06063f041d080ce820301e46798b4f003e03f408481170226046c0ae80b914522e1c3428159170a126c2c68fc11719031e00f807901aa031c1d081010606042408b878b02bb25445334101803e01e437186f114ca272206ad257042e1edc13382b30b562b82063c877058a2d3c5c9874b165e1bf406a815d017228a4679849102b207540f482c510ee01e400f8cf3035a031c5c4908d0197285403f80811399031e309815903aa1bf4162801f0252070c05780c701961a6c159886f10e6081444e88671256208418b843b12da05ec1658100838704a42bd83ab003e22b40dc8b8510e6407c88941ad8f6e1a0c342933b170a34545c4415d80f2008c08980df8bae0e7c15d40d5858a21dc5c69343019e4eac3658cf30c263d7a067cb8d17262d3c05c8a2901be0564436910b225d01e603c887709a901e66068078810b17a48704079819e007c33d80790e3206b404286db03862cf45e9911323ee0d0c138827b08fe03540ae86a30532438464f85e706020e0c1cf83a12516166c4368a2883870cfc0aec15d010b06b40678079003e2a145538a8f03ba1f3c247922b11e622140e181d9272a0cb41118aad0fde1264889808504e209ec1cf8e2c810b007c06781c3154e01e4547848f03b22a140ee87cf245623cc4429395065a088c556812f0cf60884011911304e209f413d8e2d010a2772111cdff0cf6088401191c3074236ac24c911323ee09f41118fd525b507660e180cf003e19ec0ec895b0aba02e20ecc383150a007c556838714f20b6425741c3819e2a9c03c81ad151e2a143e7922b11d624ac2478719003e2cf4537928b0b9a102c1c1860f0d9644041d38499155a444c1c3827b14f106b6067801f00f21c640d681c3167a0b0a0e1c01f0cf608843d58023067e07640e1801105af3f540a841ad8582033c36d8079035a0cfc0ae42c38fb22ab454287a9068e0e5453c83871d260a2e3048a8e83b3444400f41c3803e19ec1108023025e0004067815d154e007c33d87bd11ca2a3c022848f029e06fc88a915b04e24e8c825415d819e1b6c03c82c102ba06b659783eb20f9057612082c1003e008c33d8221000228a40978079019e1b6c3e68e47061a010c022907d029e48ac0df88e7051e456c9d1886b04e203548c58b92800304bc00041359fd61ed2067c68b0012007c9b587e50cf61a2403c8719019e04d41ae815d167a1a8c9b68b7110ae4d9c14582c31c8e1ef46a888e5008a172c0f48b4b005a0a541c182d727460bd42ce81ad0a862a2417781c3065207641198eab1bf63adc5cc8dd683b305541eb8e691cda397c1b58e3d1cee39bc73a80e10bf2190404481d8865309d458e42ef8e32133c17782c117390bbe53e8e8e85af007c80e81cb21910b0e00f80790e32033c0ae87e50cf61a8c145936d26ce215c9b58b3d20fa1a241618d971ab209246c78d910082266a161c7e5003e19ec3518f9103d2053414cc00905e604fc14a428b8bd249a40d590e122aa40720aec01f02ba09f433d822100463f54140c1e9184106b6004801f26d61f9433d8d770996070a0aec01f0cf6088414788e5003e3a9488a4135819e007c9b5896f01ab0b045a740cf819e29e44b7801e819f007c9b58a850cf601e438c8023019e2a9406a813526da06b4556838702b906b63f284e70eaa179c745415d826a183c00f936b150a076c3f28079155a1d2c0ae85e7035a4e5443f892b10c62a8456f8a31154506b6556874b150a1f3c19693ab0b2227e4550815914da1b541c08fdc82bb1c645b8936d004618d4870870f20a2211c7b481cb04e20b241948367065a21ac4d64135803e1f9487e40d5803e4dac3f2807914de43f41ae8a8503b6183c9d383870172041455640cf86ba2a7c05b801f26d62a140ed8a8f0fca19ec03c87190a3e05740678b3d14de209455181e90b3a150c3518b7110ae2a2425080d526461fe446e80b9110a4e52067c01f0fca43f400f851f08a62a7c54780790e324db45b888571a2e007c9b587e50cf61a2403c85e70bd2033c38a8aa3080604d42678e7b132e3dca09ac0091546147c55081d309463e2c73c8f93087e31f2067c0090a3e0d743df91bb0ec62a8c1f285670df61bd455080b913f206b407e89a080f301e4067813509aa0a0400f87df05161fbc98984988517189c01186210fbe19ec655888f222647dc59a851504450a060048135003e135433d8079019e1884157802304fe0c447fb8353208904d61ac80ce81bf41e45c640cf95560b0c1608c05181a2e42066ca5316da30244ed89d9232d01e600f807915560b0c1608c051d5a2e4203cc079181e007a03cc35909a9007e43b83bb01be033409a86970366008c0ef89b505de38ac98d807f00f2133c067806b0d4a23e423f8553079a452419888e711d21e5c435881d0f8e351c876836919b6176c00f417f8fca164209ac0cf00f21f3c066802301be1a5c0d986230c5204d471581d702fe23e43f2859107ca) (ReplayFast.packedGroup 6 0xba408e840914e60c722d9c137037e071c1d1830116a6069c2b0856906aa041439589a1154104de0118137015604bc08041378746003c00c8137095e102419f8303156a279a0d6ce1b0fda06b471745a793522eea2d1cbc1140228ea2cdc4af0add16662f380a70b9d16367588c468b0720e40ff441d80da006c0248183031e10722bfcaef0e55074e38481d28afb38e45e0422395be1eac3d482228af7179c34f8fe5032218d2279c4f32261159600f8cac89c3008c4f444c78fc2312224ac13319dd10464098ff306710da644c841083af4db45b8802307e2179c58d86ae83a7423c8dd81e90fc2343c6508fc0826b04d4362418786d2074c236849b0cf61eec98284c681b3076c06c40b1804622ac13e849480770e7c0d181e1007602c414a81118086062c19540b1869e02c2085c7e50d4502c60f0895f03c2068c01d80b10216053c0e2811100864092088c03b0162068c0f0810b029e04ac01181f3005502c6011800f003204b40c388388077008c01d80b1001e00640eb40b1834607842ce803b0162008c085814f192204ac0218e4e8217008c088813d020102c60f080230396017c05e8e12807707840d181470076071c02f8029034900ee0d18147065a4bbc23f81e10b3a343c5f98dc10216159c28b815f02ca00ec2318fd7248a16dc2e383ff0dee132c05840d78046020403f810081632eec5c38be9134a2f9a01dc1a30282051c19692ef08fe07842cf87ad0f8216746878bf31b82042c039817308fa10042bd8081008618dc00a81a9070615942f185050c6e2b742708bbb170e2fa45f38fd901ae48bc43f80b1113a00ec21b45658346051c0a092ef03c216742cf87ad08fa15ec02184290351042e0d181e123aa011c7008565242e1fe4085859d0f5a05042bd857d00fe0304463847c8afb07840d191d50aca3804023810b004600a461a457b804611ac032810083f3078401181f9015202ac1d38183187d12564cc8dc88347044c24a812d1fbe07841cf81f9034510361d3841a822b1c34206410b804607842b287f9022a33b462287a90f5a05440a78043025a04ac085853d159e35042ce893d077d15e62c287052089158e1d08c1c8abf2654849455d83b61de207bc13103d2118c23380f71b91151637886e3139114ae2ef91411f9d022605b90bd14b202248d2448b948e122c52840098012169a28cc009100d145e0048d2a81cf002407342b180120ac228ac0091a350616004818489eb002427a44d180121342274c0091975139e0048a0489bf00246bb431f80120c7a09fc009027d13760048d3489b700246b8431d80120c720c9c00903251356004852a831b00240c641878012061a25fc009131112b600484ac83a700240e941998012066225bc0090cb912be0048d3e883b002420e44538012443221fc0091d5d10ee004906a886b00247fb40f1801203c20c4c00903111096004864a881700247e1440780123fd21ffc00919450fae0048fca87c700247e243d780121e021e6c0090f090f160048e268777002467343b380121ada1d3c0090afd0e5e0048ab2872b002462b43818012302a1b5c00916950da60048abe86cf002465c4347801232ca195c009195d0ca60049000862f0024653430980121b02177c00913790b2e00487fa8587002471242bb858a124c4c542a980121f643aa8ca48447482c25a8bb28437019447241f796e20fc20ecc1d9012241641d981d9812207dc05581d7822620e20e1c0430c9106b626f84dc82f7002427a8286824307a40028d9302a2054c8469105025a3d0c21884251eb249c47a540df82260cea06ac8bb167903462168e991f41031e0048d2f03fd02ee00487e11ec617da03cc0110042057200fc079069e007a035cab52735007e0358151018e01e4035801f04ce086405d911504fa033e0118fd48177008c05d8d05055227048af40cd801213d47e2406b80f2020403f80c724a61a2400f802319fe034410b826321fa1a94067806b0fb211fc88980c304e2037c4cc827b02020334090817b066203520bdcb4f14522e344368b9282432cac50d8b4110da2d1a066c0cd18010356004801f004601e403f8081018e33fc0688263019e030c87e80df01aa06ec7e240d5803e008c03c807f0102031c67f80d104c6033c87e911301be266413f821b01aa00142e741018012078469340df9fb6007a06acfd523f9034600f9089018d033e0359306819700240a880811f89031e43b8079003e03544b780c70196033c1d081ad1c3a0bec18184e917ce4a0435e86f105ca272400980c307fe2f6c24d8d9f090a33ca067c0cb018e21dc5c781db003e01e44b78b6b01aa008c8788d7901a2037c52880cf17b6444c8fb8271231621ac43d894509d21bb45fb826319b1037e0f085d7073e1a02068c0c700f2032c0118be701a2037c52840d1803e01e443b896f018e2dac6bc874b21e213140658b8f03b603545a18555019e2f6c889827123164294437886b119a21ec49c89450eea13a436584db01a231649c48bf0819f007c03c887712de031c5b5815901962e3c0ed80d51686116c05b80cf19de33cc4128bf0819f274c4eb8fcd232e2ffa065c01f00f221dc4b780c716d603545a18b8f01fa042408b8113023605745288be70cca1a145ed857d019e13140658d78819f21c400f40c7803e25bc06340cb83ae)) (q (ReplayFast.packedGroup 6 0xefc630887502be002c02181330b05057e07c84250c9e119c862870b202a3f4a07cc47d13fa3df2006c02306a61ce424c869d2206189c56c805b001a03e421a857b111e00ec24c869d22062dfc2b888e50b3a002c0df901522a103e601187390fbe48cc38580f90d5641ec14e89870ebe002a006c35300d21f7c3768e3f22061a740068499246248cc6178579189203e42e490d0801b008c1df800d0016010c2a081fe801b0efc84d86ed0fbe065439d8c1f001a1c2c1e240f98c4e008c38283110e161cbc228828310d103a63858fd280db007c614406980d204cc3ef815f009203e4012869d00da03a40dc80ac81d303e403486210046063c0c1841d1d8a11ac0748ad481f31f7c03480f90e6e0bdc65840f980461c1c07c415f8046440c81184fb0b6a1cdc07cc1e3083a2dfa053c36b060101a602d8069014e48c424b899c814f016c03487df0046152c24c896524a211ac3139103043601b4399840719321414281888f259a166a036c7df0016057c03787b1081501a60348c2f0036004c8bd839f1c7e49c405380f9144901a603487df03c601b40b1873705ea32c20b1c0690fbe078c6aa8e9700da0a240f8917b004600943108627192a23944f5888f02be0ab434583810ad60d3439981ad120e26e2036c0690fbe078c6aa917b004601b401285a511ca057c0ce836b0e660c02036c7df00d23554351406980da2dfc03484af0fbe0624032806f22f6002c88f8341004602842a584991a6e105c107830106d6058c0fd84f113ca17b2107d17b00161f7c399896483e3109410740a78fbe029c01180250c4e1ccc396914f1356057a0f1c7b10e12139a053c0a70d7619e450b419d8e160d040afc627004a1f7c005873b072e2d9209ac05f08f900de0af8af8804b00dc00f8024806f007c01b40e19d1a265c7bf40519bee138c747403780a2382479286290d1208c472a803d2046376c48193a10b5a1904321882d1e0a3b3445e80371e4e25a4790874f07ee067c78c84cf026900de79282310c5201448118e551bb64e8441a83e71c12067426784f7006e3c82028ce091e4a3bdc72a85e50d1208c48cc89971062133c59884d920c62494070404d99ee325a012c02500a2099c11886891e4a39546c181f10066155c27d84f91e4e25a47904025809a014431486230462008c1328045251e3c947508ee51e02078c2d6863b0c82190c2e78f051d9a1454012801b221e34041ae82e11dba0c1c4c2883b05a5009602280ed01ba3b740128f1883c71a247928c7d1ca9013602886290462008c3448f251caa31f431d86410c861ee47828ecd013a078c13381f126fa013481641e3808a33ec464806501b90746690817083730bcc3b441358a3e12c2084c03315a5024e247852680a3024c1478263181a046c2ab81b9012618b43148a370c4608c414a813503a2042408b82f916f2055425e822f1b0601445438445247239320e8c11b0aae06e41188217097a30a209ac231026906e608d85570126098c11886890372007c6ed8e551e4a347478241b99bca4bcc0cdc01f162102a60f48d02812702a45bf809281eb19047ba4093815241643168629146e098c011808d0122024c158912301e902a6024862d0c5228dc011819b031e060c1dd81b90f2602a45d2828d01de2134464827f098106e60c78183077618a413182310356007c63b8c28834f168c87a419da20e3bda070c62d0766179c94383f10d5a3c446df82311e3a3b6c70385df01c200f47e7882d10b60b5488382311dea067421781a71b02265c7718263060e37e20d3c26515b506765068ef4832f003c7fc418b849208f46f741778bce06443194173993608aa06bc0d72341057e05a80d8826f11a420c411d804626aa086c565201d041e2b2925a820b15940dc41018aca1fda07dc56511fd02c62b288fa812f1b8c37888ce8063007c1d28295074a0a3401183a503c2044c86680ab1332025c08283550062159c3b280b10b7e16dc2e386510c9a09fc3298ebb1b4204042a185690f06062c2578e97021a00ac25b80fb0e2a041c117872a820f1c540898097074a078c2b381071c8a1afc17d8475065a0d3c23f8b96820f0e940f08113219a00c4011810705d620e2086c0690182017c24e8fcd1c721eba080cda1074a16fc08283550046078408990cd133200c46a781a70202057c0868a2313a22cb408e872b154104760319013045104361d28c168163008c1d281e102264334055899900621b8c37885cf01621b1c6a781a7121a0e440808e57044a299a058c02300621b8c37885cf0162306c0cf8105074a36ac0f08113219a02ac4cc83550ace1d943c1877d1066323c3958bf5021a0bac56493390f5e07440bd410d80460e940f08113132502c608283a5006227441a7883304d1025e3738031879600c2033c0971a05015e2698caa8063312c055866103c60e8c033810d02260c0479f818b032e159c1968569051a0d5408292e501620554054824319be15842a180230eca05cc4cc84af06c61cac0188525219605da018c72b17ea008c14b827f23ee173c24e85ef0c1a047429080151bfa2d5c599803100ad02c62e389f305c602c4167411d9ca6381466b8f16821b044c1d1887880cf0e8c011813701560434181808d074606744e0840900ce279a086c0ab026e02340df81c70746008c2d9819d021a) (q (ReplayFast.packedGroup 6 0x292c37d801f03b60f2443f892b14761ca446681e9041e10ac380850d143604941a28152841f07ac51481f100ce076c1078a1b068a364a107c087149628ec09481b9104d07c600f806703d628a401787cf03b60f2443f892b010e292c52881a1147507ae1a48067033b007c772406782420cb40178955003e1f3c1988335143627e4097809f149e07a451d819d14a231fc50580671e8a0b643d890db040a08740f5907710f6492c1c1837b06fa13d44288fd5100907ae225868b148d019e51d819d14a231fc505809f149e1f940ed8dff005e1f3c1dc8955003e288418783c710f641dc4358067040a112c523849718cd019e3f281e9025e021c4aa8ca9064616ac3d887b705922054526817f087e07ac040807f1d7e05a4033802a83d72014898800a833b021c525802f003e120c5238c4d0922184c0ed83b9003e02d490982bd040a0e0c19280b8813f0ee404f8a510576411c1c180b911ce0c941bd9077042e09c41e88a0a813f00bc3e78c7f141628ec05a83b9003e123c915898b11ce0e0c05c90770541021e43b8a29045628ec0438a4f10ee28a400f8d06810f21dc514809f005f021c196802f14a207ac00f81f1145226dc51d41279db2424a043c02f14a207ac529801f010e049c1ac812f0d6607bc9848a29040a282c33680b5054a0b6405c412794a6049c1ac8a28824f286c043823103d600bc528849303ba161c529895312ae0ee41078a4b02521c0c51d849f245a0ec415d91cf148e0e0c05c84012422049c505408783d600bc528858714a6007c4fc81f11452083c525819d0436286c381832f118221fc43d886720ee365415c80868437294c0178a5103d607c45148493003e04bc4878228833b294c0178a5103d6161c0f88a29041e292c4fc819d0436286a0cec02f14a2291c33581eb0926077400f81290e060cbc46084b3033a21fc12292f0843704bc529802f14a207ac514890f061e0aea0f8c35914a500be017876f005e0d3452940879aea282a017c02f148e19e451481eb14a6255400f8a3b091e341c4c580b9010e00942d289f90e160cbc50d4087947600bc52386791452294c3ef81eb24a243f44fc8a0b00f61292017c1f103d6122451487d503ba294c00f8593131633c447388ed017241dc4548fe906ba4724017808719fe282a043ccd3010e46c20f8c1eb145227e451d87d5003e01ec67841eb94a6022452741e3890a17c20dcc01f08fe125c2f88a46833b29443e9801f148e122c3c640898112048643b8a288113067404489f903e2078c52381b90241078e0ce8fc108b6126a0cec08913f23f0423f868b1476291c03d936b1452250c4048fe9115222040ce81b9865e078a0cec1db016e007c1e4819d0f32448452540899a1e1f8400f835b03d628a410f80890d1621740128a3b0f6233641b381b1159102261ad81eb1452087c0f4808914aa33d40588935037102c624d8fc0811307ac5148fc1011202e44b7821a811307ac5148a510fa61a1c50d835b043e292c38181db075a343c2a187e1003e0f1c43d887d123e022405887750cda19ac3658a0b148e336439d80c30c561c144e4408983d628a40ed8a510fa6007c1e38881122a220c458835b1f8211fc687854312a6255c3cf87450e961d243a386990c8a288430780892576291c0dc80c322b508ae196801f077228ec10f8a53013e0cc45278a1b091e1c547a28229861e262a10fc3b91476007c01181310e121e549c481f10fbe1cec65886bb13ca009476b86270cea0b2c40080dd1d2e0c3c0f4888f149e1714247912a817b007c254409f8262007c0f4809f0d16291c51d859d017a0674039807b029a27e413b8025151502f619683311f62286a04fc1e9001204c44aa822b19de4234022822906620cd450d89f92072366c817821f1dce41fc08d858f2406145405e816d09ea027a114c22914a108ae528832d045328ec112c491134907c6528820f1f8207c410dc1b90935083e1a98a4f043623cc44287950802083c52389552712148c1dc87d3003e492c05c838312aa254c4ab8c630bba456c505421b949e124c471420f8926076c3e9801f016e19ac6e2824d090e40cc459860f110a230c925832d0ee22bc452a41f19f82126c68787e103d24e243ca868509aa30420dcc7e114762944505894913f20d6c687895518c606e43ca938909aa33ba0dcca3b14a2282c4a489f90d0e286c7e0847f0fa6255400f8a4b0e0604a40f881b9249507c60f4835b142a1f841dc801f070602e40f8807300fe02044288811005629cc6e4860f0e7e424c638861a83e307a4687815102a609dc0968c76837321fc4418881119a203c48a850d11b610ac13c412194763f0423f8d0f14a2230c441880f0372282c4a488db13f201cc1ad812083732944461887f10ce1f845258685018606e474b8cab143604a418a41b98372078e9898a1a8373030c34288c310fe219c4668d0f1496365410282b5037211f4297819e8373292c2008700833b076c00f80b7033a1e34833866f0f32202452988a9236e1e520cec4851475065608d86c2831f06ec19b418980460a9c2ff83f4800f175412880068307009413541638f221caa06ec023026241c4847814f00ca31d406e415f899e2e0c4d0400d801a00946dc8351001901a624c8c75007607fa006c35300d21f7c011805b0e72189c881869d001a) (ReplayFast.packedGroup 6 0x80427c84f70ab243244c88bfb024a2e44604844701922562159ca8d0402007c137926923aa16d42f5899105fe0c0c1c182c900e611fc00f89d5061e2e440ed8309110621ec407886b20ce036c46d8bdd036a2c343428d510566444c612827106ca2db2187c3d3181a127a184c01f249644cc3e48c0107ca3022137c201003e054427d899104de0c1e5938aaa84830d8444442018482080439e42ef95ba3c8a16dc34f02ed023e0ff808f011a145c0ce42d5852e4542136c4ed144507c634e81f0847302d40ed87d324960af443d860f20ee112413642158aaa15345f141f589222e3a0f7c0b9157106f60de800a830b39346ab84311cb105de012826e81bf3f0400bc01d05aa037a009c013185a005c72d82751df9005e00b827509563bc442c8dd8802f373c7288e4d002e221a06fc353003a3edc63a80df0dd64dcc63d817713aa06120bbc01d0b0a391c06f80231f6e1b9c0bb8c7502860bbc14783770ec614cc16d40df86a600747db8c751c8e008c60f8f2f1956172c06f814305de071c0c2c2b30c21037e1a98f2f183e32ac72382ff06060dac1b6828e803b0d4c1478627004a07d459b801d1c8e188421a85790fb900760128045028e050c04187d7003a15e408980df0106018c0f7894b05fa05bc662829281bf0e3c0128045229e051c00e85791c8e04f495e814324c2429c31380230fbe322463a811301061f5c0b888df2086037c1c1815701fa1c640c292a70a860a3c138808300c600bc0ea817d103621ac10a918c830b429c2b98499129e3a7c444823881bf307c5d5401d804a011404181430fae051c31386210fbe1cb418385c70e6a10947a4801d030a037a183c02318c10b8e1a98dba85c314547ea42db9a1e127a16ac7e1093d026e3ef83e8805729cc015901101363722169ce97212610d439d42bb802a321a15cce65092212145ed42b188fe29c451a894e855f00c4017423b8f9222fc11d42a78d56194c25642a5803e3c42150d2bb0b750a762f380d285071edc35f847c826b019409a41c38022070a06ec13101ba146a13fc15100460cec021883884fb313c4ea427980de3202135c5ff01a509860ee81d5146509362008f6483eb018c63d801522a1072e3f084e8837b00048a840058cc618041c681c5037a098c09784dd004a072c0fa80050bce27242e386df0c5d00163318601071a07140de8263025e137400289e102563cbc08b815c800b1804331800501a5091627a828e806b010401a403f807e00f495842238ab2088a121c5bf0b6e034a0c8c19101a5027e04f82418bd249a47ab409f8bd23fbc00891030482034c51b85bf013e481c308409f813e17a412080d30d3e06442fd8a371fde00449349103051e2d641b842418bd23fbc0089103052a0a3c1208c990d3a0d446a2424186e2087c1309206847b1bec2ae417382e61caa110c01f1e2503c6181830101e20c6c1724195977a123c5f740e3916a143c1fd40d38c6a009431740858096117a00ac67b00023e440a3904302920054214801f20dd0056012867b0ece1ef2009ce5d04ea3bfa000c0250002004c772869f1ea6001433d8023156e2994300838d222a09fc2e78e210b96034c6c94013a112299433d80131aa200043d580250fca1a7c88a827d04fe172c011860120861e844e38fd50b9e010c2f3906f002a0214908909f1cc502161238b72802700043ec87e70d3e009433d8d65203a44548ad8601071a054c0f08de5051209044fa8d991dd6034c7b34001804a19ec0008013008a1ef2009c02500021fbc23f867b1aca407488a915b0c020e34138827d02a607a40f09059052a09041d0904a8003000417f8025043e19ec2f390e113aa0aca000c0250cf6000484580850026006c99a8ff900150216184896f05c9000633d83090fde009410f80230442021482187bd11ca04bc000936d1c8e00b4022814f037e07a4496911520a20c842cc8e9706ea4e8c3b180e322fa0652071c02526da3a5c3b1851f21c2391c821847f01c646ec7c684011662258c5f28be9176a2eea071c025099610fc4b1800501c6091c7f840e39bee3a1c0718e8e810b009410f867b00464db404282b30016072c2f48dde810b009410f867b21c202142f382db1dde2ea411e829500922d4a11ec28912fd08ae1d683a907562ca210fc353043d08a621d822c843f303c3108025043e1c2c8228435222a41046b78326843f303c3138621004a19ec1578435183e09fc719421b87161dea107c2311ad61caa105c0230b6a16fc10541f1804a15ea0f5c76d1cb506e639684250b3104861cf939b0ed202ac35c409fa2060a52043c77d0f063a5a033c21d0841017601286a4805f00bc02e89f9010e292c37d80671452157451d4067981a00bc38c805d13f23b245288067010e292c37d8acb1266221409080671185017603381eb145206e4527805d0aee294202ec1eb1452019c017808714961bec0dc8a4f03ba007c62087cf114621fc49587290baa219c46684a904621a24683848900ba286c1a2809e80bb365438085f311960174804840e837300bc0f58a290f9e019c0438a4b0df6007c0ed83c910fe220c466892b101e07c451d8729041e01cc10d8a1b0252403438081b9148e1004213921111b6282a10dc20f010e07c451d802500ce0d142e1800524d24e7a107c02f03d628a43e78067010e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fac0bf802f22c6220c4778183029a00bc00f813324a62e1c8b1888311de060c407813324a62e1c0ed8025003e4bb45ea906700e60c720c1cbe5135245220bfcbe90266494c5c3801f022600ec5f289a90db206942f0832714b9053624292ed17a904ce5508bbb00f62eec099814d17ca05fc1ac8b87094a087c581417f97ca2eec00f8be7091a0b220a6cbbb02662a8400f8fc106b202245c381d5029a2f9c24d861712921f4c58191f7040a34449898d72829b04cc1ac8b871542087c2a48b0317aa342c9898b3e82672a8400f8be9029a04cc7888bbb00f605fc5f2849717aa02dc6068b8706c219ba0bfc7cd03ba164c479888513de30345c3413382662f542428bba826704cc0a6868b08fe408484b414d829a39ac0a6847f02664ae20a6c133029a4c045c3414d829a00ec01781d5003e2fa45f387cb21ba2a841b0874d19a219b45ea8b0323ee2eec102807b1a2105365f38be5029a2e1c1b08576829b4c04099c17f030604cc0a6418382fe39ac3f4814c82ff1f945f287e7170e0d845f4801f0db22eea0a6cb8706c22fa43e7801f03b60f2444188ef029a2fac3ed8be51cd628420a6cbe7170e0d8486e8be90f9e007c0ed83c91102245455087650fd605342488bba829b1f3c7888341149216543b586371e5104ce00f8f1126d6127a008c13300221a92099c6a5069e04ca008c499021619dc3f290fd03d242fc13b81b11fbe053476284810e56060c3f2810b0cea43f488b803b181a2eac00880a122f605fc0d9839c8023184400891170d4a126408581e90fca0fe485f827709d63f7c50b84530e562a3c0d9c01f15f904ce24c81e9007631d47238069008e4754195817f03a1025604a809d08f903360e391a881334a3c42583cc81230094009408b822607ca009c01f06e2004c04c8bc90266008c821803b03d212544ea8a1503fe1d7c61084430122022c24d847d0bf619f47ca829f27161f72045cd4b0115026601d80c680270dc4011904303d20df41318265010201fc147827d05a6116c8fb809903661eb49c592b908ca11b4066813d1662004a169c01f06ed026613e824306e20df4147826303d247dc308809d012a02641bd427d86e20df4147826503d200ec01187e10c5618941c082d3086a1c1486293a304f90e06312828f0c9a3e521bec0df0c6d0dee23e832908850dde24d82b91e2109f691987ff098e008c9538f85093611f40e389d504fa2bb21b8ca7106db007c16443658e120d4c06e436195420cd45f44343804a43f20efc02512d6077a15fc2bf016a07548b1838b0473220c11c880f23e50a8e83b890105450a5e38286c884f32e041c58a42841700946c3820a80b3016424c8029043e0a3413c827b004a47dc51b8c9f060109e614a80bf8ed21fca02cc059004a0cfc1a14059804a00a414b8857002a02fc58c909f1f5a3a046d38ebd1f1e3eac2ed803300b2247205fc01510ae087c51b85e91f421fbc8c88025193e23140148191065a0c040898be1143e1f8a014c5e70cf6087c51b901d017e0a540148b588323314424c8031052a1da40429059051a40a412187d90322179c22090371c460b3c4fe91f704f20c020c8c243032228dc3ab91f7059d0d56011872f0b490d363ac875d0abd0d262e584e8868f431c049898a86830cd430a874d07921e8c446433b83c23082054c84b1aca02a219bc1130ba10c9e19f83de855f0e7c4e841638462058a154c03b171907ce0f081f284af2e6c12b824b1ad108be6b586ff03d9084e1a38e7f045d05d60ee8174811300ec04440d7869e035a105c02510c9052e096814a826f1c1c28c40f3804a135a060c0f3018104263018136808301040844027804e12e20e0c3450415069600f8fc6832b007c4fd418b8bce1aba09cc0230eb5047e0c59074821f008c62e41038f421bda060c5111cfa4b32049c0930b0e253c2a1847f14e2030408185a70aa20aba081c7550cf247bc44a844d004604e415486a48183161c4a78a710cf2008c04985890b16150c23f848f178e154c2a7802f1776040c0ca810f0182100449b832d003e2ddc1e4887f119a1c0419f8b3a818311fc4a7802314e2059433c847b07b606fc0608db50425043e23f894f004629c408181650cf20324087811f22d60c9c908847b037e03040e081a50a7a002c0bb84da823f11fc4a7802314e2040c064810f02ca19e408f847b037e0304109c1a503822b5208fc5b50046040c0648cb7082e002c61e81650976047c021913e823f084c6a6410f8cf2043c08f8a7319d61a441938417089e36d20e0d1cd03810c9e9478cb70015040e0b28679020612d4815853b0f621ea422788a51b6a104c44784730a01024e049848f177e151c157432399de338c2768c5309863a0a190ca7523ed09fe0f0839f022607ce0f9827e842b00bc10a8bfd17d50c765458c6b15f90c56637831189363c4216ec3a105ba32d445c87130d690c2619680bc8593127c78842b3a3aa0aca064c2c901910ace898815080c31f948ea85af00c2432427c90be84df2a9c00f87ab0fce1f645428fb31f7e12a47a28b3c81930324072c01f1e22027c15940c988fe209c06485e908fe03944a78fef0cf211ec007826e81cb080416480e501910b2601280c884df16bc6b240c9803e0acc78886a514e203248ea826e81930acc4ef92ef007600bc1e9801f1e22) (ReplayFast.packedGroup 6 0x7c01b4361867a0d041b0836d070e2d7a1b6c02504621a2400f8eed1eda392c2e98c3b105e3fec30e85a918f90d8602e847f01e615d419e83b901ae007c1cf878e86bb017423f80f30aea0cf41dc80d7003e4e6c3c74341867a017423f85750772035c7f38bc1003e0cf48b1887b10d6017423f80252476445c424834101420a54147838f04e20d668c58b5e86830e2c3e4916115ed0cf69298b76856f077415b803b16f90cee77e876d1dfd0cae23f86a4864f2a645418fc91cc244aa192c0252476017423f831524a609fc03080230a961c9400f80c91592065218acbad064e0c9465b8314864f009475d432580c20834192846300b90c96040807f04fe018401183250ae615bc0b4917d0f62459a192c061010201fc13f801f004a008c88b8e1907b10c56012826885fb010c33c805d22b901a6030820d0cf201a417e8025001a010c8ae42fd803a01a2106c94f09320a92034c20d00c3209c3f2806900c20d0c04f86a304d207a442f848104ee053a034c3d30fca0674034802524761a8c6588ccf0f362b2406b4069833a125c1e9806905fa005c59e8001190e00ec0f4812f21b6053c176884e85fb06741e987e524761a8c6588bb722a62cf216ec08103d201fc1f142db803e01cc5db872b15562a443bb8a82859b2ee45bb8af71e7a19cc25342bd904e15ba14dc4eb24fd08ee3f287ee823b04743534239807627dc0ed87cf0e320ee400f833f033a035c127812115522984336823905362a7473091630aaa08ec15e887b152e1c740838c3706290a6e1dc8719067e06740908a610076076c267892307420b7454a882914ee399c54b8a93053508e61dc87190242298406b8aa9049e1c7c36a82bd153a0b7473340dd867e037210bc74b1925077e0ed80b504720f1a090cae9065a1d0410b80d704ce004c97a40d78e820cb4574812103be2c4c572824f16262b940ee812f0046007c471898b11da0b6c7f4807301b602bc06b82fc83bf04841228ae90e8231fc57c412195d20b345bb82450e822ba40ed80b509ca007c090924b1106203c06d807305b5048616d807311b63fa447688e3004a008c0ef923b0242390a17ec1df05f9091601d81e90e8204bc574802500460cb438d923b0d721f14122431d82260cea18aca77066a2d82127cbc5049e0c5419a828a862b093c1668a70849f2f143a08b1f049d0bf61c18a1f043b0c9410e82f180460cf2127c03b005e093c23f854325dd0b4e01292d8849f00ec7c181db0f9e007c1e388831042093c07e82d2849f093c8768bbf186e2d7a169c12f065a4322166c47f00b90b262ad839309910aee0898966856f07540ed8a26854732dc134420186a60802125c149118d09261a982490e7a13ec27b85eb07fa0542124c5e9220a05448218c830e7908ce1d0834f05fa0bec67e854480a308cc028824b04922cc2125c2cd1b3908ce1198051054638c41258b3085472e8415d8012846701441198b3080a30144738428792361a5213ec20523ee2c2212bc2571b6d099630986171555065e0cb80e481db045c07641978d26065c219904484231bdc3c1877d09cd07de0cf828e80e34e7c00982848037008c0078019003601fc6b2807083af126c4ef4191828601140a380230a2a119c1f1410f808a051c1cd810f0322051c2b141918106018c63a8e470c6e1cac1d08aab132214943c58a5e821f01140418063229e391c0a384fb05e2108437386f10dc60e6c31b872b021e2aa44908f9a8313391c1958c7502e10366020905481a702d441b80d9054621ea014d30f03220bdc17a80250e66179c0eb802903c2487c4d890bb1a9e440c0b280d303ee3b5c1ff40298e660bd417582f70322075c2f3802503ee090c0c480d30bfe0844146876900520a1a108c2430a3a0de422c8211104e17141588fa68423027c13e829483af009439982f503ae133c2f380d30bf617fc1328a3704860b240c88bf905ee0bac606828d052a213c3b482b70142117c5ac8287116a00b41ae821116320e72108d2d7256e2c44632933f0bbe222c1088233049235b2164c02503c204460d181112735064637982f5004a1ccc0eb819084fb14746178d4084d7177c32d426589ee075a0f9c0b70cd641b48a6403f807e37ca077ce9f13fe03bc0d64183893e060a0f8c70b079d062e6288057004a1a7401893a303e6062c51b86010bce2dfc1169151207641641d08b52831707cc02b82430d3a008c132818b03e21dfc0c8d0c3032109969d181f304c6015c121869d08820e841468b59059d098e01880c683e74e8c8818031004a07cc841800a83e74e8c0008031004a0fca02bc69d00461f64012800d00ae087c2038017079e027c005400983d200220e8c3530ac5070e3158ba281170e7c196808a836332fc0f6418394e23c420bfcdf104a238320a6c06509cd04ce8fa8d2881cb17a41354089977604cc1a78089029a2f9c2488183026608c400f817f16060c542f080e5157905fe099817f029a060c044803b005e2f9c5f48613170e076c248801f0cda0afc15e84b317d602e416e85e0811305345f3849103062e1c0bf8133138a07a41ad80890162080450a8c63034a2c0c15f871717d5069603c815d107e045c0e1804e830705fc8bf813282ff05345f38be5091a0db20a6c14d0aea04ca0a6c14d026627140ef414d8266494c5c38025003e)) (q (ReplayFast.packedGroup 6 0x343c7e093890e1213bc32380171a750456064800a815f2cbc03581e9015e0d945c840af950a02bc035803b005e075409881e90112007c37e833316ee16c430c81750d16209c42f8b8508fe419c405889d125610e49a2872708022e4c36591bb151233d408a805082eb2a145bb806b007600bc0ea801f171e07846a98c13108a2b9c6ba8b84815f01ec5bb406b803e060c5bb817503a22e4c5c6848f03ba007c1068679035200bc8a488ed1fd24944542807b01b602bc05a806b15cd06a60ba835304fd05d65c68b77003e2e443e681b7150a01ec0ba8cf1035202bc05a8b850cf22b9c035802f03df000c13f406b8d12123c4cf89a322b601ac5a79197172506de00f8183069e007c5bb81b700e600940648a8a836f2e345bb8b91091e28444768fe911d6219c0ee801f01b602bc0db80b515ce06a4101901d165e08140f7832d244107be012801f01922b240128315151506a65c68b77091e28444768fe903ba007c06d80b515ce1f346788b8503522e3a0f0cb8f098a1f2c0e88b908373226c21c41a9849a2f2a0b2c00f003207a40f840bb93aa02ea0b0c389042d052e1dc824e8223076c15b40cd892e0b4a065c03b001102ee0a580ca81571c2405d403d8e6206e201bc00300760dc2001c00303c20d3c0884003863a0d4c001839f08fe26c408981a90076083417e8fde80073034157839f136205840b280bd007600dc00f8003055231e47904037841a0b441904003854a044c60682af073e06a40508689065a00ec00f84a9006e02ac1068003229e07e2001c03b0226152c0d489b1019a18ec2db82432046000a01bc4e5006d000e00192f71bda3b0c211803d0ee209aa0c5c7e10b2a3eec1d98fb882ff076c130417b83b60a1a0b1c01f151504ce3429378823f264418340238d06008a076c76901d903c60788dc8818b4e6c05581c91b92090c16782df068200ec106404b80961da40e48c15010902365bf829480d7062c75d404180d6117a01fc14102920e540bd80c506de145a018c033007e159c427803f0ace1f6c01986f31a720bac01480310b42406421681bb215607ba018c03f006620a46f58033007e1bcc2b3808d1a7200a401882f70de21b8c3738b7f023e38e405e80410fb60bac23e89fd038e06fc855859f0efa0c7c54d81ef22fe2a3a08fc567042246d46e080890172372a046c0bd0935010604b849a807f1bcc69c8029017a098c24f842d14e229ec47040318062023201ac035008200fa046c0bd00120dc2019c39f069e007c046811f05e600cc09980c7151504ce17a8aba8067395408f85d9011a00cc179828900962c54099816322f613ac7049199105a3c9c7508f251d9a3c8c1ee8f1882c70ab46c34133823e031c57e808d151d047e8818e5505e638240148f2725a23bda046ce550066031c1798289185e2dfc11b82d50dd2058c0468d3d023e04cc0bf416396f62e54099c29b02c5023604684ab105a216c099829b1632058e2f4804b22a2320499a903b061a1c8c3d982970c6104ce3958163060a0c6409942d585e6031c837823780522bca019c0c705e60a245bf801f07020e1c1f68e5505ea2d4401780331b0a362469e803d071900ce5a88033046e0b54707838d1c150b565a88391071a3b3c6d78c311e0e0b5479543919e623b4412b8f0b1d4e0b5616a8916871b4154416900b071a1dac2a68ed3251a3c321c6d0551062418c94f88911d950e1e72a8ce5070e2bac014850501110e1e67282748703007c179828907020bd47928e551c123b347938643007a1dac2954381803e3c82011c0231bc50b7601182dc85af008c16b437b804620fa0d2c02303490d36011834c85c3008c170402b804600aa093c023024d06e601181b8809b008c026433780460cda04bc023012d032e01180ca86f3008c42841678046059a1bbc023179d0db60118e1886c3008c75f435d804633aa1a0c02314e50cf60118b62865f008c31f42bb80461172151c0230dbd086e0118c3e82d3008c0b441f1804623da0e6c023135d0726011899882e719e42de416b982e022202dca81043e016c04f80250016136c0de83cf0e160722097c443054503a60f8882a81af1f7c658909321fa03a205ec18b09ad029e88b8172811704fc053405782762ddc19f805700ba0ee438c808a80af02f402b82a500ba035c00687df0e7e005c006833c81af04bc5e881e900c2054a05ec05d07721c2c045cae90339015e00f84a901160ee402e82a5065a2ba402b8b388117035c04580bc81af035c00f83b900ba2ba425440d78772007c5e380d702d644ac0e68a1e81af035c19682a5003e2f1c10d805d0b0e008c045832f0e160aea197c3b9003e0c9c1978a1885771f7c39f90450c4e188434e888f1fc9035e152800d178e161c1dc801f1216150c06b82bb03290cf68228de702a1035e00f850b1215034e00f8bc7178a2ef43b98bba80bb03cc5e380252476445c19e87c906820d7408588490cca0d841c1803b00ba11fc2ba833d0772035c00f80d314110d86012923b222e0d7442492ed06820cf43e485750772035c00f83c310f641dc1b0939b051e282451e827118d10d86012835d2476445c424805d06820cf43e4847f046202841b0839f22c228221b0c7e5003e3ba48bd87f901090d761a0833d0f92017423f85750772035c00f835d01420d844b784a9006f) (q (ReplayFast.packedGroup 6 0x400c65f859d0b6a054c2ac83f7065a0d3c06880d2812307a485f809106ce14cc206409183d202441a9806a81231a2c048801f069e4c3c1774091a57242fc0f48591032632dc235808919ea0acc04c85b50b7e1704647841718be0cbc299815f264a0c5c3028b3c80d702642ff86070e7d005e00f806b002e2e2400d8a85007607a401781d516ee01ec0558b4f0756024405b87e103a24c4c7e08b93165e11fc3a581290e0602bc2ac808903c62e143458b8f098a185c6a9810d15ce199406182c3019a10040dc850c819b0d4c061824913fa0f6c46f852f095a3a5c09b812d0e0a0a8c067815e815f01ac05b8fc108fe4c4c5bb81d10fc202ac01d802f03aa07a400d8a85002e2e2c0cc80af170a1a2c5c784c51aa62b9c4fe819f056a10ec114880d078902de00b8b8900d607a400f80b70fb60f9467a89df01122e2c0c38afe816f0244035803b016e15645c580cd057a125c23f80af17090336048806b016e15642678b771722006c5428619007602ac03d81e90c6e36c40c4804710a50246035801b150a2ddc00f8d0f1722186442f8090816f022400b8b8916ee2e4437d801b150a18640558b4f00d600ec0178b93173a1f0c237816081572ddc035803b00362a1405b80cd14fe02ac6878b910c32343c42f86371f7102ae5bb806b015611fc41381f4815702dc066806b007607a42b8811b18422cbc5c5801b150a2ddc03d802f03aa02bc5c2868b171e02ac4f6832d167a2b9c0c78e4915f5033605b8b8b00d607a400b8b89003e1f6c1f28089094603340c38f18819b0e4c03587db0dc22ddc0fa82a4816f005c03580b707ca0b2205bc0b7171e2ddc035803b005e075400d8a85098a354c0d78ae6816f05bc3b0801b150a2ddc03d806b007600bc0ea81e9002e2e2400f87e507d647145c2840303c6368c0948061067e2cba057cb77002e2e2420180b7003e006c542807b00d600ec01781d520ce202445484610f4a202c44e815b020204a4597911d262618645c840ab96ee006c54286170d1201ec035803b005e075400b8b89003e02ac0e893131f822e4c2628b2f0936354c0948ae723ee09ec10280af1082096a055cb7700362a1430b8689003e024631b8f228037005c035809116ee07a400f801b02ea07d4788849b19ea24d200dc017171201ac0488b7700362e4437d801f15ce0ebc0558b8f03c207d4309866d07c20434365874307422d32055c0f30123005c03580910fca0d0c01292ed170a2ddc24288b703820d1420c8061019238e2048c06b0b0e0244154802e81232e3c5c9801b17222ddc0fa80910d961b4c5ce86cd171e007c00d8b91002e2e245bb81f50f861bec0558a2b12262444495810703422d3c196838f24c902ae00f8231133e268c47a882d03fa3952048c01f00362e4400b8b8909062e144b683e1124e2b9c43591e1222646fc5a7401b96ee01ac3f08017003e07a4687835b0492009c04c801b128205d405880c30d0a01e416e8c76803701ac1ad87e10036009e31286ee803701ac00b93131a1e09241ad81e9003e0264109801b04d2024463b401780d6005c98980ab16ee005c38a806b003e2e4483f8ca924ae009c1028d5d15ce1a2c05a9213171d02ae00b871500d607a406e402780d602ac066878916ed005e035803b004e2e3c0358017004a4c7c08540278d12009c055c1f516ed009e03580ab0fb6009c5c5855b217d009e017815b015607540138ae7016a2cbc1d6801f03a22e443e58b770c2634249098913123224ac082830b248d02ae03580ab0fc2038c07b870900d64d6c00b40f78ae242fa071c1d300d502ae0138ae70d121314597806b17221bf40558b8b04462e745bb86131c523422055cb2f0dfa1a242628b93004e2b9c33683ad003e1d24086861316ed009e00b806b02ea2e3c05587ab0f5a1f845c88b7703ea184c01d802f01c6009c03c815d06f6046469d40e380d61f843ed8b93003e02245ce855503163c42055c0e3171605b4035801702ea2e3c00f8b7703ea03ec0558b910f96184c0f990bf170a150c8f09113169e02e4138837e815701ac0ba8b7703ea007c78880ab0935038e03580e3130e00ba071c01700d64ae4111817503a6126c5c88685018603dc07189fc82db01ac00b817502da2b1c00f831082db03ec017843d00d6005c34280c313fa10540558b9103d204c4071816d23ee01e40e6825f067905b6035801703d20ca485f857102da0de499b416d80d607a400b84bf0465038e03590bf0a8607a411180e302da33d40448b4f10422e4c49f8160815701ac34291f722260d4405541758fca0d0a0b6c06b03d233d45c9813103aa0ca42c0816f02da0dec5a783bd1a7503ee01d806a815f056c59783ad11a604048a380b7087a28fc5c2401780d602bc098889300d602bc06580171722088c1f2803b14fe07a42678a85165e0cb408d8d3b1d722ddc30c80fb10be491498788971d2103ee542806b0196005c5c88d3b00e62ddc30c83e517261f0c37e803b005e075411181e91716141c00f8175104e40640fa87ab01f6423a0baca8500d6032c00b8b911a7601cc5bb861907ca2e4c3e186fd007600bc0ea822303d22e2c283801f08fe03ec38891c5171e354c18940fb8e92133c1d684a109da13ac4bb815511ae2364450889d10863fa407d825d04b6419c2fa82751b8608241b48436802f) (ReplayFast.packedGroup 6 0x2d24044400d81520094004801d04860a5404180631c8e443c0068497006b00fc147400d8d3a02a401281470106002400e82432086007c63a820d001a04d2012c009003a090c82180a90106391c00f805f18ea07248a78061041a19e409a835d08b200340a1831700e214dc27e8024801b2d242848088801302a4004804318ea07bc05640098116002401a80850d3e1a74881800d016200a405e80a916e2090c02c849720c200cc1808003185e3f7c8aa80cb217e07a4078863d198101660588003016200cc01a8085001a090c0548b710116002434f869d220602c401480bd051a016400f8301059e438c1ba8e971f3e3dec1208f20811704fc0584009816200d4014808522061a7c34e80090066016424b87f912de215c09f8c2f011641fc26f4009816200cc01a8085016200a4881869f0d3a02fc3fc813f185e002426f40bf806a021400680b10052440c121828d059e1da40548b710d3e1a7405e8499027e388c28285030602438c1b983751d2e0a0c7cf81bf018a3dea042c0b10066021401a80a9017e03048a88d87001e3fe47d040bf817e030611d80b100b200d205fc085016200d410582a5005202f405f882717bd02fe00f9103017e38ec00f8b55067502fe72d8e4b0eda3972042cc0d016200cc00f803501620d4c8818037104e02f401481550c1e0cb456d80bf010a2f1a05fcd991d36392a042c17f015209e419d8e431cc23a545ca8b5b03d500d605880330006021401a86a50162000c05f8033181a02f4146929303663e0a01ac0b1143a04fc0608035019a007c06c883120c635ec6c486890672369201ac0c1016204fc01a8a1d000602fc1a98c0d017a1a2412b80d101b220c483180ce81a3359c6af8d5b0c82096430c90d4818302c460680bf0006030409f8a1d01b220c483180d1017a02a406980b1181a04fc05f80030182287406c883120c603447de40d384a239842188f7e81a31a24067c017005e0e2c32f40c18162000c5bf80bf00660cfc60680bd01821cac066c0b1000602fc60680bd0152398400f8184818302a437f822718b643f48c88a1e817f02c401987fd016200cc0548a8f271a02c40198003010902c6058800d0fbe1aa4058800d017e440c00540bf8fbe02a43f780d70c4e0f3c074870b0e761af408e40b79c72015a058c151022602c405480b722060fcc00540b7817e0be400f80a9023d02c633d81d91bd24052057c68901c202bc13a80f5058d02be41e8e7081530d3c05440ab803e338472c40a9864a05da04ccac924062a2a048c3d302760dc2040c5430aa205aa03ec67d0ca901c66de84ad08ae372202ec2990009016e19881a0804b01f40444005951a046c015908d03d2054c42580a9000a343c42f90c325de37040ce85e10e82009471c83cd0182317c4ff4025853e0ecc077400583d200ac08b81f1023605940548153151a4234038805b01021f948e28c0d083600141228e39004a06f2002c00b050a001402e90fd044d0206015811b0076423404885a113be02042b840918056046c0f4811703e201c402d80a91096054c546908d0b2a126c0488099073633d466180ab1c721d049928088815704241f5851307ae1d5c1f7409989360244015811b03d2045c0f8803b02ca2a348468571013232dc134802b151a1cac0b18a8e813302a471c83db026609a43958a8e812300ac08d81e9022e07c4038805b00760594846829f24e23a0c048857107b6113c3d98360812318dc0b2908d24e207a408b81f10152212c048868509b9024614f8f9f077e02541eb829080b742340f4803b0fc23f040358f2f00b6126c1ed81d10ae101c617c802b03d2045c3b481f0805707a401d8147008a018401587d7062e046c50a8a6505c20d0424d859d0162075c2d092b90ae21eac3d4836100e21a3462f933a80e3126c15c801313762c8c788402b80e2051c015830f257101c600f802b217e011401d811b00e2018c0b481670ae202e41d08eea80e300ac85f92b904ee051c030849b002600ec08d8269003e03ac0e38013008a453c63a810f0ae214c423e837725762cf45648d24805703ac0e3814700c204f402281e90f561eb43ed87e90fc20244015847f015646ec23e851503220dec031811b151a026406a80708157046c022806502d2453c1bc87e90fb61f040ab80fd0076085400f802f002e02e4139402b86ba019401540918fb601840f4803b0936167413b811b0ae21fa43ed87ab008a05a42ac852d00ca2d140554081810207a467a801725723f043d680af22620244055847b1aca017c17040afa5721eb404081e919ea11d489880ab9f82005c0488fc1104e007c15c8d4b0133022401d802f002e2f1c5e180d3178a1d04090833504720afc57b4091865a051c7d080d28103026404887e10fca1ea40f48cf5007602ac20f9271015e02dc2ac92ef099a14fc89e836d038a3f7c05c80470102141456e84291ed902de2e085b50fc2022462f83f7134206b44828595039d02be055841f0b8216d404c80910fc21ea40f48cf5035602bc0448c5f215a03bc5eb859508ee113c06740af8ab24bbc08c84cd06d902ae04887a90f8200ec01781d503d2005c00f800f003201941d381f10436055c0b7832d01fa02e41e48883104205f42a192ef099a14e4279868d023602241798a56813302443f087e503d233d400b84190936)))) (q (q (ReplayFast.packedGroup 6 0x53a01fc02f007e3772015c61900ad006601893a2802b2dec30f401386a62f1c009801903d2343c7e087e1262600ec50a801500d600d4015814f031e04b4268834901be0a8439e8dbb05460c8c01688df0ae100ae0f48019005600d60a8811703e1006600f82010032008463a801518ed004e00581e9002600ac05d401383d20d5c00940159a1e074c098805e802721840108073262601c417280130706001417d401383d2008401189b5262601c41158d0f0a863f0423f803b00262bd451c8b5d016a07540ac808501b5004e0f48021004601c468785431f8211fc0f4803b03b602040098035002a02d446d8159010b207c40480fd020204940a740819f8211fc16287d303be2c3a011c20100460692038c127176101be2c38069803e003a030d1130059017e263826d08a9016662a800305c5015e132804e800300041be404f80022aa2026c001238d010e00082b8807f000456e403d80024c3a01cc0010c6d00d60008a5a805b000424d402580022c2a00ac00116e9004e0008b24802300041b887870ab637aa007c001030500361a9873c8013410c107400380260006006800100121a2400f800f181a002414a8383051e09c400b801f00060cb4054939b27460e3c01781d5078221ec435918d00f60d645e3400f9b1235f46ab864100720b1a001c001001a007c064800f041a000c22d80090d1235ec6c48d7d082234b2001c0030002003408a80a9001e083453a854b0192004407c8024802302a4008800d022a361c000800f041a29d4001847f00ae43f404d807b04dd0046006811500de02a406481bc801f0034005c00502a1000e00080a900062abc413820c8007003408a40018022000c007800d0152000400f800b04160f3c6c3847f013e2c4402b400b8022000c007800d0cf202a4005809f054a005423d81bf238a08d414540158bfe039401e819680230044004829480230054008402588fe02da00ac00f08c61a92008c00f001a004400f838325da05cc00b83470af900460648003801e19e400880030fbe1a8a001c0110656003c008817325da0cb40018015003e06545e08017005e0e84040890a802b003c008800302e64bb4196817f0152007c00b84a9154e01ec00a40118022027c0068009052a00b41d08024805b002414a82f3009d009600481f7005a02a4007802516e2113c15d8009052a0bcc00780290022125c04f80250486002414a803f169200d201fc467031a12b40a28b48805b0024008809f0d3e003c01486791d2e0a3c04e819f06be14d427e89ff01110096007867900120d5410f89828023003c00887df20410046007800d0cf2004488380e500990046004800f054a004414a80a905162dc4001800d0cf20bcc121802922aa014423d85a71c4623c42828503052615bc522850f07ad0046345800f80124122006c01100d201840f7800d008a02a400f800f004a024400b803f068e00b201fc38307aa02e2007c00f03de00bc008806900c2003402280a91c2a00fc6068016807f007c01f8c0117822a9c11e8bee807f05e41a3400f80220674007801100d241fc012402d98020cd45534025815200fa007c025002201840f7800d008e011400784cf035a15b42b987d907422c5a007c043004a02a40f7800d008a0044030820d0cf2011c016800f18ea02245a48059196e49c411f80ae80b3141428181230a1e0f5c1814043804a02a40f7800d008a00444ea818f00d2018402385bf251e04c419481e7033a2cf438a83b504aa048c01ac1ad01110096008819d015207bc0068045002227540c780350b7e4a3c19481e700d200240124035802201a405480350b6a182c197819d007f303459e4035815207bc0068045002227540c7928f0652079c0348009033a009659e81e5052900460f7800d008e01140548c751c8e3034008820d007e0d4c0128471006a145c145804300b211646de816f0a6e13fc05c82f51b96022202cc5bf0b6e113432982f505d604e40b8404380a2022429481230a062d2428782ca804b02a463a81ef001a01140238011007e0d4c012828b0086090c0148b4900a20222021c02508fe07bc00680470022083400f8679181a0cb440181ed034d00960f7801106a63034012403f86a60044106803508fe11e4021803f181a005c196801f19f100fe008820d006a11fc23c80a90516303400b81ef003e05fc1968073007d010e00880a90516303400b801f03de05fc1968073012600fe6008bc1161218643e78d11040e0cfc5a04035981a07bc008802582fe0cb40398025002b005c00f820d015230045e08aa7002a18643e780b504fa3442012cc0d0612005a00ac01f0cde3002008c0110029007605980da802b02a434587e503de0034023800f021643f433b801f014e026454740118d16002400e8243052a005401a400d8152020c031914f181a007c00686a50e5648ec23f8f77004a004410689650a96026c09a87d915560c9c01f8991028e092a01fc01f15910046352847f247602a46068061092e042c875832d0022026416d4025801a1a9423f80a90106018c723910f003e30348a780731f6a009424b8ac900ae0b32012c6a508fe1cac60680a912ca1f645648326801b02a40418063181a002400e800d053a00a42fe80d503390036004801d0486410c054801f229e31d401281471662003415288270562) (ReplayFast.packedGroup 5 0x9a40978025004600845cf801a8043023c0ff8741005604cc1df401b99de04bc134807f03d200240168027004204ac00d80c30b023462013c07f02660dec04a828e804707a450a80230d6100961408068801307b400f8f110012005a00dc3b7051d006601685f70fc200442b890930e7e053446f84e08013052c0ce4001800221dc00782c1002d000601c80630462020c0228025180600e40318231010601140128cef196e006400081e9003621dc004925d046208b42e085b506c600440e5827b01ce0bfc37b84cf004e091c9cf8752804f2b243a0819c804b21dc00b82c10032051c004903f20dd006e14780198462000c2bf401380be004c00c801b14c5004e009806f1611004e01380130022009401d81e90236308402c802f178e00d45684059804a2824501803586620892017c027002607a408d8c210032298c1a78cef004a215443f892b160a2bdc02d8ac480272c0c0128013044a00bc36a83b90032298c00f811100760d3c62080350dfa2b0a009c331160600bc00980250772019c3a0803b0c26280c3e9885507160162033c32d160600bc012803b058a00d202cc6d510fe21f4495891f0e421e7464940358032298c02c86dd0069016636a80250fa621fc440892b122a0164504861309224b7a02cc87d123e00645318161006b2b5c16c806705e100be00880250fa60ee400c8a63136a263c4c6803b069e076c5098bc70c261244112833115a2016489b8ac102f621fc3d186670cd224ac39086d70d9e1fd2013cb0d002701bc584803b16120094009802f10aa21ec43587e10032298c1a888610386009c85a806b23162b5c0fd81bb006901ae00c8a6306a2009c0e190b515ee0094009838b12ba2c0442a8883114209c43479147160e0d34226807c802707440098b20806b0d6c50a807106f600d202fc06f0032298c8bf8b0880b30e0c00c8a63070a08745714019846221dc00c403980061caa00cc069007600945318af700d2004400b81db003e124430b8973161e25d40179163071621fc143884300322c0c02c8a6315ee01ec00b801f007201ac58640198c2e124403d81db0fa6458c1c586590cae1554441887d1582414c410880f123e1e7c33480a3014a006406d8775036a1b4402f817c80d71cac102806a809b013494e904317ed01362f49043007a013203ac2c1058a013a035c3351365017e07f9080805700b40d8401d8e3200aa00cc0750039004602e801100320e8486189df00be00442cb87db0ace0c046f0878b052a30bc03b831b06d5017e1f280892186156c1f2805e80230044202405f9342163c1d083008023430c4ef80110b2e00b404b80870c36)) (q (ReplayFast.packedGroup 4 0x21ac8c6400980a209d477b4005928e0ea40018aab1ce6014c02a81db24420404534815913e1000e1a78003000a0024000826700920102004c295000b0014006823100d90016006834f000e0004004828904ce16347d08061001a00041a7800904ce001c144858d1f4211fc588800301420e841cf8399070603f44da8e2b0302001447c4009801a0d3c0008267051e002410c82ab00f20b5a004c00700023acc0cd4003869e000a003c007002a002400cc001009500560048294801b0134000931a800f003417582e9003e00f45988001151600045ad8253002a380c0038efa801b00340048001066d00360018009011a03b2004c2ed05ce000e0a8800180020174034400180120d3c1a5800106a605040a48003006e003400885d91e4a07f4063803f105a20c41478a8f054e402c8318ddb00ae310c784401180ea005a006c00300120cfc1a9834f0696000400b8073151e015c117802123ee010c11040098012011c03481e924d23ed42dc8c72801301a4001800107a600ec677801b18ea420c006802500320024016800d15560f4c00b8e47002201cc547801d004247dc031822d0f4216d43ee8103099e02aa010c04f1022004a00cc0651846107c2df8610801b07a401d8fc11a1e36ec5d1800d0646006200dc06919de00ec1e9800300fe) (q (ReplayFast.packedGroup 2 0x1c0008299001208dc18040098532001417a800d009a0022006c00115e50016001834b002e0d4c19f8f250bbe013c196800700020a640068295051a0c0401882710052230c31c887f10f6004c433896f00322a2c0d189f5000a3662006c0030696005c027832d070600cc1d0838f073e331c147887b04e2) (ReplayFast.packedGroup 0 0x1f1caa000c000801f0016003a001c003000a0d2c0084005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31868 : (runProg 6 (evenMask 217) (s31868,get4 s31868 0) p31868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h8 h38 h44 h72 h76 h82 h86 h88 h90 h100 h102 h108 h118
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31868 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z888 u26 26),Z5072,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1765,(R (R Z5812 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2624 113),Z7067,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3617,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u86 Z1057 86),Z5257,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2035,(R Z6202 u82 82),Z2035,Z2035⟩,⟨(R u127 Z2849 127),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3793,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z5473 u38 38) u102 102),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R Z2185 u108 108),(R Z6622 u118 118),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3036 63),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z697,Z4359,Z697,Z697⟩,⟨Z1499,(R Z5715 u100 100),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6800 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3213,(R (R Z7762 u44 44) u108 108),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3456,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,(R (R Z5129 u38 38) u102 102),Z960,Z960⟩,⟨Z1819,Z5970,Z1819,Z1819⟩,⟨Z2678,Z7144,Z2678,Z2678⟩⟩,⟨⟨Z247,Z3658,Z247,Z247⟩,⟨Z1150,(R (R Z5278 u38 38) u102 102),Z1150,Z1150⟩,⟨Z2083,(R Z6354 u88 88),Z2083,Z2083⟩,⟨(R Z2906 u118 118),(R (R (R Z7315 u44 44) u88 88) u108 108),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u90 Z504 90),Z3848,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1382,Z5505,Z1382,Z1382⟩,⟨Z2300,(R (R Z6686 u44 44) u108 108),Z2300,Z2300⟩,⟨(R Z3092 u44 44),(R (R (R Z7557 u44 44) u88 88) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z717,(R (R Z4518 u38 38) u102 102),Z717,Z717⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5736,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R Z2505 u108 108),Z6847,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3239 63),(R (R Z7808 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3508,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z978,(R Z5153 u100 100),Z978,Z978⟩,⟨Z1891,Z6030,Z1891,Z1891⟩,⟨(R u49 Z2706 49),(R Z7184 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3703,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u8 Z1199 8),Z5432,(R u8 Z1199 8),(R u8 Z1199 8)⟩,⟨Z2122,(R Z6442 u118 118),Z2122,Z2122⟩,⟨(R u113 Z2953 113),Z7387,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z599 76),Z3879,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u90 Z1424 90),(R (R Z5621 u38 38) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2347,Z6736,Z2347,Z2347⟩,⟨(R Z3123 u108 108),Z7645,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1627,(R (R (R Z5757 u38 38) u100 100) u102 102),Z1627,Z1627⟩,⟨(R u113 Z2531 113),Z6890,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,(R (R (R Z7848 u44 44) u108 108) u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3559,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,(R Z5212 u100 100),Z1005,Z1005⟩,⟨Z2002,(R Z6103 u82 82),Z2002,Z2002⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7228 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z414 1),Z3745,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1268 90),Z5452,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2155,(R (R Z6550 u44 44) u108 108),Z2155,Z2155⟩,⟨Z2997,(R Z7502 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4220 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1464,(R Z5670 u100 100),Z1464,Z1464⟩,⟨Z2384,(R Z6757 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3166 127),(R (R Z7692 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4620 u38 38) u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5796 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),(R (R Z6987 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3392,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z925,(R Z5092 u100 100),Z925,Z925⟩,⟨Z1773,(R (R Z5816 u38 38) u102 102),Z1773,Z1773⟩,⟨(R u113 Z2635 113),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3632,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1110 86),Z5264,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u8 Z2039 8),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2859,(R (R (R Z7283 u44 44) u82 82) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z3810,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1345,(R (R Z5477 u38 38) u102 102),Z1345,Z1345⟩,⟨(R Z2210 u44 44),(R (R Z6654 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3050 127),(R Z7543 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z705,Z4363,Z705,Z705⟩,⟨Z1510,(R (R Z5719 u38 38) u102 102),Z1510,Z1510⟩,⟨Z2468,(R (R Z6804 u88 88) u118 118),Z2468,Z2468⟩,⟨(R Z3224 u118 118),(R Z7768 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3464,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z965,(R (R Z5139 u38 38) u102 102),Z965,Z965⟩,⟨Z1825,Z5994,Z1825,Z1825⟩,⟨Z2686,Z7154,Z2686,Z2686⟩⟩,⟨⟨(R u86 Z281 86),Z3680,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1167,(R (R Z5282 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2093,(R Z6378 u88 88),Z2093,Z2093⟩,⟨(R Z2910 u88 88),(R Z7319 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z531 15),Z3859,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1392,Z5587,Z1392,Z1392⟩,⟨Z2326,Z6706,Z2326,Z2326⟩,⟨(R Z3096 u44 44),(R Z7561 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z722,Z4532,Z722,Z722⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5741,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),Z6866,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3248 127),(R (R Z7824 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3519,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z982,(R (R Z5158 u38 38) u102 102),Z982,Z982⟩,⟨(R Z1896 u38 38),(R Z6046 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2719 49),(R (R Z7203 u82 82) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3716,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1235,Z5437,Z1235,Z1235⟩,⟨Z2133,(R (R Z6474 u44 44) u108 108),Z2133,Z2133⟩,⟨Z2961,(R Z7401 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z608 76),Z3883,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u90 Z1431 90),Z5626,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2354,Z6741,Z2354,Z2354⟩,⟨(R u63 Z3127 63),(R Z7650 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4600 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1631,(R Z5763 u100 100),Z1631,Z1631⟩,⟨(R u113 Z2535 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3585,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5235,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2009,Z6130,Z2009,Z2009⟩,⟨(R u63 Z2811 63),(R Z7238 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3759,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1317 90),Z5456,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2159 u44 44),(R Z6563 u118 118),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3005,(R Z7512 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z657 79),Z4243,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1470,(R (R Z5676 u38 38) u102 102),Z1470,Z1470⟩,⟨Z2393,(R (R Z6762 u82 82) u118 118),Z2393,Z2393⟩,⟨Z3188,(R (R Z7718 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4672,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1726,(R (R Z5800 u38 38) u102 102),Z1726,Z1726⟩,⟨(R u113 Z2570 113),(R (R Z7022 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z939,Z5100,Z939,Z939⟩,⟨Z1791,Z5855,Z1791,Z1791⟩,⟨Z2653,(R Z7094 u88 88),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z226 65),Z3639,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5269 u100 100),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u8 Z2049 8),(R (R Z6226 u82 82) u118 118),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2878,(R Z7287 u82 82),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z496 76),Z3826,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1356,Z5484,Z1356,Z1356⟩,⟨Z2230,(R Z6667 u118 118),Z2230,Z2230⟩,⟨(R u127 Z3061 127),(R (R (R Z7547 u44 44) u88 88) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z709,Z4428,Z709,Z709⟩,⟨(R u90 Z1532 90),(R (R Z5723 u38 38) u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2478,Z6821,Z2478,Z2478⟩,⟨(R Z3228 u118 118),(R (R Z7782 u44 44) u108 108),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,Z5143,Z970,Z970⟩,⟨Z1834,Z6007,Z1834,Z1834⟩,⟨Z2695,(R (R Z7164 u44 44) u108 108),Z2695,Z2695⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3686,(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨(R Z1179 u88 88),Z5294,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2108,(R Z6390 u88 88),Z2108,Z2108⟩,⟨(R u49 Z2921 49),(R (R Z7348 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3863,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1401,Z5600,Z1401,Z1401⟩,⟨Z2330,Z6722,Z2330,Z2330⟩,⟨Z3108,(R (R Z7566 u88 88) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z730 15),Z4543,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5749,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2522 49),(R (R Z6875 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3253 127),(R (R Z7833 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z88,Z3536,Z88,Z88⟩,⟨Z986,(R (R Z5162 u38 38) u102 102),Z986,Z986⟩,⟨Z1917,Z6066,Z1917,Z1917⟩,⟨(R u113 Z2744 113),(R (R Z7207 u82 82) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3722,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1256 u26 26),Z5442,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2141,(R Z6486 u118 118),Z2141,Z2141⟩,⟨Z2971,(R (R Z7409 u88 88) u118 118),Z2971,Z2971⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4142,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u90 Z1435 90),Z5655,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2361,(R Z6746 u118 118),Z2361,Z2361⟩,⟨(R u127 Z3151 127),Z7667,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4608 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1656 u88 88),(R Z5784 u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2541,(R Z6907 u82 82),Z2541,Z2541⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨Z139,Z3594,Z139,Z139⟩,⟨Z1023,Z5243,Z1023,Z1023⟩,⟨Z2016,(R Z6162 u118 118),Z2016,Z2016⟩,⟨(R u63 Z2824 63),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3763,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1324 90),Z5461,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2170,(R (R Z6582 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u90 Z3009 90),(R Z7523 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z669,(R Z4332 u100 100),Z669,Z669⟩,⟨Z1482,Z5693,Z1482,Z1482⟩,⟨(R Z2399 u102 102),Z6775,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3197,Z7733,Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5060,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1736,(R (R Z5804 u38 38) u102 102),Z1736,Z1736⟩,⟨(R u49 Z2597 49),(R (R Z7039 u82 82) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z949,(R Z5117 u100 100),Z949,Z949⟩,⟨(R Z1812 u100 100),Z5954,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2667,(R (R Z7123 u44 44) u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z237 65),Z3649,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1130,(R Z5273 u100 100),Z1130,Z1130⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z6326,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨Z2884,(R Z7308 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u76 Z500 76),Z3831,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1369,Z5499,Z1369,Z1369⟩,⟨(R Z2238 u108 108),(R (R Z6678 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3071,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z713,Z4511,Z713,Z713⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5730,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2496,(R (R Z6834 u44 44) u108 108),Z2496,Z2496⟩,⟨(R u63 Z3234 63),(R (R (R Z7789 u44 44) u108 108) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,Z5147,Z974,Z974⟩,⟨(R Z1843 u44 44),Z6018,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2699 u100 100),Z7171,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u15 Z320 15),Z3691,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1189,Z5308,Z1189,Z1189⟩,⟨Z2113,Z6410,Z2113,Z2113⟩,⟨(R u113 Z2943 113),Z7361,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3873,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1416 u26 26),Z5606,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2342,(R Z6729 u118 118),Z2342,Z2342⟩,⟨Z3119,(R (R Z7600 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z741 15),Z4547,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1606,(R (R (R Z5753 u38 38) u100 100) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2527 113),Z6882,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),(R (R Z7843 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3547,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z990,Z5178,Z990,Z990⟩,⟨(R Z1922 u102 102),(R (R Z6083 u44 44) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2764,(R (R Z7212 u82 82) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z377 8),Z3738,(R u8 Z377 8),(R u8 Z377 8)⟩,⟨(R u90 Z1262 90),Z5446,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2145,(R (R Z6514 u44 44) u108 108),Z2145,Z2145⟩,⟨(R Z2989 u26 26),(R (R Z7479 u44 44) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4156 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u76 Z1439 76),Z5660,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2375,(R Z6752 u82 82),Z2375,Z2375⟩,⟨(R u127 Z3162 127),(R (R Z7679 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4613 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5792 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6949 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3613,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R Z1048 u22 22),(R (R Z5249 u38 38) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2027,(R (R Z6179 u82 82) u88 88),Z2027,Z2027⟩,⟨(R u127 Z2840 127),(R Z7259 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3769,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1333 90),(R Z5469 u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2180,Z6598,Z2180,Z2180⟩,⟨Z3018,(R Z7527 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z690,Z4348,Z690,Z690⟩,⟨Z1494,(R Z5709 u100 100),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6794 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3202,(R (R Z7754 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5064 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5808 u38 38) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2610 49),(R Z7054 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3376,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z5089,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1770,(R (R Z5813 u38 38) u102 102),Z1770,Z1770⟩,⟨(R u113 Z2632 113),(R Z7085 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3618,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u86 Z1058 86),(R Z5258 u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2036,(R Z6203 u82 82),Z2036,Z2036⟩,⟨(R u127 Z2850 127),(R Z7274 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z484 u26 26),Z3794,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R (R Z5474 u38 38) u102 102),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R Z2186 u108 108),(R Z6623 u118 118),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3037 63),(R Z7539 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z702,Z4360,Z702,Z702⟩,⟨Z1500,(R Z5716 u100 100),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3215,Z7763,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,Z5134,Z961,Z961⟩,⟨Z1821,Z5978,Z1821,Z1821⟩,⟨Z2680,(R (R Z7147 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u8 Z249 8),Z3661,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1153,(R (R Z5279 u38 38) u102 102),Z1153,Z1153⟩,⟨Z2084,(R Z6362 u88 88),Z2084,Z2084⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7316 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u90 Z505 90),Z3849,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1388,Z5506,Z1388,Z1388⟩,⟨Z2313,(R (R Z6687 u44 44) u108 108),Z2313,Z2313⟩,⟨Z3093,(R (R (R Z7558 u44 44) u88 88) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z718,(R (R Z4519 u38 38) u102 102),Z718,Z718⟩,⟨(R u90 Z1545 90),Z5738,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2509 49),(R (R Z6851 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),(R (R Z7811 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3510,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,(R Z5155 u100 100),Z979,Z979⟩,⟨(R Z1892 u38 38),(R Z6034 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2707 49),(R Z7185 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3704,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u8 Z1201 8),(R Z5433 u100 100),(R u8 Z1201 8),(R u8 Z1201 8)⟩,⟨Z2128,Z6454,Z2128,Z2128⟩,⟨(R u113 Z2955 113),(R (R Z7388 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z602 76),Z3880,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u76 Z1426 76),(R (R Z5622 u38 38) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2348,Z6737,Z2348,Z2348⟩,⟨Z3124,(R (R Z7647 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z746 79),(R Z4574 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1628,(R (R (R Z5758 u38 38) u100 100) u102 102),Z1628,Z1628⟩,⟨(R u113 Z2532 113),Z6891,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),Z7850,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3560,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1006,(R (R Z5213 u38 38) u102 102),Z1006,Z1006⟩,⟨Z2004,Z6110,Z2004,Z2004⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7229 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z415 1),Z3746,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1271 90),Z5453,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2156,(R (R Z6551 u44 44) u108 108),Z2156,Z2156⟩,⟨(R u90 Z2998 90),(R Z7506 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z647 79),Z4225,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1465,(R Z5671 u100 100),Z1465,Z1465⟩,⟨Z2386,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2386,Z2386⟩,⟨Z3175,(R (R Z7700 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z787 79),Z4628,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5797 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),(R (R Z6996 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3394,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R (R Z5093 u38 38) u102 102),Z926,Z926⟩,⟨Z1774,Z5817,Z1774,Z1774⟩,⟨(R u113 Z2636 113),(R Z7091 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3633,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5265,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u8 Z2040 8),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2871,(R (R (R Z7284 u44 44) u82 82) u108 108),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z489 76),Z3813,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1349,(R (R Z5478 u38 38) u102 102),Z1349,Z1349⟩,⟨(R Z2212 u44 44),(R (R Z6655 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3051 127),(R (R Z7544 u88 88) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z706,Z4364,Z706,Z706⟩,⟨Z1516,(R (R Z5720 u38 38) u102 102),Z1516,Z1516⟩,⟨Z2469,(R Z6805 u88 88),Z2469,Z2469⟩,⟨(R Z3225 u118 118),Z7770,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z966,Z5140,Z966,Z966⟩,⟨Z1828,Z5998,Z1828,Z1828⟩,⟨Z2688,Z7157,Z2688,Z2688⟩⟩,⟨⟨(R u86 Z290 86),Z3682,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1168,(R (R Z5283 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2102,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2102,Z2102⟩,⟨(R (R Z2911 u88 88) u118 118),Z7322,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3860,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1393,(R (R Z5589 u38 38) u102 102),Z1393,Z1393⟩,⟨Z2327,Z6713,Z2327,Z2327⟩,⟨(R Z3097 u44 44),(R Z7563 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z723,Z4538,Z723,Z723⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5743,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),(R (R Z6869 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3249 127),(R (R (R Z7825 u44 44) u108 108) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z983,(R (R Z5159 u38 38) u102 102),Z983,Z983⟩,⟨Z1897,Z6050,Z1897,Z1897⟩,⟨(R u113 Z2738 113),(R (R Z7204 u82 82) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3718,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1247,Z5438,Z1247,Z1247⟩,⟨Z2134,(R (R Z6476 u44 44) u108 108),Z2134,Z2134⟩,⟨Z2965,(R Z7403 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z612 76),Z3884,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5638,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2355,Z6742,Z2355,Z2355⟩,⟨(R u63 Z3128 63),(R (R Z7655 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4602 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1653 u88 88),(R Z5764 u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2537 113),(R Z6899 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5236,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2010,(R (R Z6150 u44 44) u108 108),Z2010,Z2010⟩,⟨(R u63 Z2814 63),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3760,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1318 90),Z5457,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2167,Z6566,Z2167,Z2167⟩,⟨(R u90 Z3006 90),(R (R (R Z7517 u44 44) u88 88) u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z658 79),Z4318,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1471,(R (R Z5677 u38 38) u102 102),Z1471,Z1471⟩,⟨(R Z2395 u102 102),(R Z6763 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3194,(R (R Z7723 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z794 79),Z4692,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1727,(R (R Z5801 u38 38) u102 102),Z1727,Z1727⟩,⟨(R u113 Z2575 113),(R (R Z7027 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,Z5101,Z940,Z940⟩,⟨Z1808,Z5856,Z1808,Z1808⟩,⟨Z2664,Z7111,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z5270 u100 100),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R u8 Z2050 8),(R (R Z6227 u82 82) u118 118),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2881,(R (R Z7290 u82 82) u118 118),Z2881,Z2881⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z3828,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1363,Z5486,Z1363,Z1363⟩,⟨Z2235,Z6670,Z2235,Z2235⟩,⟨(R u127 Z3062 127),(R Z7549 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z710,Z4448,Z710,Z710⟩,⟨(R u90 Z1533 90),(R (R Z5724 u38 38) u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2479 u44 44),(R (R Z6824 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R Z3229 u118 118),(R Z7785 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,Z5144,Z971,Z971⟩,⟨Z1837,(R (R Z6010 u44 44) u108 108),Z1837,Z1837⟩,⟨(R Z2696 u100 100),(R (R (R Z7165 u44 44) u108 108) u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3688,(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨(R Z1180 u88 88),Z5295,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2109,(R (R Z6395 u88 88) u118 118),Z2109,Z2109⟩,⟨(R u49 Z2927 49),Z7356,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3864,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1403,Z5601,Z1403,Z1403⟩,⟨Z2331,Z6723,Z2331,Z2331⟩,⟨Z3112,(R (R Z7573 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z731 15),Z4544,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5750,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2524 49),(R (R (R Z6876 u44 44) u108 108) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),(R (R Z7834 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z987,(R (R Z5163 u38 38) u102 102),Z987,Z987⟩,⟨(R Z1918 u102 102),Z6070,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2745 113),(R (R Z7208 u82 82) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3733,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1257 u26 26),Z5443,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2142,Z6490,Z2142,Z2142⟩,⟨Z2976,(R Z7410 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z4153 u38 38) u102 102),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5657,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2364,Z6747,Z2364,Z2364⟩,⟨(R u127 Z3152 127),(R (R Z7668 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z758,(R (R Z4609 u38 38) u102 102),Z758,Z758⟩,⟨(R Z1657 u88 88),(R Z5785 u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2542 49),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨Z141,Z3595,Z141,Z141⟩,⟨(R Z1044 u22 22),Z5246,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2022,(R Z6163 u118 118),Z2022,Z2022⟩,⟨(R u63 Z2826 63),(R Z7254 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3764,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1326 90),Z5462,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2171,(R (R Z6583 u44 44) u108 108),Z2171,Z2171⟩,⟨(R u90 Z3010 90),(R Z7524 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z671,(R (R Z4333 u38 38) u102 102),Z671,Z671⟩,⟨Z1490,Z5704,Z1490,Z1490⟩,⟨(R Z2400 u102 102),Z6776,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3198,(R (R Z7736 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5061,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1737 u38 38),(R (R Z5805 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2598 49),(R Z7043 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3451,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,(R (R Z5118 u38 38) u102 102),Z950,Z950⟩,⟨(R Z1813 u100 100),Z5959,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2669,(R (R Z7132 u44 44) u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z238 65),Z3652,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1133,(R Z5275 u100 100),Z1133,Z1133⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R Z6330 u44 44) u108 108),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z2885,(R Z7309 u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z3832,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1370,Z5501,Z1370,Z1370⟩,⟨(R Z2240 u108 108),(R (R Z6679 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3075,(R Z7553 u88 88),Z3075,Z3075⟩⟩,⟨⟨Z714,(R Z4514 u100 100),Z714,Z714⟩,⟨(R u90 Z1539 90),Z5731,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2501 u108 108),Z6842,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3235 63),(R (R Z7790 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z975,(R (R (R Z5148 u38 38) u100 100) u102 102),Z975,Z975⟩,⟨(R Z1844 u44 44),(R Z6022 u118 118),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2700,(R (R Z7174 u82 82) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z340 79),Z3694,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u8 Z1190 8),Z5311,(R u8 Z1190 8),(R u8 Z1190 8)⟩,⟨Z2115,Z6414,Z2115,Z2115⟩,⟨(R u113 Z2946 113),(R (R Z7365 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3874,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R (R Z5608 u38 38) u100 100) u102 102),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2343,(R Z6731 u82 82),Z2343,Z2343⟩,⟨(R Z3120 u108 108),(R (R Z7618 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z742 79),Z4548,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1617,(R (R (R Z5754 u38 38) u100 100) u102 102),Z1617,Z1617⟩,⟨(R u113 Z2528 113),(R Z6884 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),(R (R Z7845 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3553,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z995,Z5191,Z995,Z995⟩,⟨Z1977,Z6090,Z1977,Z1977⟩,⟨(R Z2775 u22 22),(R (R (R Z7213 u82 82) u88 88) u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u8 Z378 8),Z3739,(R u8 Z378 8),(R u8 Z378 8)⟩,⟨(R u90 Z1264 90),Z5448,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2146,Z6530,Z2146,Z2146⟩,⟨(R Z2990 u26 26),(R Z7495 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z622 15),Z4164,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u76 Z1440 76),Z5661,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2377,(R Z6754 u82 82),Z2377,Z2377⟩,⟨(R u127 Z3163 127),(R (R (R Z7680 u44 44) u108 108) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 (R u8 Z766 8) 15),(R (R Z4615 u38 38) u102 102),(R u15 (R u8 Z766 8) 15),(R u15 (R u8 Z766 8) 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5793 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3614,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u86 Z1051 86),Z5251,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2028,(R Z6182 u82 82),Z2028,Z2028⟩,⟨(R u127 Z2841 127),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z455,Z3771,Z455,Z455⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5470 u100 100),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2182,(R (R Z6610 u44 44) u108 108),Z2182,Z2182⟩,⟨(R u63 Z3024 63),(R Z7528 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z692,Z4354,Z692,Z692⟩,⟨Z1495,(R Z5712 u100 100),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6796 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3203,(R (R Z7759 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5066,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5809 u38 38) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2621 113),Z7058,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3378,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z5090,Z917,Z917⟩,⟨Z1771,(R (R Z5814 u38 38) u102 102),Z1771,Z1771⟩,⟨(R u113 Z2633 113),(R Z7088 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z194,Z3619,Z194,Z194⟩,⟨(R u86 Z1059 86),(R (R Z5259 u38 38) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u8 Z2037 8),(R Z6210 u82 82),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u127 Z2852 127),(R Z7275 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3795,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1341,(R (R Z5475 u38 38) u102 102),Z1341,Z1341⟩,⟨(R Z2188 u108 108),(R (R Z6635 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3045 127),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z703,Z4361,Z703,Z703⟩,⟨Z1503,(R (R Z5717 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6802 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3219,(R Z7766 u118 118),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z962,Z5136,Z962,Z962⟩,⟨Z1822,Z5982,Z1822,Z1822⟩,⟨Z2682,Z7151,Z2682,Z2682⟩⟩,⟨⟨(R u8 Z258 8),Z3663,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1154,(R (R Z5280 u38 38) u102 102),Z1154,Z1154⟩,⟨Z2089,(R Z6366 u88 88),Z2089,Z2089⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7317 u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z512,Z3854,Z512,Z512⟩,⟨Z1389,Z5507,Z1389,Z1389⟩,⟨Z2318,(R Z6702 u118 118),Z2318,Z2318⟩,⟨(R Z3094 u44 44),(R (R (R (R Z7559 u44 44) u88 88) u108 108) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z719,(R (R Z4520 u38 38) u102 102),Z719,Z719⟩,⟨(R u86 Z1546 86),Z5739,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2510 49),(R (R Z6858 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3245 63),Z7819,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3512,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,(R Z5156 u100 100),Z980,Z980⟩,⟨(R Z1893 u38 38),(R Z6035 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2712 49),(R (R Z7188 u82 82) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3706,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u8 Z1202 8),(R (R Z5434 u38 38) u102 102),(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨Z2130,Z6462,Z2130,Z2130⟩,⟨(R u113 Z2956 113),(R (R Z7389 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z603 76),Z3881,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u76 Z1428 76),(R (R Z5623 u38 38) u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2351,Z6738,Z2351,Z2351⟩,⟨(R u63 Z3125 63),Z7648,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4594 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1629,(R (R (R Z5759 u38 38) u100 100) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2533 113),Z6892,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3561,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1016,Z5215,Z1016,Z1016⟩,⟨Z2006,(R Z6114 u88 88),Z2006,Z2006⟩,⟨Z2806,(R (R (R Z7233 u44 44) u82 82) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z420 1),Z3756,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1287,(R Z5454 u100 100),Z1287,Z1287⟩,⟨(R Z2157 u44 44),Z6558,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u90 Z3001 90),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z648 79),Z4227,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1468,(R (R Z5673 u38 38) u102 102),Z1468,Z1468⟩,⟨Z2387,(R Z6760 u82 82),Z2387,Z2387⟩,⟨Z3177,(R (R Z7707 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z788 79),Z4656,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5798 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2551 49),(R (R Z7017 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,Z5098,Z935,Z935⟩,⟨Z1787,Z5826,Z1787,Z1787⟩,⟨Z2645,(R Z7092 u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z221 65),Z3635,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5267,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2047,(R Z6222 u82 82),Z2047,Z2047⟩,⟨Z2872,(R (R (R (R Z7285 u44 44) u82 82) u108 108) u118 118),Z2872,Z2872⟩⟩,⟨⟨(R u90 Z491 90),Z3817,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1350,(R (R Z5479 u38 38) u102 102),Z1350,Z1350⟩,⟨(R Z2214 u44 44),Z6662,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3056 127),(R Z7545 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z707,Z4365,Z707,Z707⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5721 u38 38) u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2476 u44 44),(R (R Z6813 u44 44) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3226,(R (R Z7771 u44 44) u108 108),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z35,Z35⟩,⟨Z967,Z5141,Z967,Z967⟩,⟨Z1830,Z5999,Z1830,Z1830⟩,⟨Z2691,(R (R Z7158 u44 44) u108 108),Z2691,Z2691⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3683,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1176 u88 88),(R (R Z5284 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2104,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2104,Z2104⟩,⟨Z2912,(R (R Z7338 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3861,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1394,(R Z5598 u100 100),Z1394,Z1394⟩,⟨Z2328,(R Z6717 u88 88),Z2328,Z2328⟩,⟨Z3099,(R (R Z7564 u88 88) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z727 15),Z4540,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5747,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z6873,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),(R (R Z7826 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3522,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z984,(R (R Z5160 u38 38) u102 102),Z984,Z984⟩,⟨Z1911,Z6054,Z1911,Z1911⟩,⟨(R u113 Z2739 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3719,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1251,Z5439,Z1251,Z1251⟩,⟨Z2135,Z6478,Z2135,Z2135⟩,⟨Z2966,(R (R (R Z7406 u44 44) u88 88) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3885,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u90 Z1433 90),(R Z5653 u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2358,(R (R Z6743 u44 44) u108 108),Z2358,Z2358⟩,⟨(R u63 Z3136 63),(R Z7658 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4604 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1654 u88 88),(R Z5766 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2538 113),Z6900,(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1020 u82 82),(R Z5237 u100 100),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2013,(R (R Z6151 u44 44) u108 108),Z2013,Z2013⟩,⟨(R u63 Z2815 63),(R Z7248 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3761,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1320 90),Z5458,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2168,Z6570,Z2168,Z2168⟩,⟨(R u90 Z3007 90),(R (R Z7520 u88 88) u118 118),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z659 79),Z4320,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1478,(R (R Z5678 u38 38) u102 102),Z1478,Z1478⟩,⟨(R Z2396 u102 102),Z6773,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3195,(R (R Z7724 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4714,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1733 u38 38),(R (R Z5802 u38 38) u102 102),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7030 u44 44) u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z5115,Z941,Z941⟩,⟨Z1809,(R (R Z5935 u44 44) u108 108),Z1809,Z1809⟩,⟨Z2665,(R (R Z7113 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z232 65),Z3642,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5271 u100 100),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R Z2051 u38 38),(R Z6230 u82 82),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2882,(R Z7291 u82 82),Z2882,Z2882⟩⟩,⟨⟨(R u76 Z498 76),Z3829,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1366,Z5496,Z1366,Z1366⟩,⟨(R Z2236 u108 108),(R (R Z6674 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z7550 u88 88) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z711,Z4454,Z711,Z711⟩,⟨(R u86 Z1534 86),Z5726,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2494,Z6826,Z2494,Z2494⟩,⟨(R u63 Z3232 63),(R (R Z7787 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z972,Z5145,Z972,Z972⟩,⟨(R Z1839 u44 44),(R (R Z6011 u44 44) u108 108),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2697 u100 100),(R (R Z7166 u44 44) u108 108),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3689,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1181,Z5297,Z1181,Z1181⟩,⟨Z2110,(R Z6398 u88 88),Z2110,Z2110⟩,⟨(R u49 Z2932 49),(R (R Z7357 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3866,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1412,Z5602,Z1412,Z1412⟩,⟨Z2338,(R (R Z6726 u44 44) u108 108),Z2338,Z2338⟩,⟨Z3115,(R (R Z7583 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z732 15),Z4545,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5751,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2525 113),(R (R Z6877 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),(R (R (R Z7835 u44 44) u108 108) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3542,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z988,(R (R Z5164 u38 38) u102 102),Z988,Z988⟩,⟨(R Z1919 u102 102),Z6078,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2750 u118 118),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u8 Z375 8),Z3735,(R u8 Z375 8),(R u8 Z375 8)⟩,⟨(R Z1259 u26 26),(R Z5444 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2143,Z6494,Z2143,Z2143⟩,⟨Z2977,(R (R Z7429 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R Z4154 u38 38) u102 102),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u76 Z1437 76),Z5658,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2367,(R Z6748 u82 82),Z2367,Z2367⟩,⟨(R u127 Z3153 127),(R (R Z7673 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 (R u8 Z760 8) 15),(R (R Z4610 u38 38) u102 102),(R u15 (R u8 Z760 8) 15),(R u15 (R u8 Z760 8) 15)⟩,⟨Z1659,(R (R Z5789 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u49 Z2543 49),(R Z6913 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3596,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R Z1045 u22 22),Z5247,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2024,(R Z6174 u82 82),Z2024,Z2024⟩,⟨(R u127 Z2834 127),(R (R Z7255 u82 82) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3765,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1327 90),Z5463,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2172,(R Z6594 u118 118),Z2172,Z2172⟩,⟨(R u90 Z3011 90),(R Z7525 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z688,(R (R Z4335 u38 38) u102 102),Z688,Z688⟩,⟨Z1491,Z5706,Z1491,Z1491⟩,⟨Z2401,(R (R Z6788 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3200,(R (R Z7743 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5062,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1758,(R (R Z5806 u38 38) u102 102),Z1758,Z1758⟩,⟨(R u49 Z2607 49),(R Z7046 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3452,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z951,Z5127,Z951,Z951⟩,⟨(R Z1814 u100 100),(R Z5962 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2670,Z7134,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z239 65),Z3654,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1141,(R Z5276 u100 100),Z1141,Z1141⟩,⟨(R (R Z2080 u72 72) u102 102),Z6346,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2891,(R Z7310 u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u90 Z502 90),Z3842,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1375,Z5503,Z1375,Z1375⟩,⟨Z2241,(R (R (R Z6682 u44 44) u108 108) u118 118),Z2241,Z2241⟩,⟨Z3080,(R (R Z7555 u88 88) u118 118),Z3080,Z3080⟩⟩,⟨⟨Z715,(R Z4516 u100 100),Z715,Z715⟩,⟨Z1542,Z5734,Z1542,Z1542⟩,⟨(R Z2502 u108 108),(R (R Z6843 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3237 63),(R (R Z7798 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z976,(R Z5149 u100 100),Z976,Z976⟩,⟨Z1871,(R Z6023 u118 118),Z1871,Z1871⟩,⟨(R u49 Z2701 49),(R Z7178 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3697,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1191,Z5312,Z1191,Z1191⟩,⟨Z2116,(R (R Z6430 u44 44) u108 108),Z2116,Z2116⟩,⟨(R u113 Z2947 113),(R (R Z7378 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z593 76),Z3875,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u90 Z1422 90),(R Z5615 u100 100),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2344,(R Z6734 u88 88),Z2344,Z2344⟩,⟨(R Z3121 u108 108),(R (R Z7623 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z743 79),Z4552,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1623,(R (R (R Z5755 u38 38) u100 100) u102 102),Z1623,Z1623⟩,⟨(R u113 Z2529 113),Z6886,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7846 u44 44) u108 108) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3555,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z996,Z5209,Z996,Z996⟩,⟨Z1978,Z6098,Z1978,Z1978⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7214 u82 82) u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u8 Z379 8),Z3741,(R u8 Z379 8),(R u8 Z379 8)⟩,⟨(R u90 Z1265 90),Z5450,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2153,Z6534,Z2153,Z2153⟩,⟨Z2994,(R (R (R Z7496 u44 44) u88 88) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z634 15),Z4176,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1447,Z5662,Z1447,Z1447⟩,⟨Z2378,(R Z6755 u82 82),Z2378,Z2378⟩,⟨(R u127 Z3164 127),(R (R Z7681 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 (R u8 Z767 8) 15),(R (R Z4616 u38 38) u102 102),(R u15 (R u8 Z767 8) 15),(R u15 (R u8 Z767 8) 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5794 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6956 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3615,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u86 Z1052 86),Z5255,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2029,(R Z6194 u82 82),Z2029,Z2029⟩,⟨(R u127 Z2846 127),(R Z7262 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z459,Z3773,Z459,Z459⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5471 u100 100),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R Z2183 u108 108),(R (R Z6611 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3025 63),(R (R Z7529 u88 88) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z694,Z4356,Z694,Z694⟩,⟨Z1496,(R Z5713 u100 100),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6798 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3209,(R (R Z7760 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5070,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z1762 u100 100),(R (R Z5810 u38 38) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2622 113),Z7062,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,Z5091,Z922,Z922⟩,⟨Z1772,(R (R Z5815 u38 38) u102 102),Z1772,Z1772⟩,⟨(R u113 Z2634 113),(R Z7089 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3620,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1075,Z5261,Z1075,Z1075⟩,⟨Z2038,(R Z6211 u82 82),Z2038,Z2038⟩,⟨Z2855,(R (R (R Z7278 u44 44) u82 82) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z486 76),Z3799,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1343,(R (R Z5476 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2189,(R (R Z6636 u44 44) u108 108),Z2189,Z2189⟩,⟨(R u127 Z3049 127),(R Z7542 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z704,Z4362,Z704,Z704⟩,⟨Z1504,(R (R Z5718 u38 38) u102 102),Z1504,Z1504⟩,⟨Z2454,(R Z6803 u88 88),Z2454,Z2454⟩,⟨Z3222,Z7767,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z964,(R Z5138 u100 100),Z964,Z964⟩,⟨Z1824,Z5990,Z1824,Z1824⟩,⟨Z2684,(R (R Z7153 u44 44) u108 108),Z2684,Z2684⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3668,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1155,(R (R Z5281 u38 38) u102 102),Z1155,Z1155⟩,⟨Z2090,(R Z6370 u88 88),Z2090,Z2090⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7318 u88 88) u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z524 15),Z3858,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1390,Z5508,Z1390,Z1390⟩,⟨Z2319,(R Z6703 u118 118),Z2319,Z2319⟩,⟨(R Z3095 u44 44),(R (R (R Z7560 u44 44) u88 88) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z720,Z4524,Z720,Z720⟩,⟨Z1553,Z5740,Z1553,Z1553⟩,⟨(R u49 Z2511 49),(R (R Z6864 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),(R (R Z7823 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z981,(R (R Z5157 u38 38) u102 102),Z981,Z981⟩,⟨(R Z1894 u38 38),Z6042,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2717 49),(R (R Z7202 u82 82) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3710,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1204 u22 22),Z5435,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2131,Z6470,Z2131,Z2131⟩,⟨(R u113 Z2958 113),(R (R Z7391 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z605 76),Z3882,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u76 Z1430 76),(R (R Z5624 u38 38) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2352,Z6740,Z2352,Z2352⟩,⟨(R u63 Z3126 63),Z7649,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4596 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1630,(R (R (R Z5760 u38 38) u100 100) u102 102),Z1630,Z1630⟩,⟨(R u113 Z2534 113),Z6893,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5219,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2007,(R Z6115 u88 88),Z2007,Z2007⟩,⟨(R u63 Z2808 63),(R Z7235 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3758,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1315 90),(R (R Z5455 u38 38) u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2158 u44 44),(R Z6562 u118 118),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u90 Z3004 90),(R Z7509 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z656 79),Z4241,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1469,(R (R Z5674 u38 38) u102 102),Z1469,Z1469⟩,⟨Z2390,(R Z6761 u82 82),Z2390,Z2390⟩,⟨Z3182,(R (R Z7713 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4660,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1712,(R (R Z5799 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2569 113),Z7018,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z937,Z5099,Z937,Z937⟩,⟨Z1788,Z5827,Z1788,Z1788⟩,⟨Z2647,(R (R Z7093 u88 88) u118 118),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z225 65),Z3637,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R Z5268 u38 38) u100 100) u102 102),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R u8 Z2048 8),(R Z6223 u82 82),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2875,(R (R (R Z7286 u44 44) u82 82) u108 108),Z2875,Z2875⟩⟩,⟨⟨Z492,Z3823,Z492,Z492⟩,⟨Z1351,(R (R Z5480 u38 38) u102 102),Z1351,Z1351⟩,⟨Z2229,(R Z6666 u118 118),Z2229,Z2229⟩,⟨(R u127 Z3057 127),(R Z7546 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z708,Z4367,Z708,Z708⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5722 u38 38) u102 102),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R Z2477 u44 44),Z6819,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3227 u118 118),(R (R Z7777 u44 44) u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,Z5142,Z969,Z969⟩,⟨Z1831,Z6006,Z1831,Z1831⟩,⟨(R Z2694 u100 100),(R (R Z7163 u44 44) u108 108),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z300,Z3684,Z300,Z300⟩,⟨(R Z1177 u88 88),Z5288,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2107,(R Z6387 u88 88),Z2107,Z2107⟩,⟨(R u49 Z2920 49),Z7340,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3862,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1399,(R (R Z5599 u38 38) u102 102),Z1399,Z1399⟩,⟨Z2329,Z6721,Z2329,Z2329⟩,⟨Z3106,(R Z7565 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z728 15),Z4541,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5748,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2520 49),(R (R Z6874 u44 44) u108 108),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3252 127),Z7829,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3524,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z985,(R (R Z5161 u38 38) u102 102),Z985,Z985⟩,⟨Z1912,Z6062,Z1912,Z1912⟩,⟨(R u113 Z2743 113),(R (R Z7206 u82 82) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3721,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1254,Z5441,Z1254,Z1254⟩,⟨Z2136,Z6482,Z2136,Z2136⟩,⟨Z2968,(R Z7407 u88 88),Z2968,Z2968⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3886,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u90 (R u76 Z1434 76) 90),(R (R Z5654 u38 38) u102 102),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2360,Z6744,Z2360,Z2360⟩,⟨(R u63 Z3140 63),(R (R Z7662 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4606 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1655,(R Z5767 u100 100),Z1655,Z1655⟩,⟨(R u113 Z2540 113),(R (R Z6903 u82 82) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5238 u38 38) u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2015,Z6158,Z2015,Z2015⟩,⟨(R u63 Z2823 63),(R Z7249 u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3762,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1321 90),Z5460,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2169,Z6578,Z2169,Z2169⟩,⟨Z3008,(R Z7522 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z660 79),Z4328,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1481,(R (R Z5679 u38 38) u102 102),Z1481,Z1481⟩,⟨(R Z2398 u102 102),(R (R Z6774 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3196,(R (R Z7726 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4718,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1735 u38 38),(R (R Z5803 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2594,(R Z7037 u82 82),Z2594,Z2594⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z948,Z5116,Z948,Z948⟩,⟨Z1810,(R Z5947 u118 118),Z1810,Z1810⟩,⟨Z2666,Z7114,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z233 65),Z3644,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,(R Z5272 u100 100),Z1129,Z1129⟩,⟨Z2064,(R (R Z6274 u44 44) u108 108),Z2064,Z2064⟩,⟨Z2883,(R (R Z7292 u82 82) u118 118),Z2883,Z2883⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z3830,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1367,Z5497,Z1367,Z1367⟩,⟨(R Z2237 u108 108),(R (R Z6675 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3068,(R Z7551 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z712,(R (R Z4480 u38 38) u102 102),Z712,Z712⟩,⟨(R u86 Z1535 86),Z5728,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2495,(R Z6827 u118 118),Z2495,Z2495⟩,⟨(R u63 Z3233 63),(R (R Z7788 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,Z5146,Z973,Z973⟩,⟨Z1841,Z6015,Z1841,Z1841⟩,⟨(R Z2698 u100 100),Z7167,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3690,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨(R u8 Z1188 8),Z5307,(R u8 Z1188 8),(R u8 Z1188 8)⟩,⟨Z2112,Z6402,Z2112,Z2112⟩,⟨(R u113 Z2940 113),(R Z7360 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3868,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5604,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2339,Z6727,Z2339,Z2339⟩,⟨(R Z3118 u108 108),(R (R Z7592 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z735 15),Z4546,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5752,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2526 113),(R Z6881 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R (R Z7836 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3546,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z989,Z5166,Z989,Z989⟩,⟨(R Z1920 u102 102),(R (R Z6082 u44 44) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2755,(R (R Z7211 u82 82) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u8 Z376 8),Z3737,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R Z1260 u26 26),(R (R Z5445 u38 38) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2144,Z6510,Z2144,Z2144⟩,⟨Z2979,(R (R Z7448 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨Z618,(R (R Z4155 u38 38) u102 102),Z618,Z618⟩,⟨Z1438,Z5659,Z1438,Z1438⟩,⟨(R Z2369 u38 38),(R (R Z6750 u82 82) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3154 127),(R (R Z7678 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4611 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5791 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2544 49),Z6922,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3602,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R Z1046 u22 22),(R Z5248 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2025,(R (R Z6178 u82 82) u88 88),Z2025,Z2025⟩,⟨(R u127 Z2837 127),(R Z7256 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3767,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1330 90),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2179,(R Z6595 u118 118),Z2179,Z2179⟩,⟨Z3012,(R (R (R Z7526 u44 44) u88 88) u108 108),Z3012,Z3012⟩⟩,⟨⟨Z689,Z4340,Z689,Z689⟩,⟨Z1493,(R (R (R Z5708 u38 38) u100 100) u102 102),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6793 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3201,(R (R Z7749 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5063 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5807 u38 38) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2609 49),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3455,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z952,(R Z5128 u100 100),Z952,Z952⟩,⟨(R Z1815 u100 100),(R Z5963 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2671,(R (R Z7140 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨Z244,Z3656,Z244,Z244⟩,⟨Z1142,(R (R Z5277 u38 38) u102 102),Z1142,Z1142⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R Z6350 u88 88),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨Z2902,(R Z7314 u88 88),Z2902,Z2902⟩⟩,⟨⟨Z503,Z3847,Z503,Z503⟩,⟨Z1376,Z5504,Z1376,Z1376⟩,⟨Z2295,(R (R (R Z6683 u44 44) u108 108) u118 118),Z2295,Z2295⟩,⟨Z3086,(R Z7556 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z716,(R (R Z4517 u38 38) u102 102),Z716,Z716⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5735,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R Z2503 u108 108),Z6845,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3238 63),(R (R Z7803 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3503,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z977,(R Z5152 u100 100),Z977,Z977⟩,⟨Z1885,Z6026,Z1885,Z1885⟩,⟨(R u49 Z2705 49),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3701,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u8 Z1192 8),Z5431,(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨Z2121,Z6438,Z2121,Z2121⟩,⟨(R u113 Z2952 113),(R (R Z7383 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z594 76),Z3878,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5618 u38 38) u102 102),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2345,Z6735,Z2345,Z2345⟩,⟨(R Z3122 u108 108),(R (R Z7638 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4554 u38 38) u100 100) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1624,(R (R (R Z5756 u38 38) u100 100) u102 102),Z1624,Z1624⟩,⟨(R u113 Z2530 113),Z6888,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),(R (R Z7847 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3557,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1004,Z5211,Z1004,Z1004⟩,⟨Z2001,(R Z6102 u82 82),Z2001,Z2001⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7217 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z406,Z3742,Z406,Z406⟩,⟨(R u90 Z1267 90),Z5451,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2154,Z6546,Z2154,Z2154⟩,⟨(R u90 Z2995 90),(R Z7498 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4216 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1452,(R (R (R Z5663 u38 38) u100 100) u102 102),Z1452,Z1452⟩,⟨Z2381,(R Z6756 u82 82),Z2381,Z2381⟩,⟨(R u127 Z3165 127),Z7684,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4619 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5795 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2548 49),(R (R Z6977 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3616,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u86 Z1053 86),Z5256,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2030,(R Z6198 u82 82),Z2030,Z2030⟩,⟨(R u127 Z2847 127),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z466,Z3774,Z466,Z466⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5472 u100 100),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R Z2184 u108 108),Z6619,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3031 63),(R Z7530 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z695,Z4357,Z695,Z695⟩,⟨Z1497,(R Z5714 u100 100),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6799 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3210,(R (R (R Z7761 u44 44) u108 108) u118 118),Z3210,Z3210⟩⟩,⟨⟨(R Z887 u22 22),Z5071,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1763 u102 102),(R (R Z5811 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2623 113),(R (R Z7063 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31868 ok31868)
