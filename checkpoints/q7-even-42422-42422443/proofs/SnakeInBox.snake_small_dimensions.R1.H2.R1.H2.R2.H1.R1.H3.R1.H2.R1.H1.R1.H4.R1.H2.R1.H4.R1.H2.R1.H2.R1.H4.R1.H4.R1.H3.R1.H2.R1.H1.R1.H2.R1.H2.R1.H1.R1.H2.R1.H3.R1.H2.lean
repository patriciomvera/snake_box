import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s36283 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309941) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 12214403126) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132995510293) (lf 1062960575552520266) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724918087124272316500) (lf 1099005860212703268) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 79790579942186610048679940) (lf 1335420) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1071961176664227982) (lf 8043744299713359953998) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510321693) (lf 8560036922513145774088) (lf 6510321693) (lf 6510321693)) (node (lf 14020102025499227553884) (lf 15838576688) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10805715085) (lf 113254932627480) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751532957843482) (lf 12818939916) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15638241477) (lf 747674506507878412) (lf 15638241477) (lf 15638241477)) (node (lf 3375385) (lf 115462009143366) (lf 3375385) (lf 3375385))) (node (node (lf 51129237020685) (lf 1008923970718318620) (lf 51129237020685) (lf 51129237020685)) (node (lf 1053962173196812426) (lf 990885382885965866) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941613) (lf 8117396136133673811988) (lf 1941613) (lf 1941613)) (lf 3211591))) (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 14630469690) (lf 57727112241161) (lf 57727112241161)) (node (lf 1098999269653364884) (lf 15839256684) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986798679) (lf 111061815083046) (lf 7986798679) (lf 7986798679))) (node (node (lf 5033517067) (lf 8855193839290336739344) (lf 5033517067) (lf 5033517067)) (node (lf 1089971177395601554) (lf 1117012562677792858) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827035) (lf 7748434226463977652232) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 9002920932959310135346) (lf 2105583) (lf 2105583))) (node (node (lf 14161436819) (lf 981897974504865816) (lf 14161436819) (lf 14161436819)) (node (lf 5704851525) (lf 828743701672427540) (lf 5704851525) (lf 5704851525)) (node (lf 16040911047) (lf 1062926485121531916) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 120960372670546) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614215221262) (lf 954855485616898088) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12322920488879339945998) (lf 882810542271004722) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 8707908119275567382548) (lf 16175194347) (lf 16175194347)) (lf 3440975))) (node (node (node (lf 9463472261) (lf 92369915953192) (lf 9463472261) (lf 9463472261)) (node (lf 127555698237606) (lf 16107044936) (lf 127555698237606) (lf 127555698237606)) (node (lf 51133398278219) (lf 8117197971152999383048) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926621122665) (lf 129753781469226) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9731940491) (lf 981863889644355600) (lf 9731940491) (lf 9731940491)) (node (lf 93696104730989123407757334) (lf 105012487651336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876647) (lf 7453376393276635529224) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 8560181064089500958776) (lf 8658034785) (lf 8658034785))) (node (node (lf 3691192343) (lf 1008898681950502940) (lf 3691192343) (lf 3691192343)) (node (lf 98531217785703672605851654) (lf 93464864047140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 111060070252556) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522863)) (node (node (lf 2214830105) (lf 1008898681950765096) (lf 2214830105) (lf 2214830105)) (node (lf 16107815056) (lf 990896933730746424) (lf 16107815056) (lf 16107815056)) (node (lf 13577380161132323242032) (lf 120952453464100) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3359067))) (node (node (node (lf 11208302727) (lf 1597498) (lf 11208302727) (lf 11208302727)) (node (lf 15839084684) (lf 14362312790) (lf 15839084684) (lf 15839084684)) (node (lf 9224371956933029609626) (lf 9002677715489687502856) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315284664) (lf 13153894448) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11745222791) (lf 92362869375000) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136297) (lf 1098983321566609416) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990851) (lf 8560280116893024223240) (lf 1990851) (lf 1990851)) (node (lf 3457287) (lf 8117459212916736180292) (lf 3457287) (lf 3457287))) (node (node (lf 31337759285257) (lf 14362001436) (lf 31337759285257) (lf 31337759285257)) (node (lf 1477237857281687560) (lf 127556167467044) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7449976939) (lf 81367081975828) (lf 7449976939) (lf 7449976939)) (lf 3277113)) (node (node (lf 1315106069458231330) (lf 7822239238048180518958) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 120410819158163) (lf 945864786217418822) (lf 120410819158163) (lf 120410819158163)) (node (lf 7718199347) (lf 1044942872669356068) (lf 7718199347) (lf 7718199347)) (lf 3342691)))) (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (node (lf 8486322021408760414342) (lf 119858981978166) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510330785989) (lf 14094426194) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114419) (lf 882796790993518630) (lf 16712114419) (lf 16712114419))) (node (node (lf 92918464454789) (lf 79166716444688) (lf 92918464454789) (lf 92918464454789)) (node (lf 62125695639569) (lf 981901275321548884) (lf 62125695639569) (lf 62125695639569)) (node (lf 68725718556701) (lf 8707628889501600137224) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056887) (lf 1098999263142838320) (lf 1056887) (lf 1056887))) (node (node (lf 3422724115) (lf 14227767320) (lf 3422724115) (lf 3422724115)) (node (lf 516143) (lf 1044940126306500620) (lf 516143) (lf 516143)) (node (lf 1099008067021611204) (lf 9395535884) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490073) (lf 129755660517446) (lf 3490073) (lf 3490073))) (node (node (lf 10478164982626875817996) (lf 119855089664028) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5033730061) (lf 105015708942384) (lf 5033730061) (lf 5033730061)) (node (lf 8389533805) (lf 8707745989688981749780) (lf 8389533805) (lf 8389533805)) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 1015866) (lf 31338833158153) (lf 31338833158153)) (node (lf 1761367) (lf 16375513183) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 127554489745446) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624254603) (lf 9664151568) (lf 13624254603) (lf 13624254603)) (node (lf 1466517) (lf 105013293342740) (lf 1466517) (lf 1466517)) (node (lf 1585337444088922204) (lf 7231952413996934955016) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056431) (lf 127555295051826) (lf 2056431) (lf 2056431))) (node (node (lf 15944596496389) (lf 1008926169741606936) (lf 15944596496389) (lf 15944596496389)) (node (lf 125908377182341) (lf 909832138022010900) (lf 125908377182341) (lf 125908377182341)) (node (lf 15503777959) (lf 7231952416195958210572) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 127558113624156) (lf 3260709) (lf 3260709))) (node (node (lf 1564833) (lf 11274879016) (lf 1564833) (lf 1564833)) (node (lf 16040714443) (lf 11946156082) (lf 16040714443) (lf 16040714443)) (node (lf 16040943823) (lf 909818389160312868) (lf 16040943823) (lf 16040943823)) (lf 3162451))) (node (node (node (lf 13221601413) (lf 927833893154439208) (lf 13221601413) (lf 13221601413)) (node (lf 127555698237576) (lf 123159127523406) (lf 127555698237576) (lf 127555698237576)) (node (lf 138003542139091) (lf 666607514057605128) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872496543863466164280) (lf 11945787440) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3154255887) (lf 8265105194513416765456) (lf 3154255887) (lf 3154255887)) (node (lf 101717107859607) (lf 1004410478170505224) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 111059801817096) (lf 1892581) (lf 1892581)) (node (lf 17248952545) (lf 115461069619256) (lf 17248952545) (lf 17248952545))) (node (node (lf 5838921751) (lf 11677319196) (lf 5838921751) (lf 5838921751)) (node (lf 118211393151111) (lf 107758515421220) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835915945) (lf 115458116829196) (lf 136904835915945) (lf 136904835915945)) (lf 3309873)) (node (node (lf 6509830169) (lf 7822347321140702724136) (lf 6509830169) (lf 6509830169)) (node (lf 1728595) (lf 909834889686761540) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 891810587452260388) (lf 16175194349) (lf 16175194349)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 14227767331) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060971) (lf 14630748250) (lf 61026184060971) (lf 61026184060971)) (node (lf 6510321755) (lf 828737101985251336) (lf 6510321755) (lf 6510321755)) (node (lf 2056315) (lf 1098986069003108400) (lf 2056315) (lf 2056315))) (node (node (lf 1187857) (lf 963862685005709336) (lf 1187857) (lf 1187857)) (node (lf 1405189058262908968) (lf 76972189581324) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 7315726437) (lf 9003056017858387312648) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 9002920942854914785348) (lf 3244301) (lf 3244301))) (node (node (lf 10330428900450345582600) (lf 16643981340) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 7181295691) (lf 11140849702) (lf 7181295691) (lf 7181295691)) (node (lf 8255266859) (lf 747678905225494548) (lf 8255266859) (lf 8255266859)) (lf 3440955)) (node (node (lf 1368103) (lf 113261375242286) (lf 1368103) (lf 1368103)) (node (lf 8043744303020015894674) (lf 14966898758) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662515) (lf 13556596772) (lf 16443662515) (lf 16443662515)) (lf 3342697)))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 12214829110) (lf 31338833174565) (lf 31338833174565)) (node (lf 117112149942421) (lf 1044950569250971730) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712114389) (lf 1062940778772693030) (lf 16712114389) (lf 16712114389))) (node (node (lf 92368641532038) (lf 756683904920027152) (lf 92368641532038) (lf 92368641532038)) (node (lf 1369155862660448272) (lf 8855419057754612645974) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 15034196186) (lf 909801896485978120) (lf 15034196186) (lf 15034196186)) (node (lf 1007727) (lf 7231952437086679138354) (lf 1007727) (lf 1007727))) (node (node (lf 10134659219) (lf 16107044888) (lf 10134659219) (lf 10134659219)) (node (lf 581699) (lf 1098983321835044876) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 91268860657676) (lf 7047274535) (lf 7047274535)) (node (lf 3440925) (lf 120959835799626) (lf 3440925) (lf 3440925))) (node (node (lf 270359) (lf 136347764326428) (lf 270359) (lf 270359)) (node (lf 7315628101) (lf 111063492804656) (lf 7315628101) (lf 7315628101)) (node (lf 131957302051044) (lf 8707773011286746021908) (lf 131957302051044) (lf 131957302051044)) (lf 3162443))) (node (node (node (lf 2483101701) (lf 13087408144) (lf 2483101701) (lf 2483101701)) (node (lf 57728186064937) (lf 1080983764853276730) (lf 57728186064937) (lf 57728186064937)) (node (lf 118211661586583) (lf 1099005865245966440) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 11408900138) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624369291) (lf 116557896908816) (lf 13624369291) (lf 13624369291)) (node (lf 2007225) (lf 134153237332063) (lf 2007225) (lf 2007225)) (node (lf 1585337444088922144) (lf 8560117987306438590472) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1958111) (lf 7305793459875714990136) (lf 1958111) (lf 1958111))) (node (node (lf 10182981046450943836164) (lf 131949717749784) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1026937276495052932) (lf 12819005460) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500755017) (lf 8707691942095406694412) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211559) (lf 134155988795496) (lf 3211559) (lf 3211559))) (node (node (lf 1564827) (lf 119858042454056) (lf 1564827) (lf 1564827)) (node (lf 16040714383) (lf 882810542673657912) (lf 16040714383) (lf 16040714383)) (node (lf 16040714415) (lf 1062940778772611108) (lf 16040714415) (lf 16040714415)) (lf 3293523))) (node (node (node (lf 1006706695) (lf 92369916493864) (lf 1006706695) (lf 1006706695)) (node (lf 11745452171) (lf 117661971955796) (lf 11745452171) (lf 11745452171)) (node (lf 138003542139035) (lf 6789068426640514777096) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775554745) (lf 891813885987192880) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5301723143) (lf 92361661317144) (lf 5301723143) (lf 5301723143)) (node (lf 135801968320663) (lf 945830694914506760) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876131) (lf 115457848393736) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 129754720993336) (lf 3219847) (lf 3219847))) (node (node (lf 14429642887) (lf 100060390408220) (lf 14429642887) (lf 14429642887)) (node (lf 1035945575395639430) (lf 111063492804644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803241) (lf 129751768203276) (lf 136905372803241) (lf 136905372803241)) (lf 3277107)) (node (node (lf 303139) (lf 954855488301465640) (lf 303139) (lf 303139)) (node (lf 102157552558725185994768402) (lf 13154115652) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952553) (lf 891813885987192868) (lf 17248952553) (lf 17248952553)) (lf 3473761))) (node (node (node (lf 1122313) (lf 14631329882) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 136355548954736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51133398294557) (lf 990866690986508296) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315739) (lf 1062958370958917680) (lf 16846315739) (lf 16846315739))) (node (node (lf 10035172900632860393480) (lf 11677319192) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16711622839) (lf 860288693293219852) (lf 16711622839) (lf 16711622839)) (node (lf 7852630117) (lf 7231790286609372577804) (lf 7852630117) (lf 7852630117)) (node (lf 3440913) (lf 129755526299716) (lf 3440913) (lf 3440913))) (node (node (lf 3959660571) (lf 119852807815196) (lf 3959660571) (lf 3959660571)) (node (lf 99740291233317385788735498) (lf 882798991828877354) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 882786895388868628) (lf 15906726091) (lf 15906726091)) (lf 3350935)) (node (node (lf 88859811084653856798556166) (lf 131953073193006) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1744981) (lf 945866985240674378) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 14093533220) (lf 16846315699) (lf 16846315699)) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 8265123229802647207990) (lf 26940786663433) (lf 26940786663433)) (node (lf 134705007206549) (lf 14967079004) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147507) (lf 8560118003799113007142) (lf 8121147507) (lf 8121147507))) (node (node (lf 5033271307) (lf 756683906128085008) (lf 5033271307) (lf 5033271307)) (node (lf 12282388627) (lf 1008923972597448790) (lf 12282388627) (lf 12282388627)) (node (lf 778331) (lf 1044909887320358920) (lf 778331) (lf 778331)) (node (lf 909407) (lf 8117459203021131530290) (lf 909407) (lf 909407))) (node (node (lf 12013723795) (lf 117653516124184) (lf 12013723795) (lf 12013723795)) (node (lf 1630403) (lf 860280997248581652) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 882782497342357516) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 8560280153176907939914) (lf 3359007) (lf 3359007))) (node (node (lf 221199) (lf 100066832859176) (lf 221199) (lf 221199)) (node (lf 1495254456089526340) (lf 120959097602096) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 7584210991) (lf 127553281785876) (lf 7584210991) (lf 7584210991)) (lf 3457357))) (node (node (node (lf 4630618117) (lf 1335324) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160359) (lf 14227767368) (lf 128105521160359) (lf 128105521160359)) (node (lf 1108007568553951382) (lf 630578717843881992) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9150697582724241866934) (lf 111062083518506) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1140957195) (lf 131951059927056) (lf 1140957195) (lf 1140957195)) (node (lf 1499191) (lf 860268901815189512) (lf 1499191) (lf 1499191)) (node (lf 1153045214564941984) (lf 8117450172732132589576) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067577) (lf 8560172056890246201400) (lf 8658067577) (lf 8658067577))) (node (node (lf 116558232961156) (lf 927833887449874460) (lf 116558232961156) (lf 116558232961156)) (node (lf 47834057990151) (lf 1044940126843371540) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642281) (lf 8707745985290935238668) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195179) (lf 9003074085033454960744) (lf 3195179) (lf 3195179))) (node (node (lf 1564815) (lf 11275305000) (lf 1564815) (lf 1564815)) (node (lf 16174932113) (lf 12348547128) (lf 16174932113) (lf 16174932113)) (node (lf 62129722695729) (lf 101158828245028) (lf 62129722695729) (lf 62129722695729)) (lf 3408215))) (node (node (node (lf 4765048839) (lf 13087719478) (lf 4765048839) (lf 4765048839)) (node (lf 1400973) (lf 14228095060) (lf 1400973) (lf 1400973)) (node (lf 138003407790235) (lf 81372987424776) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905641238713) (lf 990893079265738800) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11745239183) (lf 119852807454744) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651826838) (lf 990896930509520904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892515) (lf 120955406614536) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 9003002001051137835064) (lf 3293443) (lf 3293443))) (node (node (lf 31337759301653) (lf 475164) (lf 31337759301653) (lf 31337759301653)) (node (lf 57729259986953) (lf 1564708) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425576) (lf 9003001976861882023948) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424567)) (node (node (lf 1368227) (lf 1008898683830009896) (lf 1368227) (lf 1368227)) (node (lf 120410953392339) (lf 1062957277017636932) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679251) (lf 1044936275599491108) (lf 7852679251) (lf 7852679251)) (lf 3162467))) (node (node (node (lf 22541666230281) (lf 16107044931) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384938639) (lf 1008926169741606984) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510321749) (lf 6789149491433807593480) (lf 6510321749) (lf 6510321749)) (node (lf 70926889558125) (lf 14093533232) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10035244966473436856328) (lf 12214255640) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 32439015923739) (lf 891789698409218060) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564517) (lf 8117234002149041668108) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 8707908145663846449220) (lf 3178773) (lf 3178773))) (node (node (lf 14698111115) (lf 1008919572671741980) (lf 14698111115) (lf 14698111115)) (node (lf 129207314768011) (lf 945860936517435434) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250187) (lf 1062930883168043028) (lf 16846250187) (lf 16846250187)) (lf 3260741)) (node (node (lf 127005338443943) (lf 954858786836348974) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327135158341) (lf 14966931530) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867123) (lf 16375513124) (lf 68727597867123) (lf 68727597867123)) (lf 3506545))))) (node (node (node (node (node (lf 90117) (lf 3342709) (lf 90117) (lf 90117)) (node (lf 6715398561535624495238) (lf 113261912113206) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 64327672045589) (lf 1062960569982378058) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781798484) (lf 1099008059235991588) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 79791760605864921497911300) (lf 1015875) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941189333009) (lf 8265123242996786741326) (lf 26941189333009) (lf 26941189333009)) (node (lf 68725987057693) (lf 8707610875103090622472) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020088513050675347548) (lf 16375513136) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805715081) (lf 131948912001048) (lf 10805715081) (lf 10805715081)) (node (lf 1564735) (lf 9396019212) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 828739301008506892) (lf 16443613413) (lf 16443613413)) (node (lf 3408153) (lf 8117513257211776352326) (lf 3408153) (lf 3408153))) (node (node (lf 10477894764999764770828) (lf 1080981565829988380) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8634058124478159274122) (lf 1062954526829281322) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194667) (lf 7453367392674450538516) (lf 7584194667) (lf 7584194667)) (lf 3227975))) (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 31339370061861) (lf 15033172026) (lf 31339370061861) (lf 31339370061861)) (node (lf 1098995421161226388) (lf 15838576735) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986798647) (lf 8560199068592405823526) (lf 7986798647) (lf 7986798647))) (node (node (lf 9597722763) (lf 756683910557270032) (lf 9597722763) (lf 9597722763)) (node (lf 1515699) (lf 1117015861212676192) (lf 1515699) (lf 1515699)) (node (lf 1827031) (lf 97865662087176) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 115460666966066) (lf 2105567) (lf 2105567))) (node (node (lf 7748434236364146507923) (lf 1008919572671741976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6778593349) (lf 882810540257738772) (lf 6778593349) (lf 6778593349)) (node (lf 16040911015) (lf 7748434228663000907788) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 127557442535506) (lf 3178789) (lf 3178789))) (node (node (lf 1319067) (lf 981877083783774248) (lf 1319067) (lf 1319067)) (node (lf 12322920488879339913230) (lf 891817741525762098) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 91262686642212) (lf 16175194343) (lf 16175194343)) (lf 3457359))) (node (node (node (lf 10000343173) (lf 11275624488) (lf 10000343173) (lf 10000343173)) (node (lf 127554691580040) (lf 16643981384) (lf 127554691580040) (lf 127554691580040)) (node (lf 104576584825608357357961242) (lf 8559919828922833928200) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621122617) (lf 9003074050948594499626) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 9731940485) (lf 7822347307946563190800) (lf 9731940485) (lf 9731940485)) (node (lf 101717107957927) (lf 860285394489851912) (lf 101717107957927) (lf 101717107957927)) (node (lf 942183) (lf 108860778528776) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 111063023042616) (lf 8657969249) (lf 8657969249))) (node (node (lf 5838675991) (lf 1080956277062172700) (lf 5838675991) (lf 5838675991)) (node (lf 98531217821732469624815622) (lf 12818186276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 8117477196528920117260) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178801)) (node (node (lf 2214830097) (lf 1080956277062434856) (lf 2214830097) (lf 2214830097)) (node (lf 131956429406352) (lf 1044940129259290680) (lf 131956429406352) (lf 131956429406352)) (node (lf 13577380161132323209264) (lf 127550328537124) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3391835))) (node (node (node (lf 13355786375) (lf 589891) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 123159932829786) (lf 1433647) (lf 1433647)) (node (lf 9224371956382669815962) (lf 747672307484622856) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531563521933496) (lf 990899676335603760) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 13892706439) (lf 11274616856) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136281) (lf 860268902083624972) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990819) (lf 8707854069482969071624) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 8707755023276515573828) (lf 3178761) (lf 3178761))) (node (node (lf 10330320810210796666888) (lf 14630469660) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1477237857281671176) (lf 129755190755364) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7315742795) (lf 882786895388770324) (lf 7315742795) (lf 7315742795)) (lf 3309881)) (node (node (lf 10773348921001831055364) (lf 11677417518) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133605361377491) (lf 945864779774967878) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 1062957271447273508) (lf 16577896691) (lf 16577896691)) (lf 3178857)))) (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 123157516910646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 134705007206611) (lf 14093639762) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443662549) (lf 11140464678) (lf 16443662549) (lf 16443662549))) (node (node (lf 79174032212100) (lf 756683904919994384) (lf 79174032212100) (lf 79174032212100)) (node (lf 1369121227842846736) (lf 1008922873085821012) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8389369885) (lf 801715503818473480) (lf 8389369885) (lf 8389369885)) (node (lf 1056879) (lf 1062977062656868400) (lf 1056879) (lf 1056879))) (node (node (lf 5570207763) (lf 14362001432) (lf 5570207763) (lf 5570207763)) (node (lf 1564855) (lf 1044912086343999500) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 990868890009763852) (lf 1892455) (lf 1892455)) (node (lf 3522841) (lf 134153707094086) (lf 3522841) (lf 3522841))) (node (node (lf 10478164980977407000588) (lf 1080987063388209180) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7315628107) (lf 107764957872176) (lf 7315628107) (lf 7315628107)) (node (lf 13429788193594314408036) (lf 108861583835156) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424585))) (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 119852807815226) (lf 57728185999397) (lf 57728185999397)) (node (lf 12618104422856248672278) (lf 1062970471157170268) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 129753513033766) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476787339) (lf 79169669513232) (lf 11476787339) (lf 11476787339)) (node (lf 2007219) (lf 12818571312) (lf 2007219) (lf 2007219)) (node (lf 1585320401457348640) (lf 7305739390291907379208) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056383) (lf 129754318340146) (lf 2056383) (lf 2056383))) (node (node (lf 46731190542357) (lf 119855089664024) (lf 46731190542357) (lf 46731190542357)) (node (lf 125358554259650) (lf 909808494965243924) (lf 125358554259650) (lf 125358554259650)) (node (lf 9076870068535266164902) (lf 7453313345080875483148) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309861) (lf 129757136912476) (lf 3309861) (lf 3309861))) (node (node (lf 1826977) (lf 113260972589096) (lf 1826977) (lf 1826977)) (node (lf 13893197967) (lf 990896933328093234) (lf 13893197967) (lf 13893197967)) (node (lf 16040943791) (lf 11140382756) (lf 16040943791) (lf 16040943791)) (lf 3195219))) (node (node (node (lf 13221666949) (lf 963862690173468712) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 131955220676686) (lf 1400875) (lf 1400875)) (node (lf 121510733439131) (lf 6272559592575707807752) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710259417144) (lf 990889780730806320) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301739535) (lf 8855401004873196158992) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669479) (lf 891817738707189768) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 8117477194329896861704) (lf 1925349) (lf 1925349)) (node (lf 141303889133792) (lf 8117513249515194957880) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 12282159251) (lf 954858784151683100) (lf 12282159251) (lf 12282159251)) (node (lf 1035945575865442498) (lf 122608700391460) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905372803301) (lf 8117513225325939146764) (lf 136905372803301) (lf 136905372803301)) (lf 3326257)) (node (node (lf 6509830161) (lf 8043735271623384268840) (lf 6509830161) (lf 6509830161)) (node (lf 50033618231379) (lf 909834883244310596) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194345) (lf 909824986230177828) (lf 16175194345) (lf 16175194345)) (lf 3375457))) (node (node (node (lf 13355901063) (lf 14227767363) (lf 13355901063) (lf 13355901063)) (node (lf 26941189316623) (lf 131956428636256) (lf 26941189316623) (lf 26941189316623)) (node (lf 68725987057755) (lf 882780298319003656) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 945864778902454320) (lf 8389615707) (lf 8389615707))) (node (node (lf 26939175854093) (lf 1080956277062172696) (lf 26939175854093) (lf 26939175854093)) (node (lf 11511308765289750265880) (lf 860280996711710732) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 7852597349) (lf 9003074032256896827400) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 115461874925636) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1015836) (lf 1269787) (lf 1269787)) (node (lf 5302214667) (lf 14966636582) (lf 5302214667) (lf 5302214667)) (node (lf 7181262891) (lf 91269397528596) (lf 7181262891) (lf 7181262891)) (lf 3473723)) (node (node (lf 56628003266567) (lf 116559910174766) (lf 56628003266567) (lf 56628003266567)) (node (lf 8929188018558074372242) (lf 1044943978019749958) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 990902974870536228) (lf 16577880275) (lf 16577880275)) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 963870381587365942) (lf 22542605918217) (lf 22542605918217)) (node (lf 134704470319253) (lf 1062964973599031378) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443547861) (lf 1098969576328527910) (lf 16443547861) (lf 16443547861))) (node (node (lf 92368641532036) (lf 9663905808) (lf 92368641532036) (lf 92368641532036)) (node (lf 1466419) (lf 981902374833176662) (lf 1466419) (lf 1466419)) (node (lf 14832845012) (lf 945830694041813000) (lf 14832845012) (lf 14832845012)) (node (lf 1007711) (lf 101167015591986) (lf 1007711) (lf 1007711))) (node (node (lf 10403094675) (lf 16643981336) (lf 10403094675) (lf 10403094675)) (node (lf 614467) (lf 105013292859412) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 8560036924712169029644) (lf 7449927719) (lf 7449927719)) (node (lf 3473693) (lf 127556905664586) (lf 3473693) (lf 3473693))) (node (node (lf 270351) (lf 95668786282536) (lf 270351) (lf 270351)) (node (lf 6241689613) (lf 115461539381296) (lf 6241689613) (lf 6241689613)) (node (lf 1957999) (lf 9002920916466635718676) (lf 1957999) (lf 1957999)) (lf 3244363))) (node (node (node (lf 4630585349) (lf 1335320) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128457) (lf 1117015860944044090) (lf 57727649128457) (lf 57727649128457)) (node (lf 135804116066455) (lf 1099008064269221996) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 1062942977795948586) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624500363) (lf 117657408552976) (lf 13624500363) (lf 13624500363)) (node (lf 16443187349) (lf 860264503768612872) (lf 16443187349) (lf 16443187349)) (node (lf 17248821469) (lf 8707691939896383438856) (lf 17248821469) (lf 17248821469)) (node (lf 1958079) (lf 7453367412465659838520) (lf 1958079) (lf 1958079))) (node (node (lf 10182981046451145187332) (lf 92362869375004) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1026937276495052932) (lf 9932890132) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500754985) (lf 7453367388276404027404) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227943) (lf 134156257230956) (lf 3227943) (lf 3227943))) (node (node (lf 1826971) (lf 123156577386536) (lf 1826971) (lf 1826971)) (node (lf 8781650092016033906830) (lf 882806688410271800) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 909820588183601188) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342675))) (node (node (node (lf 2617319431) (lf 11678277678) (lf 2617319431) (lf 2617319431)) (node (lf 15772016811) (lf 123159530176596) (lf 15772016811) (lf 15772016811)) (node (lf 138003407855819) (lf 7231790284410349322248) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775456441) (lf 909828284765110320) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5301985295) (lf 229400) (lf 5301985295) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 9127321608) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925351) (lf 8560235080896750436360) (lf 1925351) (lf 1925351)) (node (lf 3252619) (lf 134152767569976) (lf 3252619) (lf 3252619))) (node (node (lf 14429905047) (lf 1008906378532012060) (lf 14429905047) (lf 14429905047)) (node (lf 8486466157489704943750) (lf 111057050353700) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465828) (lf 134149814779916) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309875)) (node (node (lf 319523) (lf 8855401018067335692328) (lf 319523) (lf 319523)) (node (lf 102158438002440724053245970) (lf 990899676537126980) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731837160) (lf 909828284765110308) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3490145))) (node (node (node (lf 13745036271623) (lf 15033720928) (lf 13745036271623) (lf 13745036271623)) (node (lf 91277957943849737030778894) (lf 16107143280) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8389369947) (lf 1044909887320260616) (lf 8389369947) (lf 8389369947)) (node (lf 16846250203) (lf 13556596784) (lf 16846250203) (lf 16846250203))) (node (node (lf 10035244958226898321416) (lf 95662343831576) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 136901614297257) (lf 882810539720867852) (lf 136901614297257) (lf 136901614297257)) (node (lf 7315693637) (lf 7305577262904345001996) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 134153572876356) (lf 3457297) (lf 3457297))) (node (node (lf 6107144219) (lf 123151745351708) (lf 6107144219) (lf 6107144219)) (node (lf 129207314800843) (lf 1004410480452206634) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 9932505108) (lf 15906726059) (lf 15906726059)) (lf 3547567)) (node (node (lf 88859811120682653817520134) (lf 136351119769646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132995625029) (lf 945866978798223434) (lf 51132995625029) (lf 51132995625029)) (node (lf 16309182643) (lf 14764703780) (lf 16309182643) (lf 16309182643)) (lf 3441009)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 57727649128487) (lf 589882) (lf 57727649128487) (lf 57727649128487)) (node (lf 134704470204565) (lf 15570821224) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147495) (lf 107763280150566) (lf 8121147495) (lf 8121147495))) (node (node (lf 2885804043) (lf 92368640737296) (lf 2885804043) (lf 2885804043)) (node (lf 16308953267) (lf 8855446081551400173658) (lf 16308953267) (lf 16308953267)) (node (lf 778327) (lf 1062924286098276360) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 9002902918560800620594) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161207443) (lf 123151745351704) (lf 14161207443) (lf 14161207443)) (node (lf 1663171) (lf 105013292957716) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 909804095509233676) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 8707854105766852788298) (lf 3408159) (lf 3408159))) (node (node (lf 778267) (lf 7896026211044618059816) (lf 778267) (lf 778267)) (node (lf 1495245658788495372) (lf 127556167467056) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 7449927727) (lf 129752305074196) (lf 7449927727) (lf 7449927727)) (lf 3490125))) (node (node (node (lf 2483200005) (lf 1597468) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402121) (lf 14362001480) (lf 128104447402121) (lf 128104447402121)) (node (lf 1108007568553853078) (lf 7231754255613330292744) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2039929) (lf 115460130095146) (lf 2039929) (lf 2039929))) (node (node (lf 1946263563) (lf 136349106503696) (lf 1946263563) (lf 1946263563)) (node (lf 31339772796967) (lf 666607518017028104) (lf 31339772796967) (lf 31339772796967)) (node (lf 843877) (lf 8560172030501967134728) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 8707746009480191049784) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237015) (lf 954855485616750620) (lf 1237015) (lf 1237015)) (node (lf 56630687883271) (lf 1062954525352886292) (lf 56630687883271) (lf 56630687883271)) (node (lf 62129453998121) (lf 9002893890470824935436) (lf 62129453998121) (lf 62129453998121)) (lf 3309867)) (node (node (lf 1826959) (lf 927833887450136616) (lf 1826959) (lf 1826959)) (node (lf 16175079569) (lf 12819300408) (lf 16175079569) (lf 16175079569)) (node (lf 70926084186161) (lf 107756703318052) (lf 70926084186161) (lf 70926084186161)) (lf 3424599))) (node (node (node (lf 79187223900077411688054791) (lf 475171) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1941675) (lf 123159664394326) (lf 1941675) (lf 1941675)) (node (lf 9224371956933029675210) (lf 8117233999950018412552) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185273) (lf 1044936275599491120) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13892722831) (lf 123151744991256) (lf 13892722831) (lf 13892722831)) (node (lf 9076653868811560468630) (lf 990866691188293640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 127552476479496) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 8707908139066776682552) (lf 3318163) (lf 3318163))) (node (node (lf 31337759301641) (lf 589852) (lf 31337759301641) (lf 31337759301641)) (node (lf 57729259970569) (lf 778276) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621465768) (lf 8707908114877520871436) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3473719)) (node (node (lf 1400995) (lf 1080956277868068904) (lf 1400995) (lf 1400995)) (node (lf 133605092925651) (lf 1062972120760156228) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679219) (lf 909834881834975268) (lf 7852679219) (lf 7852679219)) (lf 3195235))) (node (node (node (lf 40133852274697) (lf 16107724912) (lf 40133852274697) (lf 40133852274697)) (node (lf 855780147877691534) (lf 1117015860944044104) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725987057749) (lf 7231871349203642138632) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366109) (lf 990907372917112880) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9731956877) (lf 100060390408216) (lf 9731956877) (lf 9731956877)) (node (lf 67623924949035) (lf 909832137485139980) (lf 67623924949035) (lf 67623924949035)) (node (lf 6778560549) (lf 8559955859918876213260) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 9003056050843736145988) (lf 3277077) (lf 3277077))) (node (node (lf 119857170497674) (lf 981901273039798300) (lf 119857170497674) (lf 119857170497674)) (node (lf 1053962173398212802) (lf 12819185706) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250155) (lf 1098959680723877908) (lf 16846250155) (lf 16846250155)) (lf 3293509)) (node (node (lf 100616656707719) (lf 9150593962542034059310) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734814781461) (lf 990902981514461258) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306159701) (lf 1044956066809085988) (lf 66528306159701) (lf 66528306159701)) (lf 3539313))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 8486322024707362447522) (lf 116560447045686) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 64327135043605) (lf 1062972121162809418) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250566740) (lf 93469628776486) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 79791760605869319544422404) (lf 1597564) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 62125695688745) (lf 9150593980134220103758) (lf 62125695688745) (lf 62125695688745)) (node (lf 8389369941) (lf 93467615510536) (lf 8389369941) (lf 8389369941)) (node (lf 14020102025498824900700) (lf 1044956066809086000) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 720655664502898824) (lf 589848) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 516155) (lf 14966423564) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 882782497342259212) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 120959567364166) (lf 3424537) (lf 3424537))) (node (node (lf 85837127537679366701088780) (lf 117656066375708) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 6241738821) (lf 1098983323848310826) (lf 6241738821) (lf 6241738821)) (node (lf 8389501035) (lf 107762072190996) (lf 8389501035) (lf 8389501035)) (lf 3260743))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 16107044922) (lf 26940786647049) (lf 26940786647049)) (node (lf 9003002017000365523092) (lf 15839518828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 115459861659686) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403029131) (lf 95667175669776) (lf 10403029131) (lf 10403029131)) (node (lf 12416606357) (lf 1117024657305698416) (lf 12416606357) (lf 12416606357)) (node (lf 1827023) (lf 8560090965708674318344) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 8560235103986494619698) (lf 2105535) (lf 2105535))) (node (node (lf 1220629) (lf 113258019799064) (lf 1220629) (lf 1220629)) (node (lf 4899512325) (lf 891817739512496148) (lf 4899512325) (lf 4899512325)) (node (lf 16577781959) (lf 97865930522636) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 129756465823826) (lf 3195173) (lf 3195173))) (node (node (lf 1319063) (lf 1008898681950650408) (lf 1319063) (lf 1319063)) (node (lf 100949364644899552838074382) (lf 909832140035276850) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194319) (lf 828753594659684388) (lf 16175194319) (lf 16175194319)) (lf 3490127))) (node (node (node (lf 13221568645) (lf 13087604776) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962468488) (lf 1015880) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 104576584825608357357895706) (lf 8707493781512778776584) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077753) (lf 828760191729549360) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 79174300680324) (lf 8265069165716397735952) (lf 79174300680324) (lf 79174300680324)) (node (lf 101717107957911) (lf 860288693024784392) (lf 101717107957911) (lf 101717107957911)) (node (lf 942187) (lf 8117459179931387346952) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 8117477220718175928376) (lf 17249018097) (lf 17249018097))) (node (node (lf 5838659603) (lf 1116985074618007580) (lf 5838659603) (lf 5838659603)) (node (lf 98531217821735768159698950) (lf 105015306240036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803303) (lf 8707773006888699510796) (lf 136905372803303) (lf 136905372803303)) (lf 3211569)) (node (node (lf 6509830173) (lf 1116985074618269736) (lf 6509830173) (lf 6509830173)) (node (lf 131956429406352) (lf 1062954527768805432) (lf 131956429406352) (lf 131956429406352)) (node (lf 13577380161132188991536) (lf 129749620228132) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3490139))) (node (node (node (lf 11208351879) (lf 1597512) (lf 11208351879) (lf 11208351879)) (node (lf 26941189349415) (lf 131956025983066) (lf 26941189349415) (lf 26941189349415)) (node (lf 1810525) (lf 765686706262540296) (lf 1810525) (lf 1810525)) (node (lf 1153058410315186360) (lf 1044942872669356080) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 13892968591) (lf 92363808899096) (lf 13892968591) (lf 13892968591)) (node (lf 66524279021593) (lf 666609717040283660) (lf 66524279021593) (lf 66524279021593)) (node (lf 8929278100447367282850) (lf 9003001974662858768392) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 111063828348996) (lf 3211529) (lf 3211529))) (node (node (lf 10330428900450345598996) (lf 15033171996) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1663051) (lf 134153237332004) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 9932406804) (lf 7315742763) (lf 7315742763)) (lf 3359035)) (node (node (lf 10773348921001831055364) (lf 954858784151781422) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133605092909203) (lf 13289119814) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846332147) (lf 1098986069003108388) (lf 16846332147) (lf 16846332147)) (lf 3211625)))) (node (node (node (node (lf 155659) (lf 3473785) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 131953610063926) (lf 1384489) (lf 1384489)) (node (lf 121510330785941) (lf 990907373118521426) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905641205973) (lf 990883183661023270) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 756683911430455428) (lf 9663873040) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1369155862660497448) (lf 1117009264142909524) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 123709890978005) (lf 828737101985349640) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056863) (lf 1099005860212703280) (lf 1056863) (lf 1056863))) (node (node (lf 5570256915) (lf 14630469656) (lf 5570256915) (lf 5570256915)) (node (lf 1564847) (lf 1062954524816015372) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 1044912086343516172) (lf 7449944167) (lf 7449944167)) (node (lf 3375389) (lf 8560280150977884684358) (lf 3375389) (lf 3375389))) (node (node (lf 10478164982626875768844) (lf 1117015860944044060) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 6241738765) (lf 122608700391472) (lf 6241738765) (lf 6241738765)) (node (lf 16175177963) (lf 9002902902068126203924) (lf 16175177963) (lf 16175177963)) (lf 3457353))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 8322089018) (lf 57727112224777) (lf 57727112224777)) (node (lf 12618104422856248573974) (lf 1062970465587028060) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 8707908129171172032550) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624270987) (lf 9664266256) (lf 13624270987) (lf 13624270987)) (node (lf 16443138197) (lf 1564767) (lf 16443138197) (lf 16443138197)) (node (lf 12987084341976450695200) (lf 7453313342881852227592) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023663) (lf 134152364916786) (lf 2023663) (lf 2023663))) (node (node (lf 10182981046451145187346) (lf 123153624596504) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 116561454579844) (lf 945860935041040404) (lf 116561454579844) (lf 116561454579844)) (node (lf 1908841) (lf 101164465455116) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 134155183489116) (lf 3326245) (lf 3326245))) (node (node (lf 1269911) (lf 116559507521576) (lf 1269911) (lf 1269911)) (node (lf 16040714439) (lf 1044940128856637490) (lf 16040714439) (lf 16040714439)) (node (lf 16040911055) (lf 990883183660941348) (lf 16040911055) (lf 16040911055)) (lf 3227987))) (node (node (node (lf 882786900221427845) (lf 1008898686447255592) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 10994736874783047434250) (lf 136353267253326) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 138003542139083) (lf 666607514862911496) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710125199416) (lf 1044932977064558640) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5301723147) (lf 963849493416689680) (lf 5301723147) (lf 5301723147)) (node (lf 100617327796375) (lf 909832137216704520) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990885) (lf 8560199052099731406856) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 120958627840056) (lf 3162371) (lf 3162371))) (node (node (lf 14429642899) (lf 95665833492508) (lf 14429642899) (lf 14429642899)) (node (lf 963883583311200390) (lf 108864469516324) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132506789388457) (lf 120955675049996) (lf 132506789388457) (lf 132506789388457)) (lf 3162419)) (node (node (lf 15100813457) (lf 8265096200508301541416) (lf 15100813457) (lf 15100813457)) (node (lf 63227757764691) (lf 1004413780731969604) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175177961) (lf 11945787428) (lf 16175177961) (lf 16175177961)) (lf 3408225))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060967) (lf 136354475212896) (lf 61026184060967) (lf 61026184060967)) (node (lf 53332555816989) (lf 909801896485879816) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 13288128560) (lf 8389615675) (lf 8389615675))) (node (node (lf 26939175854089) (lf 1116985074618007576) (lf 26939175854089) (lf 26939175854089)) (node (lf 1405189058262794264) (lf 105012756086796) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 7047258181) (lf 666609713080860684) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 120959433146436) (lf 3375377) (lf 3375377))) (node (node (lf 1946378259) (lf 113254932742172) (lf 1946378259) (lf 1946378259)) (node (lf 7181393995) (lf 105014769352746) (lf 7181393995) (lf 7181393995)) (node (lf 16040960235) (lf 93468420816916) (lf 16040960235) (lf 16040960235)) (lf 3506491)) (node (node (lf 88858040197222780681601030) (lf 117659421818926) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8929206032956583854226) (lf 1062958376529264710) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880243) (lf 1044946171204288548) (lf 16577880243) (lf 16577880243)) (lf 3211631)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 1080963973643829302) (lf 57727112241189) (lf 57727112241189)) (node (lf 134705007206597) (lf 14765514844) (lf 134705007206597) (lf 134705007206597)) (node (lf 1117027414004498644) (lf 97867675353126) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1138699) (lf 1008885487810871312) (lf 1138699) (lf 1138699)) (node (lf 11289920813158002606098) (lf 8855446079352376918102) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15034196180) (lf 9127198728) (lf 15034196180) (lf 15034196180)) (node (lf 974959) (lf 107764085456946) (lf 974959) (lf 974959))) (node (node (lf 12013707411) (lf 1015832) (lf 12013707411) (lf 12013707411)) (node (lf 680003) (lf 81370236092436) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 93467883945996) (lf 7986798631) (lf 7986798631)) (node (lf 3490077) (lf 129755928952906) (lf 3490077) (lf 3490077))) (node (node (lf 778273) (lf 783718698971414568) (lf 778273) (lf 778273)) (node (lf 7315431437) (lf 1564720) (lf 7315431437) (lf 7315431437)) (node (lf 7584211051) (lf 115458653700116) (lf 7584211051) (lf 7584211051)) (lf 3342667))) (node (node (node (lf 1409392645) (lf 1597464) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 136347764326458) (lf 57728185999369) (lf 57728185999369)) (node (lf 1108007568553951430) (lf 5460866824533992112136) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781943) (lf 101166478721066) (lf 16577781943) (lf 16577781943))) (node (node (lf 7453250302387237781643) (lf 119856431841296) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2007189) (lf 630578720997998600) (lf 2007189) (lf 2007189)) (node (lf 15101304993) (lf 7453367386077380771848) (lf 15101304993) (lf 15101304993)) (node (lf 9445859000902036996286) (lf 107764488110136) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14295408787) (lf 11274616860) (lf 14295408787) (lf 14295408787)) (node (lf 1630279) (lf 990896931314827284) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 107761535320076) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309863) (lf 8707908158857985982556) (lf 3309863) (lf 3309863))) (node (node (lf 1237135) (lf 131952670539816) (lf 1237135) (lf 1237135)) (node (lf 16175079631) (lf 891817741928415288) (lf 16175079631) (lf 16175079631)) (node (lf 1974385) (lf 11408850980) (lf 1974385) (lf 1974385)) (lf 3424597))) (node (node (node (lf 4764803079) (lf 13087653934) (lf 4764803079) (lf 4764803079)) (node (lf 15771984011) (lf 131955623329876) (lf 15771984011) (lf 15771984011)) (node (lf 120410684874907) (lf 7305577260705321746440) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283625) (lf 945857082320945200) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9731956875) (lf 4832067608) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925158) (lf 12818907144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990887) (lf 8707809033486695284744) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 8560280143281303289912) (lf 3260675) (lf 3260675))) (node (node (lf 963870385950048390) (lf 1116992771199516700) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57729259987013) (lf 115461539381284) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063144) (lf 8560280119092047478796) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359031)) (node (node (lf 352291) (lf 8855446054063609479208) (lf 352291) (lf 352291)) (node (lf 102158438020455122562727954) (lf 1044942878508122180) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 12348489764) (lf 1990771) (lf 1990771)) (lf 3514795))) (node (node (node (lf 40133852209159) (lf 15033983072) (lf 40133852209159) (lf 40133852209159)) (node (lf 96218744414351) (lf 16644014200) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241869853) (lf 1062924286098178056) (lf 6241869853) (lf 6241869853)) (node (lf 138004951548122) (lf 990902974870536240) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 10035244966473436872716) (lf 963865983540641816) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16711622825) (lf 1004410478438940684) (lf 16711622825) (lf 16711622825)) (node (lf 7315693605) (lf 7453151215494289850380) (lf 7315693605) (lf 7315693605)) (node (lf 3490065) (lf 8560280149878373056580) (lf 3490065) (lf 3490065))) (node (node (lf 6107389979) (lf 136347495497756) (lf 6107389979) (lf 6107389979)) (node (lf 120410416439435) (lf 891817740988891178) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 990873288056373268) (lf 16040943819) (lf 16040943819)) (lf 3178821)) (node (node (lf 100617059377319) (lf 11677958190) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327672045651) (lf 13557555274) (lf 64327672045651) (lf 64327672045651)) (node (lf 9224480056519836713138) (lf 15570108452) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 31338833174537) (lf 13825065018) (lf 31338833174537) (lf 31338833174537)) (node (lf 1098999269653364932) (lf 15570108511) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147479) (lf 8560172046994641551398) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033287691) (lf 756683907067609104) (lf 5033287691) (lf 5033287691)) (node (lf 16308920467) (lf 9150593986731289870426) (lf 16308920467) (lf 16308920467)) (node (lf 778319) (lf 1098953083654111240) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 111062620389426) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 131948912115736) (lf 12013756563) (lf 12013756563)) (node (lf 1728707) (lf 860285395295158292) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 9395634188) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 8707908148962381332554) (lf 3440927) (lf 3440927))) (node (node (lf 188431) (lf 11274764328) (lf 188431) (lf 188431)) (node (lf 1495254456089477132) (lf 129755190755376) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 7449731119) (lf 134150351650836) (lf 7449731119) (lf 7449731119)) (lf 3359055))) (node (node (node (lf 4630683653) (lf 123156241842204) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160329) (lf 14630469704) (lf 128105521160329) (lf 128105521160329)) (node (lf 9076798001593970114710) (lf 7453115184498247565320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393833) (lf 120957688315946) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1946296333) (lf 9664692240) (lf 1946296333) (lf 1946296333)) (node (lf 65424633258023) (lf 105012487553032) (lf 65424633258023) (lf 65424633258023)) (node (lf 876645) (lf 8707745983091911983112) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 108863999754296) (lf 8658067553) (lf 8658067553))) (node (node (lf 1677910035) (lf 963862685005709340) (lf 1677910035) (lf 1677910035)) (node (lf 98531217821735768226848834) (lf 1098983322371915796) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500509225) (lf 108861046964236) (lf 66527500509225) (lf 66527500509225)) (lf 3359023)) (node (node (lf 8191210140627507527822) (lf 954855485617012776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16107962574) (lf 12348809272) (lf 16107962574) (lf 16107962574)) (node (lf 13577380161132323242088) (lf 111055640854564) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3473751))) (node (node (node (lf 9597689991) (lf 1335354) (lf 9597689991) (lf 9597689991)) (node (lf 15906201741) (lf 131955757547606) (lf 15906201741) (lf 15906201741)) (node (lf 8191345281055680184474) (lf 8559955857719852957704) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315284712) (lf 1062950674377408560) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 11745222795) (lf 131948911755288) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 1044940126038065160) (lf 1515577) (lf 1515577)) (node (lf 1925315) (lf 129751499767816) (lf 1925315) (lf 1925315)) (node (lf 3416479) (lf 7453376426261984362564) (lf 3416479) (lf 3416479))) (node (node (lf 18143619751945) (lf 13825064988) (lf 18143619751945) (lf 18143619751945)) (node (lf 1477237857281687620) (lf 120959097602084) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1117024664621449384) (lf 9003074034455920082956) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3506487)) (node (node (lf 1466531) (lf 1116985074887098408) (lf 1466531) (lf 1466531)) (node (lf 118211795902611) (lf 1098986074036666436) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986896947) (lf 13153894436) (lf 7986896947) (lf 7986896947)) (lf 3260771))) (node (node (node (lf 40134926016521) (lf 16644333688) (lf 40134926016521) (lf 40134926016521)) (node (lf 1071961176664260774) (lf 136347764326472) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332555767837) (lf 91268592222216) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419804) (lf 14764703792) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 9731956873) (lf 475160) (lf 9731956873) (lf 9731956873)) (node (lf 11584834533905444192282) (lf 1004413776973873164) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15906709733) (lf 8707529812508821061644) (lf 15906709733) (lf 15906709733)) (node (lf 3293461) (lf 9003074065242245660740) (lf 3293461) (lf 3293461))) (node (node (lf 15944730714125) (lf 1008922871206674460) (lf 15944730714125) (lf 15944730714125)) (node (lf 981897982089117834) (lf 11409285162) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15772246187) (lf 97866467393556) (lf 15772246187) (lf 15772246187)) (lf 3342661)) (node (node (lf 127005875314855) (lf 12214288438) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327135158293) (lf 990902975072010314) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 1062970465587003428) (lf 68727597867093) (lf 68727597867093)) (lf 3178869))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (node (lf 8486285992611741450374) (lf 117659958689846) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12544200348022960848916) (lf 1098989372571549770) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136905641320661) (lf 828753594659766310) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 92918464454791) (lf 1080987066810892384) (lf 92918464454791) (lf 92918464454791)) (node (lf 62125695688721) (lf 8265123246295321624660) (lf 62125695688721) (lf 62125695688721)) (node (lf 6241820701) (lf 8560054936911655288840) (lf 6241820701) (lf 6241820701)) (node (lf 1056891) (lf 1062970465587003440) (lf 1056891) (lf 1056891))) (node (node (lf 1204243) (lf 13825064984) (lf 1204243) (lf 1204243)) (node (lf 516151) (lf 990896930777956364) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 909804095509135372) (lf 16443547845) (lf 16443547845)) (node (lf 3473689) (lf 127556637229126) (lf 3473689) (lf 3473689))) (node (node (lf 10478164982626875818004) (lf 1008926169741606940) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7315480645) (lf 105015306240048) (lf 7315480645) (lf 7315480645)) (node (lf 68727060930661) (lf 8560172037099036901396) (lf 68727060930661) (lf 68727060930661)) (lf 3293511))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 16643981370) (lf 57727649128485) (lf 57727649128485)) (node (lf 1098999269653250196) (lf 16376127604) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130803) (lf 120957419880486) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476770955) (lf 100065222246416) (lf 11476770955) (lf 11476770955)) (node (lf 16443187379) (lf 105012756471820) (lf 16443187379) (lf 16443187379)) (node (lf 1843297) (lf 9002812823478508863496) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 120958225186866) (lf 2056439) (lf 2056439))) (node (node (lf 15944596496403) (lf 1008923970718318616) (lf 15944596496403) (lf 15944596496403)) (node (lf 97926681115941660810297348) (lf 891794096455729172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 8117369110137863028748) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 134154512400466) (lf 3227941) (lf 3227941))) (node (node (lf 1319055) (lf 1116985074618155048) (lf 1319055) (lf 1319055)) (node (lf 13893198023) (lf 12819251250) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 882796790993436708) (lf 16175194287) (lf 16175194287)) (lf 3539279))) (node (node (node (lf 10000375941) (lf 92369916067880) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468488) (lf 116562057658446) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510733439179) (lf 9002641686692668473352) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515448) (lf 882803388063301680) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1171471) (lf 7896161305839299887120) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 882810539452432392) (lf 135802102669491) (lf 135802102669491)) (node (lf 106994141370981130044981282) (lf 8707754990291166740488) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018081) (lf 8707773031077955321912) (lf 17249018081) (lf 17249018081))) (node (node (lf 5838659591) (lf 92367298560028) (lf 5838659591) (lf 5838659591)) (node (lf 127008023109831) (lf 107764957872164) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404841) (lf 9002920912068589207564) (lf 132506789404841) (lf 132506789404841)) (lf 3244337)) (node (node (lf 2214797329) (lf 92367298822184) (lf 2214797329) (lf 2214797329)) (node (lf 16107962512) (lf 891820491177246788) (lf 16107962512) (lf 16107962512)) (node (lf 132507192107241) (lf 134148203610148) (lf 132507192107241) (lf 132507192107241)) (lf 3539291))) (node (node (node (lf 13355835527) (lf 13826023502) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349391) (lf 136354072559706) (lf 26941189349391) (lf 26941189349391)) (node (lf 53332555817045) (lf 74770012209160) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410180968632) (lf 1062957271447273520) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 7600842263877932630150) (lf 927833887449874456) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1405154423445192728) (lf 105012755988492) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1876069) (lf 8707908112678497615880) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 8117477227315245695044) (lf 3293449) (lf 3293449))) (node (node (lf 10330428900450345598984) (lf 16107044892) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 6107553867) (lf 12819152934) (lf 6107553867) (lf 6107553867)) (node (lf 7449960491) (lf 1062930883167944724) (lf 7449960491) (lf 7449960491)) (lf 3391803)) (node (node (lf 1315106069256880132) (lf 11677532206) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929206034056162730178) (lf 13288333382) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662547) (lf 13288128548) (lf 16443662547) (lf 16443662547)) (lf 3309929)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 136351656640566) (lf 26940786663461) (lf 26940786663461)) (node (lf 134704470319301) (lf 1044950575089516626) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712114405) (lf 1044926379994775590) (lf 16712114405) (lf 16712114405))) (node (node (lf 92368171745412) (lf 981863889643962384) (lf 92368171745412) (lf 92368171745412)) (node (lf 11216124826914795094032) (lf 8265123247394833252438) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123160135155924) (lf 882780298319101960) (lf 123160135155924) (lf 123160135155924)) (node (lf 1007735) (lf 1099008059235991600) (lf 1007735) (lf 1007735))) (node (node (lf 5570453523) (lf 15033171992) (lf 5570453523) (lf 5570453523)) (node (lf 565315) (lf 1062972117002059788) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1062926485121433612) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 115462277578826) (lf 3391773) (lf 3391773))) (node (node (lf 270363) (lf 123153624596508) (lf 270363) (lf 270363)) (node (lf 7315480589) (lf 108864469516336) (lf 7315480589) (lf 7315480589)) (node (lf 16175177957) (lf 111060607123476) (lf 16175177957) (lf 16175177957)) (lf 3539273))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061833) (lf 1117009263874179130) (lf 31339370061833) (lf 31339370061833)) (node (lf 135804116164807) (lf 1062977068226936936) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 9003074048749571244070) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476885643) (lf 113259361976336) (lf 11476885643) (lf 11476885643)) (node (lf 1515669) (lf 127556167467103) (lf 1515669) (lf 1515669)) (node (lf 12987084341976450695200) (lf 101164197019656) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023615) (lf 8560280139982768406578) (lf 2023615) (lf 2023615))) (node (node (lf 10182981044251920580612) (lf 1117024657037197336) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 125357547602052) (lf 945837291984273428) (lf 125357547602052) (lf 125357547602052)) (node (lf 66528037642343) (lf 8560117989505461846028) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162407) (lf 129757942218856) (lf 3162407) (lf 3162407))) (node (node (lf 1269903) (lf 117659019165736) (lf 1269903) (lf 1269903)) (node (lf 13893165199) (lf 1062954527366152242) (lf 13893165199) (lf 13893165199)) (node (lf 16040911023) (lf 1044926379994693668) (lf 16040911023) (lf 16040911023)) (lf 3277139))) (node (node (node (lf 1105927) (lf 1080956280485314600) (lf 1105927) (lf 1105927)) (node (lf 10994736881380117200906) (lf 13825441870) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510733373595) (lf 6567707497755597504520) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554793) (lf 882806686598234160) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3154239495) (lf 8265123208911926280208) (lf 3154239495) (lf 3154239495)) (node (lf 135801968418983) (lf 945860934235734024) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876163) (lf 8707773004689676255240) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 127555697705016) (lf 3187075) (lf 3187075))) (node (node (lf 12282159239) (lf 12214255644) (lf 12282159239) (lf 12282159239)) (node (lf 1035941177349128326) (lf 108858027065380) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835899561) (lf 127552744914956) (lf 136904835899561) (lf 136904835899561)) (lf 3195187)) (node (node (lf 15033704592) (lf 8855392010868080934952) (lf 15033704592) (lf 15033704592)) (node (lf 102158438020456222141603906) (lf 13154902084) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17248952557) (lf 882806686598234148) (lf 17248952557) (lf 17248952557)) (lf 3440993))) (node (node (node (lf 7305658333200028598407) (lf 14362894422) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049777679) (lf 15033401440) (lf 61026049777679) (lf 61026049777679)) (node (lf 68725718605909) (lf 9127100424) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255135803) (lf 990900775847247920) (lf 8255135803) (lf 8255135803))) (node (node (lf 26939175837705) (lf 92367298560024) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639145) (lf 860285394758287372) (lf 12416639145) (lf 12416639145)) (node (lf 7047258149) (lf 6567707499954620760076) (lf 7047258149) (lf 7047258149)) (node (lf 3408145) (lf 127556503011396) (lf 3408145) (lf 3408145))) (node (node (lf 1946378251) (lf 117653516124188) (lf 1946378251) (lf 1946378251)) (node (lf 6107521035) (lf 882810541734133802) (lf 6107521035) (lf 6107521035)) (node (lf 16846266603) (lf 8707628896098669903892) (lf 16846266603) (lf 16846266603)) (lf 3522875)) (node (node (lf 88859811120685952419553314) (lf 123156980039726) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8929206034056095482002) (lf 1098987173548294214) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 1062960569982205988) (lf 16846315731) (lf 16846315731)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (node (lf 31339370061863) (lf 8855392018564662329398) (lf 31339370061863) (lf 31339370061863)) (node (lf 121510330671253) (lf 14764728412) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 101166210285606) (lf 2023543) (lf 2023543))) (node (node (lf 2885787659) (lf 6715371526736136437776) (lf 2885787659) (lf 2885787659)) (node (lf 11289920815357025861650) (lf 9150593984532266614870) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 794719) (lf 990866690986606600) (lf 794719) (lf 794719)) (node (lf 974943) (lf 108863597101106) (lf 974943) (lf 974943))) (node (node (lf 14161191059) (lf 113254932742168) (lf 14161191059) (lf 14161191059)) (node (lf 1614019) (lf 747678908379611156) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 828739301008605196) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 134153975529546) (lf 3522845) (lf 3522845))) (node (node (lf 221207) (lf 7822203205952626606120) (lf 221207) (lf 221207)) (node (lf 7315628045) (lf 778288) (lf 7315628045) (lf 7315628045)) (node (lf 7584211023) (lf 120956211920916) (lf 7584211023) (lf 7584211023)) (lf 3391821))) (node (node (node (lf 2483134469) (lf 92369915805724) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335497) (lf 13825065032) (lf 101716168335497) (lf 101716168335497)) (node (lf 999917328870719638) (lf 630578717038575624) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577650871) (lf 107763548586026) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155085) (lf 123154966773776) (lf 1155085) (lf 1155085)) (node (lf 134152768077972) (lf 666607515869544456) (lf 134152768077972) (lf 134152768077972)) (node (lf 17248821409) (lf 107761266884616) (lf 17248821409) (lf 17248821409)) (node (lf 2105473) (lf 8117450199120411656248) (lf 2105473) (lf 2105473))) (node (node (lf 14295408773) (lf 92363808899100) (lf 14295408773) (lf 14295408773)) (node (lf 47834058006599) (lf 990873288258060308) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 8117450174931155845132) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162411) (lf 9003056064037875679324) (lf 3162411) (lf 3162411))) (node (node (lf 1564823) (lf 136350717116456) (lf 1564823) (lf 1564823)) (node (lf 15101190289) (lf 909832140437930040) (lf 15101190289) (lf 15101190289)) (node (lf 62129856946281) (lf 97859890708516) (lf 62129856946281) (lf 62129856946281)) (lf 3359063))) (node (node (node (lf 4764852231) (lf 12215148598) (lf 4764852231) (lf 4764852231)) (node (lf 1053937981793255562) (lf 136353669906516) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 138003407855771) (lf 7453151213295266594824) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956283577) (lf 12348489776) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731956871) (lf 113254932381720) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925142) (lf 9127583752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892547) (lf 9002956938666584981512) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 8707854095871248138296) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 100063880069148) (lf 13745439023113) (lf 13745439023113)) (node (lf 40136939708425) (lf 115455096930340) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461608) (lf 8707854071681992327180) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408183)) (node (node (lf 417827) (lf 9150593959243499175976) (lf 417827) (lf 417827)) (node (lf 102158438020456222074355730) (lf 1044942872669577284) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255348851) (lf 990893079265738788) (lf 8255348851) (lf 8255348851)) (lf 3539297))) (node (node (node (lf 40133852209157) (lf 16107462768) (lf 40133852209157) (lf 40133852209157)) (node (lf 131403384971431) (lf 1117010363385823304) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718605853) (lf 1098953083654012936) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 1062960569982206000) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10035244966473436872712) (lf 1008901980485435416) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 136351858475176) (lf 891817738975625228) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852564549) (lf 81373255860236) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 8707854102468317904964) (lf 3522833) (lf 3522833))) (node (node (lf 14698111123) (lf 8322088988) (lf 14698111123) (lf 14698111123)) (node (lf 129206509461643) (lf 909832139498405930) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943787) (lf 1044916484390125588) (lf 16040943787) (lf 16040943787)) (lf 3195205)) (node (node (lf 96218610196615) (lf 927837185985019950) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132995624981) (lf 13556768842) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 15838576676) (lf 2007157) (lf 2007157)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (node (lf 57728185999399) (lf 14227767354) (lf 57728185999399) (lf 57728185999399)) (node (lf 990909030104334484) (lf 15571083368) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147447) (lf 108862791794726) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885902347) (lf 8264898028930557345808) (lf 2885902347) (lf 2885902347)) (node (lf 133602945163411) (lf 1008926171620704346) (lf 133602945163411) (lf 133602945163411)) (node (lf 1843423) (lf 7231925392399170682888) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 8117477217419641045042) (lf 2105591) (lf 2105591))) (node (node (lf 14161240211) (lf 136347495497752) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 860288693830090772) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 990868890009862156) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 9003074068540780544074) (lf 3490079) (lf 3490079))) (node (node (lf 778263) (lf 92363809046568) (lf 778263) (lf 778263)) (node (lf 1695823) (lf 134153237332016) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 8560280123490093989908) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408207))) (node (node (node (lf 4630814725) (lf 819747502097350696) (lf 4630814725) (lf 4630814725)) (node (lf 101166412513416) (lf 15033172040) (lf 101166412513416) (lf 101166412513416)) (node (lf 1794139) (lf 76974940848136) (lf 1794139) (lf 1794139)) (node (lf 66528440393785) (lf 127554758180906) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9887580933094851559428) (lf 927820693310603280) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93696104730989123407855638) (lf 860280996443275272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942181) (lf 9002893888271801679880) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 8117459206319666413624) (lf 8658034801) (lf 8658034801))) (node (node (lf 1677910023) (lf 981877083783626780) (lf 1677910023) (lf 1677910023)) (node (lf 98530627489893313900199942) (lf 105014769303588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487820840) (lf 9002902897670079692812) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3457327)) (node (node (lf 1318945) (lf 981877083783888936) (lf 1318945) (lf 1318945)) (node (lf 15034073232) (lf 14966784056) (lf 15034073232) (lf 15034073232)) (node (lf 13577312605488510992432) (lf 393252) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3490135))) (node (node (node (lf 10134560903) (lf 548922) (lf 10134560903) (lf 10134560903)) (node (lf 1941645) (lf 136353804124246) (lf 1941645) (lf 1941645)) (node (lf 9224371956933029675162) (lf 8707529810309797806088) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812360888) (lf 909834881834975280) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13892706443) (lf 8321728536) (lf 13892706443) (lf 13892706443)) (node (lf 31339772715033) (lf 1062954524547579912) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925283) (lf 134149546344456) (lf 1925283) (lf 1925283)) (node (lf 3383707) (lf 108864805060676) (lf 3383707) (lf 3383707))) (node (node (lf 31338296188949) (lf 14227767324) (lf 31338296188949) (lf 31338296188949)) (node (lf 1477220814650114056) (lf 120952655151140) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1925227) (lf 747678904554389524) (lf 1925227) (lf 1925227)) (lf 3522871)) (node (node (lf 1315073083908046852) (lf 100067235512366) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 133605361361107) (lf 909835989198389318) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332403) (lf 990899676335603748) (lf 8255332403) (lf 8255332403)) (lf 3309923))) (node (node (node (lf 40134926082057) (lf 1015843) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071961176664260750) (lf 9150539936938691559502) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8389402717) (lf 8117315064743311228936) (lf 8389402717) (lf 8389402717)) (node (lf 14020102025499227619420) (lf 15570108464) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 9731940489) (lf 4832313368) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957909018) (lf 945860934504169484) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443580645) (lf 9002677717688710758412) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 111063962566726) (lf 3326229) (lf 3326229))) (node (node (lf 18143888187405) (lf 116556554731548) (lf 18143888187405) (lf 18143888187405)) (node (lf 1053955576127045770) (lf 990896932791222314) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 101165002326036) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162439)) (node (node (lf 100617059360903) (lf 100063880101942) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327672045637) (lf 1044946177043005514) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250681428) (lf 1062977062656868388) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3277173))))))
set_option maxRecDepth 524288 in
private def p36283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cdc7688fd51baa395c7cc872b0db61dec2828eb5061e000c010801b075e3b4c26784c91f423b0c7d2832706aa3eba7d0c7371da2141475a80030036004c1c48fa11a593e9626784cd07e20fe47db4f99844e078a39bc7371ba93e3626784c9069d1cde2c08003075e14b42848fa500063b0c0548d2d006e02cc71a85650a5a16041d7850903a2025400984e7099e3eb439486d70df60e5c766832d07e2102420b8ec91afe042c7c6813080070ebc76984e709a2133c26580031baa07447cc8eb50a0a011476880291f9a35fc01d8fdb0e6e385c2888fd70e461ca436786d70fb23efc7e5c3130ac6131a39bc3af1da6000c26884cf1baa3e6475a804500523f6c7e587369f7f3efc7614fdb8bb2176c76481211d253f3e33d84030c051cde6ea8fcd1afe00ec1d78ed30006074427381e50e461b3c3ec87370e521b5c26884cf1f323ad402280290a0a3b442648bbf1f9e38d42b28fdb1d860c4c05084c7049a143c1318ebd04160d4419683dd1f353f6e27384cf09963efe7df83809f9f000c6ea8f991d6a14147688fcd1afe00ec0e884e703ca1c94368874509a2132c72b85b91fb63f3c1474fdb808a3f46074808a9f9b37541d78ed3000613442678f991d6a011401481151d26176c08384e70a0a3b447e881e1022e3b247e683f1065907860e881e09fa33f2c6ea4fab83a23eaa7e6c3150e461ca436786d70f521ffc1ea8603087e19ec766841709253e661d78ed3099e132c7e687230d9e1ea47e88041008634b46bf8389072610147618ecd1f320e027e8cfcd0e561b6c3bd8dd5007e0c3c00183af1da6139c26884cf099200a47ae8d7f080a0c9c1aa8ebd01160d3c07f83a71a5a0e247614f5d820e1cac36d877b0e461b3c3d4830f075e3b4c2738115022e3a4c76485db07f20f4c19384291eb93f367e68dd49ebb133c264835506a23af2001cfd11baa00dc696800304b238d2001cfd11baa018470b82151faa3b440e980631d7a143c0278e5704ca3d740014fd58a0a375401f8eb49fa33f447ea8dd49fb320143f54fd580c2385c0e984e71fa93f5e0e984e71baa3f5610a81e49fa3375402780631d7a1c8c367872f00c2385c0e9850f042a07c47e88fd39c6a099472b4fd1899613440318ebd0a1e018470b87230d9e1cbc02781d3042a07c47e7c26304ad3f3601f84e71f990ebe7e78dd50a0e3ad401f81d10a063b4427383af1f9607927e7c5071d6a140c7e48ed09f9b078c7e5c2271cad3f261c383951f873b0c0548d2c875f1c8c367877f0a0e3ad418784ff1d9e133c2658fc31afe0ebc1c383951d8634b402380c501fe32bc1bf8fc7873e0e9c75e850f00aa0d021d7c5071d6a13fc76784d1099e13245dd8bbf06aa0d6c75e8caf00c60d3c02183af00523ddc081808a9f871cac36d877b0a0e3ad47e18fc5870e3b0a7e1c5071d6a133c2658fc51f860e027e2cdd50a0e3ad401f830f09fe3b3c27384cf09920c9c1aa835b1d7a32bc1d38063069d3f0e1fd84011f813efe7df840307fa3f0676684471d913efe3d787ff1f32180c33d8ecc9f7b1b5c3ff86029f7718dc0a982d69f7307440f34fb79d923ed622383ec9f6732bc0778e569f6316d41e04faf9d7a0e9c1a74fad9baa3eae01b81e69f530e3c6964fa59baa3e946bf85051da20094009832d082e0e2c7664fa58a0a3b442b183130a0e3b4c27380950026074418b8bb9177a00ec7d28d2d014e38d419683f11f3a1c8c39486cf0dae1b3439b86fb049e0e2c76684091f2a3b240b8810b0db93e9e2dc8e569f4b14141c78ed09f47006c009808a8f231e4440987229f4303fc04546df8042004c09c46dd826204bc00781c1027e0624386870f0dbe1b7438c8703034201440b34f9f87fa042c0984f9d89f2079a7cdc63702a610e27ccc43f088e3b247cbc3150bb2042c1ea4f9583a20fc42048ec90216079c7c9c1311f231ca47c7c7ef0df53e3601b81d107e22ee45de818102fe05f4766841508123b4c76483150bb2042c0f387230e521b3c36b86cd0e6e1ea437d87ff001e09341ea812f0c0604fc067866b088a06843e1881b0e353e2e32786550d693e26024832e9f0f050c30e8f8582ce3e0e3258f818e121f544074f7f8b4e0a02049c3070282187c160864b0eaa209c4034091812600440484f7b86363dea7bec51f04720b2403482089ef715f4059837e9ef313942d985e50d693dde089811103793dd63a688130ff93d9e7b3872e9ee70c5c1d3832f09960dfa7b8c30d04fd3dbe25285b107651e1e3e487868fe3209c3f84f6d90261e427b5c6cf0efd3da63bf8f6790261f8a3ccc7f70f31106e18b841a9b6715942b18db2800f204c39b4003800e000c2b2824c9ecb0e2c7314f638dae1eba7b0c50f06813d7e36887e48f0314047ac47518dae1d423a7c6d10f011cc639888150e9d3d767ab81f09eb720543984f59862e0cba20dc50708360cca13dc30d04f53d5e39888150e713d56409872e9ea71f44379c7f70de53d460a6815100513d3e0a7814b00513d3603682089e971d9441388169e93021c04480289e8f3d1c76383951d653d1e1c783891d753d161aa835b1985078e0e881e29e8721ec418828710a93d06032806903793cfe02483329e7b3cf479f802d006233b279fcf3d189200dc61a4f3d805e00d401d8c369e773cec6a883931e553cee1ca83911a99) (ReplayFast.packedGroup 6 0x3e223e9c4a10fa53dfe1868f7e84fb0c3413e43b3894a0eca22dc4a108b50cb618b832c86670c5c199432b862e0caa1c1c31b07050df618d837c86f70c6c1bd42d586160b5216cc30b05b10b6e18582da87cf0c741f3420983b20822102c1d90409082e0ec820a87df0c741f743e9863a0fa2101c1d904050d4618c8350887b128c21e443b894610ea21cc4a308710b4e18582d285af0c2c16b42a183ba0a8212bc1db04ad0d4e18c8352869f0c641a7434b86320d2a1a6c31906990dfe18d837e87030c6c1c043ed863a0fb221ac4a3086910de25184368973127c25c44638942118a22fc4a108bd1176250845c88c3128423050278632409a7cdc4a31f353eee1858fbaa07301243c04f7d83b23df220dc04b083540de0b290358f9e1c16405870484ff080c104852304fd1c6e38d81a0a06700f419347bf8faa1efa3acc80b0eb140c62d385d2a05f1804193877b100140b60849006a0571bf440050298a4e147c32f42798d6a09e40de502780da14a41a9502581c203740144327861e0c9a811d02307fa0fe46c250239b2a10147755021920a280416f89a887d70c741f5501f861a03647bf501d82e2061a80dc179203303540de501789fa156280ac6c108fa403438bc1c50fae061c221c7730e2d0f2e0ba866f0796110a258c49709610cc60228330a027147c2ac50118b461684272500f8f9e20264058808a01b125c0e2847d0959402e80588e305c62662805c2e505c223e2804c51f0aa9351e1c383951a8d401e187803d025e3f8419343eb8be60faa800d00112250fae09083eaa00b121c23c898ca0070c6c2be84e4a00326dc16f8a0e9fff045c1f64ffd80c208227fdc5270a461ad214ac1d705293fe61fd8cb69fef0a1c4f94ff5863a045c1f54ff3863a0faa3f3c7e70dcf1f2437347f183b2147c102473d8fe21cf27f8c0c904e10a0618682809fdf13b42a14fed84fa355e2d785ab09c9093e0ea8097049d35166a28eef06b23b7a6a2c35b06ae3c1a69ccd2d02c233da699cd331a7234dc1c38d569a7334cc6a283851a713fae1ad84ed064d35161c58d339a8a350c1c88d329fd31a9c34e86649fcf1aec33f4ef7871a0e2477b477b8f921dea7f2c10b00760ff47ce87af9f2204ba37ec7c90df9079627c81d10f5e1ea43f788130e521ff40f28fe385ca18027f0c77d0dff1dc437f4fdf87220e4c6224fdd89a6135433a4fdb8996133433a4f4d8a523d327ebcf2b070e0e3c7768f3f1a993f5627a856503aa025c7d5824d1f9b001c3914fcb8ca6196c35a4fc9814209323a6c8130e993f1e14288a49f873f0c27c84f51df93f0e6f184f11bc93f0611282191b4d3efe6dd82131c113ede09083ee857f0c1c15f43af875e1dda7dac31900ce03941a9429f80523d3c14f82d69f5f02a41be4fa7904e1cf26b4cd61042635a2257c497095e06147d2c7cd0e1f206c387420783b2081a7d0c0a906fd3d360ec8f4c9f2b15e41bf837b004619c42724e9382e611123f5c599050a170a3f2c0a907011f4e33883df08bd1cbe3ea87d28df7011c7bb8028865f012c19746e5880a042409846dd89de079236dc51700b20d0a36bc0af09b2134c12b46d384261b460f186cf8106199e39283af902a1b920f3c0ff0119000e27380031d9e14046ea8eb503a200fc0f380031d9e140475a84fd1da21cac36d877b070e3b0c7e480031d9e140475a84fd1da20e5469683af195e01042fcc0ff01890ebe0018ecf0a023ad41878dd5007e13fc76984cf09963e941ab8fb48007139c0018caf1f5e37540e8822d0bf2385c1d78eb50efe1b3c39781e506b61c9436886e50fca199a1d7c5051da2000c65785f91c2e014c2888dd5045a07441d78faf1f423b0c76984e709a213340f187230d9e1cbc3ec81f31f960ae42ed8fdb05423a4a2fcc003195e37541168faf1f423b0c27385f90a0a3b442b181e30e4e1b4c3f586d71f4e162a36bc003195e37541168faf09ce17e42828ed103c61ca436b86fb0e461b3c3d486cd1f423b0c1d78ed3099e0e3c696804904b238d4050832d07e207441898bb9177a19ec7668409082e3b246bf85d902163e541c786dd02e60f527aec43f092517e60018caf1baa08b40e88faf09ce07940018caf1d6a0d6c1d78faf1f423b0c1898ed309ce1cac36d877b064e0e241f884050bf234b46bf806d008e3d7409c45f9800632bc6ea822d1f5e139c3bf86cf0bf11dfe0e8872303c917e60018caf1d7a0154287852d1d6a0d6c1d78dd5045a07443318faf1f423b0c1898ed309ce1dfc3ec8f610492271c4e283690bf2131a333c1d30a22088402981f1010615041438e568cc7199c34f86629f5f00c46ea4fa19f42133c2658faf06223ed675e83a706fd3ebe7d08003195e139c26784cb1baa08b41bf81e30e461b3c3bf8fc7074e0d6475e4fad8f6e209c3804fa589ce133c265832707fe0fe47e083809f43000c65783af1da6139c01080a91a5a00b47d08eb5061e0d6c7d783271f5a3e947664faf800632bc0548d2d005a139c3bd86db0e56375411681e29f43000c65780a91a5a00b40598e3503aa008400d83af1da6139c26784c90a0a3754768822d0aca078c39186cf0fb20e5c7668fa11d920c542ec84c70a1e3eba7d0c4cf099a10247da47379ed61dd2001c0030e6e3b442828eb51f5a3e847664fad87260e147e14fa189ce)) (q (ReplayFast.packedGroup 6 0x5c424090bc8df7029c0ed86faa24b11dc2388a8a9e370b8c78d4e938cda3a4a891c2e31e77050430f82c0903734cc40d8f3b1dc9448629b89dca23f054c21e511d88d6237a88dc66b1fd544660e48166a22f18743234f1b828243f2773cd3310363b9c1ca8f1aa22b047c08d81bca2270f8424851119e2a35441c48ef0a21f11fc240846913114436022808ea2170f6421a510988fe120446f510787660ef2882c3d90845440e79d8eeca20311fc240847912fd43fe23f8d330b12206c78d50fd8d82422e0e4908aa17701ec85d47fb8cde05d43b283008abb070c35d80bd0ff5156e2ad84c90ab93e6605e81c31f323d4c07a50fb81c207fc14050f987b210e287bc3e1083d43662d890d8a1eb06d416d50f3838a3e62878c66b0d0143be14385c0a1db059c384875ca1d743540c350e988fe122c4c650e78086022a872c7a30fa1438e23d81c921bd43860a9843aa1bf40f47e7867e9fd71af47f550dda04a0a0286dc31d0636117286cc0e5050141368268182a11f423c3d050d78886062286ac7150ed9208e0b8866d10460622370c7050dc1434e221867ea1a309447b850cf8ee21db2866c1f5050206d416c50cb87b23e6a821c0e5208543267af8776a18f01c40f4852d048d43167e7903ca187011419650c18a4a0d4285fc3c9084505a60e2812b02d2403285ec70f0311411e82383a08f871f0c3e65087a10e0c9a3fdc5890ff51ede3db87cb09611d4609f813d052a1d4436a50bb8282059a3cfc7c30f3d42e62588169a06a05a285bcd1f1a320e1468d50b58712399a859c62f0d6942c61b390af8b3a0e822f6c5ed0d6942b62a190ab9ebe1c92854c72f0961429e8538393071a397a853ce63071239d2852c57b04ad428e36690a18e463ee23fdc0c90b321fea84fc1710311411e82380f4a13b1f3c84dc78b06c142660e190771f31425e35e903ca12b05c43368300a127141c19950918f1a1f42847c7bb085942360e5807b211712c481a8166a113012419650878e5a1df2842cf530961420e3378367088942067a782d8a0ff034c1d1507d8b1e139283dc0c3018200a283cc46308c20f6424a507782e2120c0e287cd0e1e02f40c45075808e0312839c49d01a61b6282ec5890d76122c0b9866b06ce1a0482e8444a0e31c3c38d48238d02110e2218822a0df05d43378300a0db062480080f4a0d7095c130506984960982833c061040d419628f8206a0c7141419550618286059a82fc52906a141763b88820a0b704ac0c350598d5a10ea345c70b0f8d1716180824b1ee116fe2e2868b0b7d415e06c8f70a0ab03648225053831241467d2903ca09f073425c504d8e1e1c0a825c4b120931cbc3fc50478f3a1bb2822c5a71ee1410e2d88f70a0831674138502f849602dc2c08260a037140419550018de61c4a7f8cf630ef13fb63f787de9fd740f47f2c6811f9f1fbc3e6471d8ef61c727e4c7db0f953f1e02e805f03793f060d087dc8ff703d42e086f78dee1fea7dfc4f7205d3e7633587f69f331af47cac48320793d8606e827a9def169c13e4e93860220be3b787d68eff13dc3bf4279861a09e214fc30b053d20b6281859084ff076413f482b861a3fb2257c1c5095d1b4e01886d290533f047df44ad8d8212b2413c4f11f9d024e1718092904b128480d43cb89320f2a40dc38f1ded20660198fea902b0c247f84813a0164002405c2891f8d20160e88fe48fff15ac7e447f789323a4a3eac3111ec11f2601d8f9c8dbb074436e47c586363e52372c03d0dc9079e02081e68ee713bc7cc41df83a2077a126c1d504990dc61898370867b0c4419e434386220d0a160c307058107ce0e981f283df074c0f741f183a607c20f6c1d303d909c6184827084e70c24139429783ae0a5a1e9c31507a50cfe188833e86830c441a0434586220d121e7c315079d0f5e18a83d687a30c541e84445893211121d0c49d07411c663b987188edf1dcc3b7475f8ee61d7a3a0c7730e811c2e3b9870a8def1dcc37b41a18faa068238ac7d50e291e6e3ea879a8f4b1f543d247718faa1f1237ac7d50de91c263ea87088e971dc43a5472d8ee21cb2007c7c9001d1bae3e486ea8f631f243d8405b8fee016a3fac7f70fe91e8e3fb87a28f1b1fdc3c6473f8fee1cfa3dac80b0f691eee40587ba8f17202c3c547ef903620623e1c81b0f851e5e40d87968ecf206c3b347db904e1f6a36cc8270db11f0641387c08f6f209c3db479d904e1e723b2c8270ec91d5641387548fdb1fbc3ff47618fde1d823c9c8050f251d1e40287468dd32014374459f902a167a3a2c8150e891c8640987208d9b204c36647a990261ea234dc82b0d351f86417869a8fbf20a434d47dd905a1a6a3edc8250d35167e3f6859e898f1f7426347d98fb6131a390c7d9098d1c7e3f084c68e3b1f7c26341a18e3e068238cc72103411b8638e81a08db31c640d0405b8dc2016a007c6d9001d1b5636a800e8d9b1b34007503f8096105c19942fd860a0bf217fc30505fd0c0618283008857126c215442d893610b21d2c49d07490e8e24e83a287ab0c541ea503d892e12b2254c497095112ae24b84aa86630c5c1984ffd83b23ff279fc3171e7d400e0ed90029fff0c747ff4faf86363eba7dbc5f31f6d1f9618d87e4a07713d47d54f8d80c63e327d0c31b1f411b6e18886da865f0c5c1974f89862e) (q (ReplayFast.packedGroup 6 0x17ec56cc5830e410cf68d2830b061a2b6459c8b6d168a0cf400e8061054213542f4820517ba2fbc5708b651866083401991d6867b2d14185830d0406082c106850b067a2d1c5ec81e116eb1c947af8541079b16e45c5433d86160c3410584d505420454101820d230646945ba833d169a2f841e68b2496eb2d8c6098b3b079b00fc36e83fb210d0cf6185830d0416135415081150042142c2698203041a460c19e8b5516260fec01e83270eee3d7c2a085b916850cf618781d1007e1b74391872b0e4a411c7b5877b1ebe0e1c19385411722160c1bf91db0e420e7c1e6833c968b4694185830d17422e8c5a28baf007e2dd4101820d0dba083428787251ebe15042dc8b8696eb00fc0308ac3045a475a5b6cb6d17ba0aac5d04b6da34a0d545d182ab17dd2ce61858bd516c230c46178bad007e460c2f482a1055a303c1538015020e008459c8bc307f63ee439586fd025e0e540b08b09018a03fc56e4ad995b2306a5a8c0a704ad2b668ec8b51179e308401f8b5d234a0e1c5c891d315b2159455f916316da16e45ba8355041a47247dc4ad9870e2e443ec85d50bc22b625c8c03f16ba46945668bdf22c60d541068b9095b30c2c18691db041a080c10291630036134c5678381088e0e4456c51db807e4694185830d23c22b2c567835503c61cac3bd832707220e541f88ad923b62aca8f0c03f16ba4694185830d00c2082c26981e30e4a3d7c8f085b917260e441ca8b99231e2bb28f0c54123bf0d545f247d9870e00fc1878b5d03ae1f6438f874f0e5a477410686dca3bb4694185830d040608148b1804f0036134c5658acd06fe0d541cf87d496bb4694185830d0a16143c105806115952d468ec91a506160c345a38abd169a2d945b1835522c60184287820d1686082c2dc84d50a821f8c5ae838716a12d7618781d723a62cfc2b28b5d0e4147660eb91a506160c348ec820d045a080c1028b47169a2d945b1804f0036134c26a850b061e0d6c12b8b3f0aca0e1c5a8837f073e1f543a787d916bb17845ae8b54a3b346f48ec8b5896bb0c2c1868391072a2d74573840b23b7111c05483ed07020074269820aa08f00cc1ca8387208d47668ec8bce8efb00c43be51d9806230848ebc395070e1b74823c50f06b20154391872b0e4a3dac3738f5f0faa02140418541038e032c2dc85b7208d475601887230db9474e18691d18afa02cc12b4b9183c61c945c88f5f235f16e42a0477da35e1df28e7d1ad07a54736287831123a146ae5b391a52356139c28085070a0a0c3418584c9040a083410580610996006c12b84cd003a0a848e6804f18362f94186825716f62d641ac8031184e07542878311239e1b7439191d19ed61c843ea856b0aca0e7c1bf8c00a39f176c5d351cd95c22b7c5658add157a2afc56185650622143c0e885db0e42472e39181e0a39342ac2a051c58aca1c828d5d1ab2389471e10580111eb147168b38ad4a35746ac5b351af8e5a1b728d5c071234a0c2c186832f1f123d640088013002a00ac101820b041a134c26a851f04ae0a848d58c1b17ca2d645988b7b174e0c4402a81d109de025c08491aea387134c1bf51c1845a1b728dfc4d5054142b627790ad0db946f68d28be4a37700c436e51b989f2078a8dac6a506161abc8da51b7893a034c0d051b585ee184432e5179821245e27d8c39f01d23ec28d9c7230e561b3437e80bb026146ae186825716122bdc5598ae723560d6402a837f0dba0e7c8d8c7231ed61f528d7d1a903c546b63d8872aa3572c245718af715de2bec5598ae715d60c440eb810900aa028436e91a9801e1caa8d3c2a1056d4696185830d234714a4036820aa3432eec61386451835467e185830d06f60df4269801b041546762b887e4a337140419751998116465e00d80c4a32b0e9c7bd5193a10e3ee28c8c50f0679463e22387e4a31b018c1a8518b8f5e3ee28c2c50723094626185830d13be0b8c47851878bce18528c2c4151e7d460e1859181824217cc150517f8ae216428bec5011e7d41a6386818a9fb302dc834458b9fb2162a7f1c44709251f8653882e314191d063a087e085c3176c08482e1052a1d4c3a686fd0ffa3f8c09742e185be0b84815c12f20561802374c6e90e4d45ee0c08130a2f304bc7c886dca2ef0d642878055068545d601d812f1f22078a8b9c3550a1e3fba8b8c51d06a145be35286af0cc145b67dc916b8c0245a63f68728a2cf01147ac43318a020cc28b2c6a50d5e19728b1c30b061a45860308202a1df1664877515f860a19b43ed515d83b6076413e515b8d8a15442e945ed8be217b28acc66d0d014346014902521a1455e01d81dea2ab02f40e18188a2a7141c7c451519ee20a0412981f909c9453e25c869f087545362b98590a15f034c857514b872a36128a4c69f0d5a174a8a3c66703c5437e35e90dea28b1b1c330514381aa035c014416f817605bc0c4514182e219b417f513f8c6a0b6a89ec62502920b0289dc483031144e60a1861d085544de3ac8768a26b122c41151338e5a1c7a898ce8b19ce08946ff512f8452370a896cfcf0d0944ae895912d1bb2089472d512d846608b46dc512b991a32c41138c688faf1f3c3e888090fea1f5c3255129905e40f23ebc6950b791d7e25891230ebe1f5a893cf4f00520a6416b49ff9ea210ea4abc1c9012612c44ff89570f9a) (ReplayFast.packedGroup 6 0x1bc45ee82a7048a402c5d846f18c8a0a8c5d840858e4a3d7c39586e7010602142a08543050e03240e3814105c6187c07a82bf0eb21bc238ec0830fce1502215c50f0a810ebe14388f08687179c7f9414596ce0c2c18691ab028a1fc411d83af06862f3c215803f00662af2215c42b056a2d92215c4fb06160c343f8820d03c61cac3bd842a8bf70c348e98257159a15cc1c38ade885710ac185830d0fe208ec56a442ba34a17ec185830d0a3e082c00e801108560c9a2caca0105c6290a1a1c343179e0c2c18687f10476147c105801b009e004410691a516b22cc42ca816115a9165601f84fb03c61cac3738ad50b2a020407480c4875f0d0c185830d0a3e082c00d804f00221fc4106823b234a1c7456284f715722d3455e8b1306ae00cc0b0840516120ebc1934ab995722b540b08b30957313dc01f81e30e561b9c37e8acb01d2020455c8405025e04240858ac323062b3a565c4f7007e078c39586e715aa03142ca4ac5968e2b1c5c58b2309f200c40b081e30e561b9c04080e901de0314579471d8e3a2f3a3ecc5710f7f13f42e685908e3b13dc185830d0a3e082c00e801b009e00443f8820d04764694215871d018a03a456a85fb0f7b00cc3de471d89ee1c745a68b43157a2b9c019835701de1ef619383af01051c7627b803f03c61cac3bd832715aa17ee1ab8be48b2b02140408357171e03bc57b442b87e204e21b4c5cd0aa50d0e185830d0fe208e45dd433d81761b320a2d1ab028a0cf427784ed168d0cf65ea84fb16c1051660d8b6723562d6419e91a50d4a0c2c357830d028a18ec1b4865f0a0610ac1a18bc70f7e2e441ac84d3158e0184105434388564694185830d007e078c3ec87251ebe165403883430a1609241024595a34a0c2c1868b5d159614fc03085b517d6082a215c20d045608b48b18ac486d32d9c31d91a506160c3438e82f5040a142c1b48343045a2b521a1c03f06850da61868b6706160bd410284c90e3a46ac8d28bc7158e08b41ac87be8687078c3ec872515963d7c1ad8fee828b2d9c8d58b5903a20514215830f007e2ce40f187230e561c947b586e70ef63d7c5d6835b10320fc420283f917c230ac7f785410bf61c842ca8c2f00aa2c241a0834301060da4065913907421e8e3d187bc985f2d9c8d282af164930ae8d2830b061a30aa5f0d1a506160c345f08c2b8a16143c1058b2517df004400e813897c30d6c2fb8bb5a3423fba5d6c33d16b200fc59c81e30e4a3d7c8d2830b061a2d7456a80610e3a082c26484d3175a16d42c84bad8a7e1504322835517692ce601f830f03a20c2c186820d045a080c102916316722d7400d84d31586095c2ed8abf1f721c8c7b587210ad647725c8d1a5178e143c0f085910e4a16d47af853e828b2d9c8d58145179e46948ef414596ce46ac5ac833d028a0fc45c8803f23252e468d58b6717ba140c3df820d045a458c56347bf96ce46948d58bc70a1e07442c0830b061a0784391872b0e4a001c3738f5f0a8615042da86bf0b22134c2b8857304162f245b7804f00c21ffc563859900621cf4041414596ce2d643df81450fd22e1e39681e08f7f0c2c106822b045a458c17b8ac4828b051421545978a06185426d8590885746ac5e7414596ce46ac5ac833d234a00fc0f1872b0ef60c9c0a28bef08560ad4592442b8a060fec8c38be0828b2d9c8d58b59007e0cf40f1872b0ef60c9c3918f6b061e0744185830d0a1e1f642a085b517220fec5c382dd028a013c5ff41458d7e0d041a185970c3a445c40787bf0f4a10ac0ce814507420dac0074b878b6a2d9c8d5833d06160c345f68b8697232d9c8d5833d16b21f64287803f03c61cac37387231ed616045d68b310b6a0c2c1868b9100c22ffe1058bed89922fae269859097bf0c2c08a82a097232e445704bad8d7e0154584808306820d0c0e385970e7a46240a19117102b3e040b2473d850e43bc39e881497470a1c4f54ba18ae23e825c8c50306160c34159861509aa2e1e102820b00c209225bac5030c290f9e22383e696c7101481647d9807e1f640f14b0980aa02123bfcae10c8a2b1238ec23722c50cf619e91a50e3a2f1c5ea8b4717b2143c3bf8ac706b208b40188b7503c51dfe8d28bc70a1e458c11b820d17162ec42dc864503c21df6855853e8e3b0cf438e91bd18361dfc5b1803f0efa2b7c8b18237041a2f140f186450fb31c947af91728efb00fc1aa850f0bb6075c1878055045a47543be8f6b0e420c9c1a083ff07f20e7c1b48c2b18263004223919e8eff306c5ac85db06160c343bf820d045a080c10291630fb2006c269856504ae2afa38ec33d234a1c745f58b61185e2eb401f91831672303c10683f903c61cac3bd8327072a0d5c1c38b0915ba2ffc5b6c04101fe2d5605480c48e3b0c3c8d2871d169a2e8c5f681d1007e460c59c8be1041a17641fc81e30e461cac394877b0fda20643018b5d168b1614390471d86aa2d148c18b39041a1c745b18c13007e0fe459fd08703c51c7659c820d23060d54287830f06160c343bf8b550bb20fe45b6820b09a613541508021022a095c5898b3f007a07542b2871d064d2db61aa830f06160c34027801b003a01841508abd09b6206412b8775167e07548e64b3986160c341018205003a46fa3bfc03f03a20d54287830f03c61dfc39587250ef63d7c19391730a82)))) (q (q (ReplayFast.packedGroup 6 0x1bc402981570d9a026c04f907102dd278661084fb007e051415ecfb90bb6042418781d30e461cac394874d0dfa1fb437286030b0a1c8428882f905790bee17d8bce8e6313e42ed81e3052a09163a6872283df091439181e3097e12ec14a873103dd09167aa874d04890bee5ac808505f62c024a5c2b1162114561c38b0c85f70bec28a84011661145617d8b31182a101428a84fb007e252c0f18723000e05140e98b9504ca1ffc55c8fe317e9252e0a2820f04222e7c1588b88801313ec01f81450562097c7dc8b1f16762c6c39182bb0422159413280071eaa0024126451584b22dea17dc25905f62c6412c84fb007e097c7dc8b830e461ea41c3839116ee2aac5bf42bd8bb60a5414b86030c020aec15e90950cf2192c404876885f72e9c4f084fb007e0c3c0a281d305f6042428a82150a2245e40f187230e561ca43a686fd0ef61fb4098881903821bc42ed86030c021c8414b848b0d72159441146f195c21bc43bf451593c20bec28a8c310212278427d803f028a0c347dc872b0e4e097c37e877b0e8e30cc5cf82b7025e0c9c107826513f2265c2c4823d051e01ec570451589f600fc0a281d30f920be62ed81090e461cac394874d0dfa1fb414a82970dca04bc301860105760af417c81c109161ae40c4864b10121c4217dc4fb007e0c3c0a281d306060c345548b3d0bb6097c7dc8b3b16361ca4396856504ca1fb438f89e50c06145428982f905f6252c1c886790fb641a24f0caaf070e2782557caaf09f600fc5d28b2902123ee439586fd056204bc5db8161159a2af607f877e955f2abc4f0c25f175e0514185830d173a09944f082b105762f12557caaf163a2acc39187a907222cd4249843f088e2cb4553c10f154d2ace27d803f1f712abe27d803f05623ee439187a907222aac55743cd8a3a0f32557c14506160c345d58bc1057627841328b989557124c21f84471812042c5d38aa78bc20f522fdd1b70fb9175e1328b9484d70514181826b04da3f021e6c3a706950a9e26584db0c2909160f784c3052902160428b58813b3d540f84085810a13ec5e74085a3060514185808505522f3c01f83cd048a2bfc571810b07f6027458885e9054e0a845788015003a08440f1872b0dfa04bc0b0808b156502765e782a9010a0f341228ae323062bfc1fd810b154e00fc2ec85fb03c6027439587290dfa1fb409781310c0207042eb45fb828a083c5764245a30605145988245181e17ec555820f17352aae1fd810b155e00fc0f1809d0e561bf409781610efe2b722fdd183181e0fec085803f028a0c2c61885e9054e0a845e18015003a08440f1872b0dfa04bc0b0808b15b90916122863b0bf60c2c34582a10bd2309a2fdc03f23060c2c20285fb03c61ca43f686010baa1a2c15045fb807e05140e9820f042217ec3e44245854605140f4830b0d160a8426a84cd048a1dfe02091988d17005401080c483db084c0f14009801207b21e6c2a916620514345821101d22f3c01f82a903c61cac39486fd0dce1fb41e68b010efe2aaa55cc3fb18112aae0a2803f01d208440f1872b0dce0f3455e477fa306101407f8acf021617647cf812f0c02057c2ebc5f723060a4c18582e313fa28140b8842508ca0624386876505fe45042eb86028d172f3c15480850d162cc45dd9183054e00fc6138aad1812027604e81e286d313f41b4468b828a083c58d8145041e1a2c5cf82a717111a2e0a2820f007e460c7dc85fb97262aac04ec5d907fa042c18a814503a60c0c391872b0e521ea437e87ed07a60f547cf812f0c02180c30e81430cd611dc0b981c10d72192c7c3880f00a61dc40d086cd013a11121e6c05302c202021b6c2650519091611f8558810b460c1498145042a1444122803f06da0ab45ef85d5054a1b7439187290e4a3d543f68f5f0bf60f34345805306b607cc04281f0879b0514288852d079a2ed2345cacf15c21dfc1fc86008bf72bfc58885fb15e10f361aa852d028a07a412083cc8bf70fe42fcc6450c010f3607f8043011a018c5f2436d9662091401f830f028a144410a918303a61b74391872b0e521bf43bd87ed079a101440c8c090f52042c2ec8f9f025e1c841e983d50c02180c0e0814306da19ac23a87f70c8a1a2c0b343cd807e051410a86dd0e561dec187852d230607a418583cd15fe2c441fd85e910320a845598015003a0a9c120808e879b00fc0a282150dba1cac3bd830f23060f342fc91d315722afc1fd88190bf52afe5f88387182517ee185830d014e095c26d82a1003a0054296814503d217ec062808f0de20a9c12045f9861e460c1858b79170a0fec2f4881905422afc00a80210bf10f3601f8145042a1b748c18c090e561dec18781450a220c2c08583fb10320f3415080150042031455ec2ab0de303fc57043cd8baa17a4187814503a61c8c3d4872107aa15942b5843f186646746034245828a08540f08af30e461c9c39280071eaa1d1c7af8245158e2af45ec83cd028a144410a853f0de20aac5ee4abd80822ae45b78abd17160514288821504ca07c4147804f1fa12af655c8b6f028a144410a81d30b6a2e2c13281f10ffe03fc02c8bc9178e0e9c1e042458e463d5457981450a22085402981f1048a2f6455c8b6f04ca2e2a55cc30d0ae62d42122c145042a144403887251ebe09141e6853e848b14b40a281e90616) (ReplayFast.packedGroup 6 0x7442ec8045062a1f2440287230e561ca43d486fd0fda0f541e98f9f0c06180424c814302fe05f40c086b90cd61874340881d10421eec3b8842d088a0264007805715a606820f5c05903e1051e28f8ab8821b012c022810c80b70114025805b021b042c62c405b8eae1b5402d85d907e20114025802b002204346248c5703a213e404c90a109a6157c18a87a90e421b341e9842906762782086c6d50eae011408681470faa1ccc3ea84f9008a04340a3855f0bb20fc401583150f661c7c1e981eb067646cc3e441eb8022134c2148351008a330a0a3c1d103aa31d42b98c64821b011408681d118dd0436278855f0bb20c5408687210056016c26985d907e2011400883150f520f4c214835103d6051c36641eb813231b405d89f8828f0cec1c78cc0821b1c8c3e487d480b71f540a382930056012c02283f10afa15c42af85d9062a074427c805b1f72042c08687230e522aec55b8c5f1896001c39087ed1faa093c30186010b3619b435c861b0fbe1d9c17f4147808a012c3ea805b021e042c627405b87e213e4008802b008a17642b8857d1f721ca43f686010c061ae40e8855f062a1c8c39087a909a60f541e98499085219ac1a88ab1190a18840e880971faa1b34184859b028e033c0f5833b00b61a6a558cc89198e025c19d86cc955717342c884d30ade15b47e58368955314741a749f99f2640ea4f0c35118a91d5e3ab87b1808a012c62c47578daa1f5401581d10eae1ec4022818119b11ec60e887c907fa176408587b0900315c41bf47d5808a31ba3d8c7230f523d741ea475b83a21f223abcf9f1f1e1ca43e447538afa0e0239dd0ab03c51b560228cde88830124022804b0056004c283850506521404039844107fa337c009802b08820ff46a98013005611041fe86d51bf11be61198dc68dab004c01584410daa0ff479946d5802600ac22083fd1e6208b427381e30e463dac1fe84cb0a660dfc1cf8341155514ce1c78f168883366462c8cf70882132c2738d651b1e0dfc11681e30e463dac1cf8341074e362a220c38f1b3502e611691ba80e7133426584e7099200ac00a801300220c541e489e100e602e42208cfd19da33fc0e885d923821c8c7b587a90daa33d42b187210a1e33cc1a884290a6633bc7cd82a08dab0e041bf843f073e0f3c1a0842906a233ca220c4411b3514ce11685d9021e473c8dd44418996139c2648d65045a078c3918f6b08820e3c6c9837f074e0e7c1a08d8c88831104297c38f1b1d11062ec822d03c61c8c3d48f6b07020dfc21f839f07aa0f3c005842906a21f546c540b989ce317c6248c61186a176481d87230e521ea43f686030c0219ec3228c5b18a20a8c6278f5d154d01ce265802b0026004405c807318de1764085852f12960f5421f8381187a11042498c408a5f33742ec810b20761c8c39487a90fda0f54413843f09263362039c5d90216132c2738ab113f201cc11681e30e461cac3d486fd07aa3e7c21f81810702124c79584c7871e3c42039c5d90216132c27384c9062a37dc26381d700e61bf43d88f9f159a015405d800e898f132c26387ab0e9e0e3c6e5837f074e0e7c6e483418a1e0d6402a8340898f0f5421f8381071e372a039c0730df21ea4565407390021764300863d0c8a37dc301867702160c547cf812f02fa055c5638f631b9a1d4c0eb8295052e01cc2998585098d01ce39a80730a22014c0f884c704c6159412b8db480e71d2439d82c10eae1d6c3b3873f0602159404b84c7049a1b54286852f019e01cc148827093f3139c55489f9044208d41068adf159e2b7256fc4c904122b761518da4959f0b0c8954acd87a610a41a88de693f313242738aa90bb2042c56687fd10021ea437e83d3025e10a44fc816106a20d641518dd0959b139c2ec86010c8a0a8c0014acb8bb2042c563c3d5087e0e04562cdf715870e3c6f44aa982160c540e8822d1552078a55fc3591e112ac62ec810b1a1208b40f187230e561ca43d486fd0fda0f547cf8603087e11dc5584ab985860822558c4931a9902e605c8d52955f143c1ac854281733ccc66f8df9071e00ac11684e703c61cac3738723099a132405c83591e2e2aae17d8f0a81731ea4085822d03a200ac00a8011062a0f2405c80551e160d3c1a883a708523e6c1e985e105423a8205cc6cd0172020a3eac3590fa92aa639586fd025e46cc03a89f9937a2796151824893c33664798810b0bb23cbc6fa81d112961f241ea8729087e1fb441384931e51252e0e887b30e671cb43e446ff8f661bfc09746f18c6e447a17dc4cb09920e9c1a782f980360dfa15ec037006230ea098c1f1051e1d1c399409f841e078a042cf5b0e4900265e78b59010a027c15b8b0104b204c458e8009163104c612c8ba7007e05145dd82bb042204240a281ef028a175c5bd409f96b22f3c17d83f1010a027c5778ae3129613ec01f814502620af458641318bb6042427d803f028a160412d8fb915d62bb4391872b0e520be4107874d0dfa1fb48bc82970dca180c30081c10d7244d204fcb59179e0bec042825f04b213ec01f830f028a074c0db86af0562027c58e8b1916762cf42b285db1f721c8c390850b0a2e2c941c38b2901520e9c1be90f90695027e158825909f600fc18783f1028a074c1818ba7021227845c28ab118663ee4391872b0dfa04c409781c10722)) (q (ReplayFast.packedGroup 6 0x72422285fd0d1e2e4a40ac12b0315191e40a8646a2f31b04258516980420074073515182a60b6a8a3c38f19b91d5e0e086b9090643143ab513b80e2090a38bc7172079266e0a08143133544e60fa8240a25f3e940c44bdd8a6e2f7236dc6db03d544b6384880f17e144960d1845ea11f423c1d14fad828643447d68166a23f072484847f38d7e1fca88ec14d07d9446e1908d34a23336146c583551b31445e0fa90ef85de0902868c14321a132ee6f082251975438e03f8cda857f050415f50e18d8242ea868c3370c3a10b285dc1c90ebd413636184b094131b0c25443cb91f2282c5028a0713fa28240e483ca9e8b07048268164833b06741d14d459a8a3d12813c537204d42e629b9090a16f046415b50b19eee0552853ca6d17ba282a850c61f05c6192a848c6c317aa12c2841ccdb0b7233727a3c11d037934c630f81411f0934ae361908a9a533d1c6988d29070e34aa838c7450e4a0782834c6770fb5310e6738ccd071e310a82fd05f199e0e24622505f870e33221a2c5170689412666e8abf1e5d411e01880b906b20154367473b8e7610aa7c0c1671f02191a81dc70902cd40b60a982d8a04f1afc049500b807e078a04ec09d0e45401e00e808a9fc71b047f1458b8b161c9a625cc4b0e453fbe00391ca9fc7072c2588f539ea603c20f5c51703d5356e78e8d5b07123be27eac7450e4a078a7e8cf2f1a9e0e547774f1f9e3e04127e6c60f2289063e88a83ec831b337477883571e11062e0c5818f03193ef60cb81869f6b409c7da827a9f6f0d3c070827a9f573e1c03685b1167d3e7e11882171b5d3e4e17289109f2301a41044f8f9db632cc1ad8eba9bdf01140454d0f9bc6343c1c48dee9bfb187c3608c0e97d32fa46f78de3070a37f27c3c06d040d3e0e631821b18e533060348cc09ecf31bc10c8daa9ec3187c7c18b909ebb14445708f670a813d1666d8f45196d3d6e52a8a6508de29ca7abc5b107793c7e0e683bc9dfb0aac2844d938d421ab43324d8d8026006c0474d5d8c3e05047e04cff9bea086c6d54cf39efa06f2677c06100be0b6a676c6c10f0f072425847358282422a0f8cf5703e11b6e39a87870db5331e2d883c099830b241044c89875a01b41a747a1a1361e82632cc6f1bba0d5c6f34c61a12212c262bc02f18d531566fa85b91bed31460388166989f0cdc2164bb787523dec5db4c4b800e1ffa619c1b5020930c63f38082985f19147994c2ba22a0fba609c6a10d5a1972607cab90961301e1d48f7a925b24b42584bf18c3e192a5f5cddd070e37a25f4cbe91bbe0e2c6ed4be9870e0e446f5492d8f9e187c4964be180c62aa25eec6bf0c3e1fce2de864b10121fca5ecc0d904f52f563e887f50b792f2613b85b2978f2f1c6ed838f1a092f1e1ca83871a0d2f160d181af02092f0e77e8f1f071235725dbc5b31ec20dfa371c03306b6014c57086e301052ed61d48fa0976300f420285db1f7d2ebe031834e975b176c08482969757042458e4ba5850e15024fcc03713f12e7e8ae90d0973b355c8a844e1839242e214fc4e1053d17e627585f88797119c1e544458d72111202bc4e900ad2e6e279904688d711ac88d473d8b321cf25ccc1c522752e4e35e90e29723071c85d4b438a322d0a5c7c03703c52e2e01d81e2963713b458d4b89861246da236c46d22492e1606990b0970705d484144ad892e12b259dc14f16750af601f82bc90330c3c40c47ff83aa1ffa5bfd12b16f3088c1188c7296ef111c1c04af189da00fc5784b6f8c6e43825b5c5190a361ad25b3c50122cd0afe30f82be96cb029c0518f7096c340f487283a296bb1b0c2c4912d21e52d460108015020203125a6c07f05be446226bc4d7099e154a5a3c06b06992d0e2b684fd09c92cfe290834e967b019c0de4b3b83f60b6259cc22f046a44ba1d2c0d30b3a0e9259ac2f105ea0812596d14701012ca625280db03792c9623e8d96964716a42724b1f8162113c1c047c38c22198a2e2c16b035e17121e5c3cb0f8612aa0c4c1c503112c762ed82948f6f1b040e487b722712c6e1aa90329633179c1f74b1383022c4601d8f9303c51cce399897c8f9307443e48fcd0ffd2bce7c88af2961b0ff43004b0982120a5257fc03d064e1dd43a68109052a448c8034af7a2d2078a579c03b025d2bc611581e295df08dc7fe46e39eaa1b8a576c03f167d2bae2828f8895cf075427491c4954311a4550413184ca04c2369c0530da52b8e01b877295c31444029822103e12b7e1aa832695bb1c040b346e18dc2058a569c4a3094a2dac8138be8959f010c11b8acd80c2023a2e0d0490b812b2e2778faa958f08ac36e4ab9a01e192a55bc4a3094a1dc23bccfbd0ef12ac6282903e93c3136c1f740d1893e128424840cd819a0344366492d9012192a495c2d705b20a6c0ddc1fd09c9043608681bb1252120c49541bb88da11dc49641ab837606ac28291671f1204124bfd0490b8525ee00884c91eb1207608b83ee8fab0c747db47b18ae20dea3b8c06306991d5e35e86848e6725fc235897a8dab429c85b45df8bbe19b414b462183b209022cdc06d20bd111624b847b0bfa12b48078646821b236488e88da80b71b143324057846646ba007c7d500b61b543ab810d001e17641f88045002640ec39187a907aa10fc1c0838f1991003e015810d0daa13e43ab83f10f62) (q (ReplayFast.packedGroup 6 0x16548eb803103a2077c2dd8722879706fc06080c306720ef41d683cb0d5a10ec4ff815109a2478c69943cb867206fc1de83a9075a03a41e584d68b2b420c8f08c5489af135c177820d0b26096415882af054616546998243009e07a43af908323ae315450b862502ba47846fe475f94e2244453581c90d821d7c5064625a106475c62a8a1700ee455c0e88723157e16ee7898e3f1d520c4c05081090d9916562c9852d23c640e4273859512b637f40e089048b2b31940f087270e8e0a440c685bb247e1bac3128595084e42fc8028a568dd707140e488d28b2b303c52f861d140d135e124800323c50f2e19c81bf077a0eb408080c1018602dc074820d0d661ab416e8249047e14b48f1903909ae48c40ec81e909ce13341e49207003a01a4594816b05ba0a8415b8125079612be2ca8904879731940c681e10e4e1d1c14885bb247e48541e584af038a2e644ab91088797234c049894e87932cec89341bf867203a410686b30b261ab45e28c3304c248dc594824b076e0eb41d481bf246610ec04a801b1a66478c917923109ce0f2c16e823f240e0ae416b829305523cf491282910792256c8888589247e0bf451643c99e7a48941488c65031a07843948761247e0ba417383c90dd6108c24a42e785ce1edc8e58a6087970984919801b1a66478c2739231245e14b410686a90b26000c17782af1e7a48946fe818d0c4a118421390bf1eb648fc87f8a5f079542fe7768cd921530d5c7824625892a42fc3124dfd948228045218a5f8d7e187c5f887f3101e42a491f46259bfa0a440c6923f0b76125c258923d0f96297c5078a270c4a29d291fc58914dd48f63db8c0f0c3e281a6fec90f122637f447c523b9c5609947204abf8b722afa91cc495092210242315237a442487a91ace3d04ca389a8afc49b22bd48ce2bb8256a45b48b47ac523189fe478a917c50123c548b6009906aa453413c1de521794d6072448852138a420d2a619c1a51865484606b814f00dd47e62649216a37f007c00d801103f63d3c0374d33848609241779206942f244c48288f917ba162448a4a159222259c6998a17142934ce0a08f4502562952375d0ff1a662fa40f0872b0e4e1bac3a380bf0522462617e91cb145143fe53890ff14e9423e6f38c6f06b237d219cc3bb2452030406185a30b4a16d4074820d0b261ab42e582490486462416e81d903d227fc1778339211e484c8df86c1039212c485d87cf0f96281c3dd879d242146fe48988f1120e234c48586c123f1284e0a1814114250a7e59d829e93ff46fc4ff47498a22387a19cc29106721b9c3a4522b921e07044b252298b96168413082432452092219cca3b120a28dc5218339147d48a61779207244f006c12b52258e8a1c940f18ac5958a34224c8c5e91321488e0ed8260a43f16cc90c921ea44315dc130521f8a46090a90ec4fd23c5486e5358a3f0a6e429a90cc6b30d521ac43508b6b23c6485e26585b2a42b29c453a8a6d12d21b0c23f84aea11f27bc52d8a4901a6423a903c6b30d521ac435092069e1b15d41bf4ef59e1a0d5c77a508f947e29248478a0aa42727cc5218a5f149a46cc507521194020674501520f814a028c0de520d80961044199520b8022004c073442d80ce0d3a0cec61d066e067421652098a7a26d2903cffb041547e60e291f887470cdc1d18c4e9323431c2114955932225548d5898c8c8f0b8c323513b8a5a44ea902c12b09121af40b250519e9645625ccc48320a22e62901c2e317b9480629b8fd0a02b017c0aa4a17a3d2285a323c6b9038204ac2fe8646905f14dc79742fd838a05c4826882f05f93d5e2d38f56a01b40340cb812b20293c6e1718f1a957345e430e8ab8a3ff1ab459d8fbb02a62cfc863843ca3fb148464451f9866e47e425851fb8a32155a8fcd0e520fd47de00f834ea3eb076411f43e387c617d28f9c22518f947c626a84db0b65191e0a0861f0c8d403e16b82d5029e081a78dc1c922f2403c3608f1aa3df0f6c21c515f8c3a457a8f6c2f523d718448a251e982560c846c24fbd83b2077416a4649a01e19220b2c1c1207a1f3c3e687050e1e3ef40b251e78a3215528f2d14102e243aa8f1c5190aa5478601886cf0171477e3088660964716b459151dd88fa04ac81ac4ab206a058a8edcd851b160d5c62c51d985ea18248a251d79b3616e46cc51d59da23ad41ca8d2ca39f1aa435683db0c1617d28e6c0470271472e82687cd0fde1b0c2c4847f2122191434251c585360b528e0c439086a05441a751bf863a0c6421a50c783ba0c742f984e48c4b18948af4f1ba1763c6c8638bf0a06f0a6c16b500d839204ac81b900ca37b3b3c1138dd4a29713d40f14cff83b607645ec46898d1233fa19cc1c922f21f3c3dd87050c3a050c21690fd02ca0ce401780828d13089c1078e288c9b366c8a58cf68c931934344864896ff2dfc117912aa35f46bc4fa44a98d7a11fc254512fa25e12aa8ddc3971a69447621d911d08692e165c1879f8f3e2e128dbc463035a10f25a6c141169946ce069908f8292423a221c443030d46be4f985fd13d543168629158a11f0cdc312908e87471e8c1d151ab828246728d2c227041e32028cfc143233b1af48454b618d7a07245b0519985de000a8c9c10b162146266448baf0485461e1128df497271d14392468f846608641128dae888b) (ReplayFast.packedGroup 6 0x17242e58197027624c40a982910e961d143f4872512aa459c5078a5b147e29247e88535066e07846f34a0f841a07248bc87cf0e0a058c8ab8df51bee379c6ee84e906aa10aa4aac20d09ce07846fa8de70c8a10ac1aa8df90a0e3772498c1bf019e06442e480ff1262459c17791d4832f040c07e86b30d6206f40cb882e926346640c84903837e033c0c88903010e169459f85a10b4603fc2e4895522ce24c45078a7b150a2a5c19b8f091a7a0e5476f4a0f837e033c16e89690206172c3568fbd00e243bc417824b154648cc09d82cd004a40440e491dd141e43cc53a4a0f8f9e1f2c382876502c6049415b860b151a42545174955837e040c06785cb0b9203fc0c8890305ba021c2d28b3f00e21aa441782411ef62a8c0cb813b0296054c1668a0f12aa29ec5428a97154248e419b8f04941f072416e89550a0e48e415b8461024a29dc81a4955899a14243098ff3092a118c53b8ee692630bbc8ff49038b9216948cc9167105e3dec177859491bb05c4897482f81fe172413041918322243c0df80cf0322244c07f85c90dd61b0425887cb0eca098412588fd11a6425448a4191819e17240c842e79aca00dc67b4191837e021c90380cf05ce06fc067819100e2169407f81030b260984551813b21fa28d43b5c6b914dd1d5e01b914a87973af476783551d6906460df8087240e033c0c882e785ba172c1204191820603fc2d2807104c22554551813b0382059c1e58700819f1d5c0c880cf0b02164c48789130dd61b043b588dd12060b9c498476ba17224123abc0cf076e11ae8fc82fd8ada16420c8c0cf0ada06441db82fc8797283c4f98a27149a0c1c0b8907285fb47e42c8419185fa06440678dfd0b02259c5398a6b242e0b9c51242fd832229c2173c483218906460df82e7019e48742b68089010e097c0c882fd0796090490380db0c421afc2b685810b261ab41d48591099e449c12d80b5035a3d6c149846b147e29bc4b28a230a6e45042de87f50ed511ae37590b9223e256c52286450ead0f2e06781910ada000c2c84191837e0b9c06782ef00e2164c2c082dd18c206440a08a010a6e42e485342e7837e021c0678a6d0dd648742b6807105ce0f2c17e82411eb6481c14c8103037e21f4067856d0d662ca42c884cf1e9205e423543cb85ba0bbc6958141141d0b9e361921d0ada04ec826908b0f9e0b74382824102c60f2c16681250b22140c15b40cf85ce401406783b7039a164c130882f05de2a8c09d8a71122227c4512896714e6292c5068309038205c435c8a16925b24b476d4aa38d661ac49198197203124b669783951d7120be130857705f90b9e06781cd200a06fc03886b30d62164c130824b0aee48cc0cb80d5037a04ec1db921923f20bf48b382dd05de0b9c489920112090b9e173882f1546256a417c1c102ce1c043b28fd10a6e286c84a8a4485cf25a40e081670e021d9453a9095144d065e0579232819f40140df8261246603540578197019e0b9c4ab86b30d62164c08181bd02a637f453589f1242e28945398a5d092e12c4184866d0c3a3f22173c1bf200a033c0cb8261246602bc06a89111bfa01c435986b1020606f409d908b14d5033e49682dd037e065c8028261246602bc06a809523a2092c03880e9041a1acc3588593020606f409d8c0f157e09040f483cb02a631540678a3f247e20ba067c1d105c61bac82687cf0f961c147d381630076455c39187290e4e1d843a382e705160c540858273019e1b3255fc1bf0a5a08ec5b38abe981f243c37591cb12292afe16e85930d5a2afc16a8293181e48fc8884c0f8dd642448c48c0e946b43f44b289ef14de288c5058a4903820c240b88a178cda187c24e85fa925b065c8028261246602bc06a81bf00e21acc3588593020606f409d8a35125a0bbc50b492d8d7e3184487890511f21bac29b892c98c343f491f921a946b06fc8f1823d0005065e0cb8a7085fb48642d985230481065e0df8a6d00e24014130824b032e0b743758969246602bc06a802524460bf21b0cc6106c10bf60df8a6d0d86244c03886b30d62040c1de84b1037a1f3c09d870523ba058c52b812505fa09041e582cd056e184c3058b2285fb164c2969231223e0adc14982fd0b1228d20cbca6d0dd6244c53886c31a5629d451381971d2612c253bca77154142ee01f803b1b09401607f81be9eb71ab416b920704812f760ee811d1e912a8e4b3894f181e2f72550d0e9154529de8748aa08ebf045c09c41bf837e17242b6875f076e487a3afc1bf1eb6172490e8c330ada1ab490f824904860eb40f4843b14ee0bbc3af4f5b84be06fa53bc2dd0b2214146a28a3f120a1b0c375904d05de1f3c5008759217644f453b4ea98a420d4a235ca6d08d6244a6c4c3891b1111ae0e48a7514ce16242354a5f94be118a70fc5891fd52afe1718a0b157e447a6fec6c114d5303e2c4896a957f16245084a5f88c20f8424a4a2d81ae01ba50bced10b723b3a50ac0550da300c436849578fc22442367c0310d9e077a3dbc589247518966648cdd0b770e1c65b45959d863b4426bc3871d690f2e0349206867301540298e1e837f0ce4074820d0d661ac435081bf016e030407d810107960edc827921923f23c3490f8d33048609247c484d30aee013c00e8069191207ec16e81bd055e0a8c0b5817b091a351450a908318aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3e34790e897ab1b0c5ea903c9793148c5e4517980fe2442716d1311907326c1168dc498d331a47168dff0426339a634cc6918ea08546414c69845a31a2843c521075a16ca7c1c1c5126936c672d8e4f06b63232497c53d0a7624ba6d2c4f90da5320635986b1222a3fca371c2650dc51a3e34791a51f05199e33381de98f32acc27d803f210d31a66d882211bfd318e6d28c7918e6318c10f8c6898f331e41158211190131e663c8cb09b4b36946d7c235043a08a46d74da5a2f236941108dd8a2f308b41098e18a2bf13cc2768dfe9df313bc27a84fb1df144f629182069b7b0e1c6de4c79842a31e2371c2210dc532862ec85db194144ee2ed8602a25f398474184051ae544b664c822b18cd44a62ec8602a213325470582131b7d43fe7368e6106ae325287ece6d192a0d6473f50e9992a39fc1108e0aa1cb1204862c1c5225d41ce1519072a17f146485cc4fd0aad429e14288f0a12329ac14289eea0e70b6c17b5069992a36fc1168e7ea0b732bc6ea82131c2d414670b8ecf044232ba81ac4f509d237d280ccd6502c23752802cd8502c23ad27dfc03d080a3efa800c6e903bd314e01d8c529fef13cc7e14e719cce39c41ab8c9a9f9339b473083551cfd25fe361897e91bb071446e4fc1a1ca42ba501c2e3140528ae0b9817114553e56375922a9eb71ab429091c12425063e35986b1031d3d4e68e8e61071239ca7a1d12314153b9e08487309d2739f473083851ce534ce72b8e7f0c8a3a0a697c11502712c960958b248b8317042554d158ebe17d2495c2ef1f7a24aa0ddc2ef1f7a054c816903703753226154804c98c3094406082608243048421144438cda05c4221868098a309dc11f4c0f8f2e1f325f8d0f90921297e0bb8a5e97470f7c24a4abf86ae34d2507c57507520dea0c8c1cb03211d560e290950e03120c35e91288a6714cc6a94191817a120482940cf8eaa033c38085a10b9617240c882611f46095a498c0bd14f5248e8e882608eab033c1d789230eaa0bbc50787f312622afc5124b3b8912416a55fc0cf11ea071c35c89f1157e2cea5c8c6b91f29283e17781c7019e23d42c986bf050e1fcc49889e3141e2e8c244812b1721283e06788f50d7e071c177828713c6164c507848b172305c48f2818705261c347dd915f11ed283e4f180cf1e861c040928a0f157f1db4245871502e24552491c0cf075e1d5445e80cf1172033c44980cf05de22a455088f5124605c44528abf16761db438a880f030d2cee0b8866d060a164c3569141212a0a4c1338fbb05ae23dc09d849b0c3a3f0255fc0cf0e0223d449188a91e86049409588b1141e1d9440b8abf04c216044079158957f033c47a892304962cea507c6ad05de3ef48a090950526092c16a82b704c207f4309860b0ada139246bc58922b11d5655f80cf11ea0ebc49388d70fe624c451289f102e21d543868a0e91af071c35f89310fe602f446b47558eaa1d94891826521292cee2c488931152203c594d05121292afe06788bd075e2a8447a8923124e1c0445c889311522afc13080cf11ea248c171921d115a14dc3f04abf82820b8c125857704ae425400d8769240e1c14404816722762fc2493c927114d2ae62398b84901f122c44947e18282024c5f881e9101e1f841214aa397462952550c1c111251c06067870107461dfc6994a97839645e2546c249048201844f6467d8fde19f253dcf53207928d680080f0945f1b0455c4927924e2832498c96712070a1c4a448d7850e235c89a89e28fe729cc14389f48e03172c38047e18e123142380c7010a5a02dc06786ad11ea0ebc90e89310fe6071c03d87e1167627b44818a7313e2032407886ef0e1e259c5128a1782e2283e24591549207337446bc287122d1f863f087f312060a1c46b49318a32154c90e922f019e1c043568931167627b411f88b9117a16245078c8916dd283e4568351031924c647a83af1262000a3f0c2e3124e1f821a2c05906891b6e13286da93db0104045495591762234498c2e3114d249e14389de924b0e8c1a749238d7e22e21a4c34900dd235e53988d71419240e48189f092370d5c785490184ca1f22380c5cb0e01235e5c886b922591c0690e87008fe7235c520470192020b7429682ef0fe60c2414380cf11ea0bbc506861f075e08f416e859324622904539807b17221ae456b8cdd19be41a438047f3819e23d44f8859313be187c3f989178b1227d2481c6bf13ce3d844ef4901819e0ebc29680cf115a23d416e82ef114a22e435f8893114e22f48138bf104ca201c3b29095115123fe2e3921c91ef23dc45948f391e622da47bc9ed050e2972479c8f314d523d645d8ff714e10ebe48883af111923ce14389ee91af0a1c4f3482f822e1072011c017004603123a5cd1104ca345229acd3d06b2353a1d1c011232d06fe52089e7050e22b20c8cd3304c2006c91940cf819e0eec0c841978d521ab48db4191837e033c0c885350e9616942c981970276054c417891b11ee248c49380d30c3a0e8a417c1970276169424b86c10dd612c43e5882f11e6235448b830901a61b640b888fe905f1bac36084b10f961e743b28fa70f9e1eec0cb81530b9616942c990ef105e07a412588d7033a23d4139c0d304e5235e49288d7212a24023a5c9130a6b240c0df80cf0322021c2d28b3f0b6a01c4074820d01fe) (ReplayFast.packedGroup 6 0xfc0db81b9035206c41858b3108460a8c5dd880525e245b22ebc26515c100362eb80b7063e003400445d7872a2c021e6c25916020c348e8838f17e9003600682b5184d003618686e316b200fc1e6840516620fe46049183174e13cc0a285651f721c8c003874d0f7a2c7400685d704991ef60a281b7037206a40d882bb055e2eea1e6c30d079a1b8e5bd91d1070e2fd21e6c4f3028a06dc357930d261610e41ca838716022fd402380a9018a03a407f8ad5172a014c10c87bd0dc60d5c60d83cd17c94c361ca831f00114c2e08b8395070e0e445808bf5182a111c206918f09b60fb2859c4170dbd128e25190b2a61313542668558a60f0ee47bd53058bda0a82981c4cd0b214c060da8436a057109c5bb842291ff1764085902a8327105484940f9847623fc14040f381e6064c07c52ff860e050438c4f65870e3d9246bc6bb11ad4bf63168664852b043c14a4245821e091414a52fb89de078297cc57107014bde2a4854f09c942c685881bca5eb1a9c21e52f389b213442a952f185c628142fe8a10a5df137491146e9806e3ee437480bea5db13b427b8f30a5d73ad476483fb1afd137626f84d10b21133e26e84cf0b214ba62648350a5cf134c2658552a5cb2dbc7078f86a5c70c3436485a70d693d1e185814b1e8e4b8631682d6a5bf0a6416952dda022174a96dc3a717c14b661d3837ea5af366c77883fb1e4946ce2ce91b283ab075404b86cca5ab03bc38e52d384ca12ea57bc4f915ee44a2968c10b07fa4b3e2ec83d4a59b14148bf44c18092031225dc09703e3130425e84bb03e20932260c1e3013a1c8c2608007049942ae277822d017242ac557409d813a078a965ce0f01ca479286fc483038a437a964c62b08694b1e306860709c94b1618685af0d69414e0e29052a5870aac7dd529f8a3a0d2a0bcc415256d05de0bc8176a1af010494f467fa1ae19fa960c23b0ab54afe29b8c1ca57b4abc272837308c11ebe8ab803b02121eba34bc53d0d2d4aee28e918ca1a712248698b3aa57313fc30a52b78a0e0caa953c31b0a064a9a0bbc17700514ad69548c16a5672f441fc83ff1816111c60b4f6185c63d82958c1af08c54abe338867309c91a5e03f8696a55b012c199469785ca1a5a7f8c4f71fe13e1605883808d2f1a5c0ca819f0d1a3e12955c51b0c5e13925aac04916a94a4e9498c0aa553100c59952a78ae21392949c3cf0f664a4c5ad456b893a1264050856b06e14a9613191a2a5471b1c93152a187fe305a7ffc40d1ffd3fc61fc83271fe20f3e24c849b0bb20f3a94fc0a90051464624e849b23214a767f89298a5370fc419652998932126c08583d0a52f018c04742958bc20a5204fc4fb013d4a561d391e4a5271cb405c52918d8640f2947c30b0c5a1ad283ec58d20f91d4e0598752a51b0ee406c8f7f23cb01b48f2528b8a9615142724f419e82082a944cd351a7a0d546a751e58a520d3a344c68923c94a1e319843aa50b134c2658558a19f19bc0ba8b83219e0c02941c171212a43548aa516d89f245b2875c17121d64252679ccf31efd4a060708208a4ff006c06e82091efd49f67bd927506fd49ee2f785eb0d6949e631786b50bde10f293bc5051eb149d606e8f70a4e71024831527195521474216806d1efd3f567ea828ca4df147c1044f4b8cda42547a5867ea4db17942f186b4a08308e48094bbf81a641025ddcbbf177606f2935c4fd0aa549a6314862709c9499e17a8248a4cb3b2476983f91d69498e315865ca097412c3f55261886201ac1a8525f8c5610ea92ec4d309b60fb400e834ea457325473f835b1cc1370e92b89b495472a8c4584da3a456370c115821f1b45484e1a5921324b7149435a524fa49e156a92cc51f047d246e779891b19bd495e4c98287113549562cd82810b62484a929c6c7097138668ae8029204a01841404b19841e088c70c408d802e007c046474189920cca20fc4271632107a138c49d061216743a08270a4a31ab416c524f847e147c2a9524d89aa154a8fbc4d923ed492e26a842c9af735ec7318e89080a35d2915ce5b245636e2924c0630119491e731835b192d49167318e7b07f635d2921c04b065949062bc837a9923325c1c58c90a47f1aa434e85d28ccf1a74353865c826713ec1fd810b22e904b60778667010100160998005025948f628e8556a35346a40ef471d80aa16e427482330a1e0d6438e4f0b9e620d6478552398a0a164291bc6c30d7a29ca848d091136547be2028c78a2bf14ec2df455d850e15725e4c577179141fe27d915e9fef16047fb476b8d821daa550c1c7154140de31791ee9bfb1afc6fe502d8c6240da15fc2e3057d3eae2ce907e9f0f18dc8164e0f8a523e1a5dac57517692aae27e8aaa8ea305043a8497f92fe41326e1ce0f0422370a291c5231f5542fe1d68b3e8b8f171c85f522b842a381a912ce5d1c9e0e5468b521f9dda35341c48f10a43b005400e808ea43714642808556a42f112c0bd52158aea0dea900c0af023a05ea8ffc017003e023a8f2cdbf1cfe08547054d2b9a5626d28f1c9a914820a144f351e18a0a459a89ec0612279472e0d6845ea36f02c422a817a9af746dc6bd83ff1ae146de20184011cd1268e0b981711345469606c8104a3333b3c10d8e16a32f148c1024a078286281a8c4ca0b05be243a874ca0d05be24422e0c6c30b81)) (q (ReplayFast.packedGroup 6 0x3a842584085974e021471c8ea5066a238c09f81f321220d7e363866483e707244da904d132626ac3e5879d074904fe5d38ea511c6478c0388335076e42440e489b5209a1f3c3c5835f0f8626b2042c13f010a04fc07f8d40827f018c1d3834f09a63402042cba71e26344c16e8ea51c1e018c038910d1d523a9c36388e3212238846958511028204fc6f481f3010a2b8a754cbcf04b60e546004ea79b1a38e403190bf156e429435a4e398a4a18ac8c64d139c1e264c71082651c712c6658c8f9f233134066c6837e974f383c3444b95889219d210dc21b174e0e24680820f1729340668982271a013a961dc83bb1d492fee1c9838917f53a965f08e0f066a1a245b0447988fe11e44e84b61932626ac4dc88e31366034c2ce847f16c10d7e190835e9d431f2c3ce89931f5626aa74fc8e305ba34ac74dc14105e2266274cc56d0ade1ad2711c8e3051222324e7cd5709ca15cc7b8494393aa273c4758b25128538762b6857320ad385630785089bdb09dc1304de3a1b23c347bd827c9b9b0f740a688029b97179c1f64dc99df241fc6f184e91bc136a66fa86451bf130be6178f2e9b4f37545768eb49a9326dc53882891175343686c8f7a984f0a244d640dd861a037405881bc98430f742114c1b9b3610147994c159a920fe46a943538a4a18ac1a94c0993d60a1452a4bf593d60a0c4584be5892a1244223842297bf444c24a4bbb94be124210dcbbb1b4e086c6f04bbb844e083c70e4ba7974e089c1078e22974f37b410d8da896c713dc5b146e389b61b8a5cac21b1a192e1e40589f1050622e25bdc0db01aa0dfa5acce1704ca38d214bc5db052d2c7618c81d90a522c747a64b19844e2c62598c5a7019d2c7681684e495db13ec5764b018462088c6fa4ad58b4a3aa2556c6c70c5619924fcc0d90501110619684410655200e31584388f7b4274826477b8a761b0c825475f8a6e482237fc63722a11b8e129882a8607102c181466b837a040c0484643805a4b5231ec579089a0e02300c54b24d117a63a9904306f902b605683ab06f915a626a84cd0aa511de2269240882f08243f880651ee101ce1ca8e95072e01cc6be9243082e3a9a19ec41724850bee17d83a71eb2004400991c3069d01ce1c78477002601cc7ac8e9d05f63a5a039cdcd0ad201cc2f48409062211dc00983f103a21d6c39187290f521fb431e86430216176419e860106760f4a321c7811d4918f6188850f1d46180627885d9168a44a22b4c0730bd21054756447780e60e5c2b48ea30c0211dc02a807307e20e5c7538dcd082a0cf475644779d2e11dc1cb838f00e619ac300863d0c8519ae26584d30cd63d64008834f074e3a72335ce99082a3a6a321c4cb09a63d646e580110c7f0e9c1a7460188ee132c300447788ee01cc2f484091d4511de1cb84771d4d18068b38ca28acf1bfc967447780e60fc420a84771eb2003c2b3838f0c0218f475092d91d3518f603983f1071e0cf40298e151d3a4a5474b46019b964b646e4456780aa159c75644778a0e3ab4039839708ee3a8c2b4c4091d4d11de18b80730652134423b8029009e0fc42b3cdcd067b042c18a803503a21d6c4fc833d0e4511de039850707e20e3c1cb84771d3a041c1c0843f1b9a3ab43ad87230f524b3c751447788120f841c08e9e80e701cc1b4c015065901ce2b4847706d201c40928581016e406c19592b7065a01cc751447788ee0e3c1cb85668bd30e5c753456988ee0e3c1cb85671d460ff495b8eac8acf3a741528ea688ef133419543cd873e0d021b4d0c319450c0e2f382a5888e0fb2135c013008241aa0f7c22d208d05ce0b989b882ff3ca42dc8f2a82e70a2445e415f970e200a006c1b102fe2e9c8c186ab001a117c60a81a90d4a12e46048145036e06e418586af05560aa41518b59184e2cc42108bbb0cc213e401d83f50216084457b9175162211dc24192f1153900360bf8ba7230630245568145036e06e40d481b106160c340068c270bb20aa41518b5916622eec27c803b07fa042c10881e315ee45d4588872902b2057c0f287ed07aa180433581730c8618fc17189df04d62e52006c17f174e00345e7830b0bd20a8400a819282ff2d640a281a9036206dc0dc817f055e2eec10882bb056a309c27c800d179e012c0f087230e9a2c740878c0903a710443af417f82fe2c045988b59007600345e7814503de011456a80530426074c0a2825b16f64b4c5ca41ef801a2f3c93b817f03a730841e6826082ff2d64598803b001a2f3c0a2825900922dec12f8b951842083c132914b0aca1c8c0038f550ffe09340f58bf5012a3dcc5f2400d96b20034610803f02fe0a945d382b51662042412d8b7b028a06dc0dc81a903622e54107826503de0aec1588bba82ff2d641b482a5174e309c01f84fb001a30840a281b7037206a40d8825b16f63ee4391874d02fe101459882af17760aec1088b1d172a002c969417f801a308427d8c27054a2e9c01f825b16f63ee4395877b0e521fb437e8723012e176c187814503a62ab4181916d0712180c5fa86b90ae21efc60d91a10a2217e440c863d055e1c8459885670ad20424372812f0fba05fc3a8903a86d30034610825f16010a968c18c090556309c2ec83f9007e003461086a50d5e1b8c5ef82a509aa19848b6836923411b8e8c18c090556309c2ec83f9063e) (q (ReplayFast.packedGroup 6 0x3f5a7bcc0191ef13d3e00c8f4e9ea300647a84f4980323d22014c0190051139600c84e48bd33dec2f4921524e93dce2f7844907dd3dbe01d918a9ecf00ec77ec5db22d917762ee87509df307740ec82f1106906ce0d881b2932313344c8455d838a15721b3c47306cd1d763ae88428ef707243bd409f807e027a405c80b24ad0a7e271829e9dd304741504ee3893e4b8a770c14b25bd3b0600c826310a640923f0c2e30fc135761838d5c8e2f071438b499189aa2642758c1c123b91d460eb87509677070459d429f8c620a7a754c6c120192d7623f8b5c972307045c84ea78c4e476243bd0431f69217626884d90aad1d76429828510ed09b642e8171107105d630f8141061212640ba81a11aba1d7413682c09b5708746d54ea58a72170a67fc3ef0841214e429868599fe07640ed8ef700464bba15fc2bf226e4502341c6850d0e1a0a380c1c10e02450266bcd0d17b1329e28f823b1ff932860549074953f17242e7926c909f213c2c4885088fb328465385e119ad11c6238848908fa2a7a74fc1c5038622da498c1c5090224c26e1cb871b85346e68d8e5f072a39da613ca55184e22c274dc1611929388e71189109ceb13f42c84da38032181c3068b9c9a8f13dc1934d4186b23ac2655ccab06aa32c2691c35706b63b02662c5cd1a89305601f916c978717641fc916c973318b416c4a7b8db21c340c148859d0e3d9473a487b9786351c774838f1a7517ee24e85fa90eb32e4662835519c121c62d285d290df2cc42e9486d8a761faa2fdc59d0bf519f633e87cc90cf108c2494865877a0f1c430c0db0765216619b8faa80e701cc691436786ce3e720d9c1b30d69215660a8d34907713ec80548358c5a0b52418cfd31c2d0f5e24d849907ad207e0e880370132428a2b1c1d109ea158c8998fb8899f44442678ee5071e34d22e2d21f0b8a3b941c68d34899f0e1c26747a58712353a25dc03709751e6628b809c8e2737a41c48d088b8b0e141c98d408abb1af45cc44cf872a3502234c357070e3bfa21ed0c908550c767b3820f23e50c6e73083871ce50c66353869d0cc10c5e05e8d1c832f408c7798d9d07f63c9a09fc1f5047d03c658c8da2804b11a45c24019910a20ec00c84cf004a03c41dd883081e3009400c84cf076a219c430813f10aa034c2c0848b038602f4754870d0e261e7437987991f5603c4752839c804b0064267848b10ea0c5c35e81c507723a6c41880c7017a29ec432807b1069006600c8197062e00941dc887a862f21d40e286bd091604fc42a8867207a1f2c3e6879d0e1e1fbc8578861213e0e3c8ac4197803221d40e286bd091620c481e87cd0e1e3aa44304025803221d40e286bd0916162494887cd0fde45644304019832e21ec1da8867004a0c5c00c831b077620c40628865017a206c2e2836710e2123488d886c832f04fc42a855d1062065c1db8866832f04fc42a85890b321aec245831710c2235c410881f0f4a1fd47d585bd10ca0d54778413f862e0c6418d831d1d3e10f4433883b110a3a9c43d86bb10c219b4267848b0b1241745948871027e092c43a885920ae2194246819710da21bc19083371dc53a9e21e883b077621d482a824b110a1d544304ea1859608226a1c0b7213d216618d831d21b6116c0d786a91ee12116336813e887b10f42d38ea6887b10f443045c58636350221ec885087a20c474f8867004a006418d866d107603140e180bd09163aa46a1870d06ce1d942e290db10e110f64188885087a071c41a443d88ca0c1474f88670196127418c831b063a19b441d80bd02e24a0c754824b0e1a1c4c3b287c10db21bcc5c1813b01e221c42e2827d08c61a9c21e886f029221640fa8ea110893aa605e909e9d4f3a7c1e04ea586ae2192750c07d10c93a7e2d88319063603941d94e9b86320c6c2d283b29a573c8477683f91e59344e1908eec9a1f0d647704bf181ca3dba5e3c4c909aa151496e45c18b121702335cbc71a1d02163358bf101093406172891497e34a340484ab788ae05ea335c0910cd602145f09043049614b40388335076e3e5455b8bf10f7a2c7658e8a4497e3410c1258a3f12ca29bc511909521361da258ec95b0eaa286a55bcf9514d629cc4b386bd090640f43e58765212a2892335c085061a2adc03183190122023c6c6921d23fe03640229255167e479429485231e9a410c1db8c0102a62c74178825b05621b2c28486b5255e05ec3354b1d810a024406c925500c62cfc7a6815323ca410c04780451f76094c58e825b1df92e9e00a801302f52cfe86c8b3f05012d865f884948ebf183c3314085810a02421d2c3a710010d8693d83ec810b2e9c2538335074a2d841dc8ba7010a0e944db88e323c601c419a86c103921d7c1b04c018a4a18dc8c64ba7810a01c419a8ba7074a34044d983bb136e478c4d58c01136934061db89b2980314dc3d04ba7874a264a3d0c7a11f550e965d3808500c61474942901707492b8e83c8490810b0214752923d09fa132c03183a584d6023a0f9c3950712300209fc483038a3faa042c13f010a2e9c71c8ea501fe018c55b807103e6023c886804315c609841d28e990b223e341db8e9f21212b8e031808f0086443475383a580120e245e741f39d4a01c447186c721221adc16e8e9b211504fe5d38e391d4a0cd4471813f0cca1adc36390910392) (ReplayFast.packedGroup 6 0x28e2958c0112561128e251863309c924c60cc8930a64f10146a94d15856a3452967d2cf14e914d629a8c3e8867282c2198a6c9e7728045218f3b12094c962fa8bdb07b60552991cc25084134fe69f8d3b06ae311a990c17120a534e669c8c3e87c740ec1f1531f984a36265ed8ff299fb36246c84cf599e233f41c38cf4a63b1f0c24a4ecb880a100c7764d818a420d3a31acd811db20ff476546318c6a18c4272531ba07605dc2305319a3ba0fba98bc5790d69483e8a9866297bb2f749074dd9a2360ada60dcc1b1de1374632886570d69373e6e78dd906aa374298acdf51bba0d546f3531398de37d41ad8ddca62318e435a530f8ae61392986c02102a94c2e5ed8424885b10b46a25305a4b606f2219c2e3121d01ae0358432a5ef02ac07352f19e923f4c05a46a58d4a1acc2e952e39ea22d1a96fcc851c7e0d6c71b52dd801a06f2963d2c719b94b666c9915aa5ab3dec26752d38c5a197a967ca1105c62452750c5271d414b1e0b08d9aa58b07a40a285ed059e3a6427252c39fa6041295ec1e9028a06f47a78c04a563007470c471d805e1c72957c15503791cee01f84fb044e0d5439d52ab846e419a947c4c904154a36396883aa5170bbc8d1527b971a082a93cc05b0cc6140c80b5275822a00a2579caf322ad49b605881bca4d340ec22d4bdd815e2f7292dc11902a9495e8c082b69e370b7478d524d90fa256a920ce831b7e3d9c724521f89f22e2a90acf51086d484e2be906aa41f04640de51c18c564702735c311062a39aa904d04d15cd47ce14289f4a1473dfc90d8280803f007400f801b0a8a428a22bc4570365477681d8460a3b34a1412b51bf9d0239cc1c58e7ca35340ec57a50c19992190c77f4433886643028d0c40f256d3f067e090f2a333037c06a83c4a3170dcc33992b107651b8618381410dc1460e2e6915189fa48f2746ce8d044a089c6745143885e112422586b501a242fa89dc06900ca06f256fc4eb080a2b7a819c35b045a2bb27f0c4f720651b9620286e51fc2351a896c0af0379437e33690dea22b0bd43314e8d9b8e3a341168c9c87930bbc1e450b186fe0df42bc845ea0ff09dc9194ffba03231ba2f1c6151ff6178c2f285cb0ba21ad27fdd24d0c293f2e20a901a8bf313d40f040d181a217e27e3c0d120fd14860688520953f034454f40dd81a2037274cc0d11d310d8606883609f1703448584f7981a24c127bbc0d125893d1e0688f469e83034493c4cf381a233ca615c0d1241d3096068927a983f03449364c1981a2484a602c0d11e812fe6068928e96d703445b54aab81a22aaa2f6c0d10bd91bee06886fa97b7034488a4bcd81a23f1a13cc0d104f12e360688ffa96e703447e54b4b81a23e2a59cc0d11ef12c3e0688f768d6b034435a41bd81a206f2582c2dd16722dfc896467f82e219b433f4afd850622ca57ac0d124f630aa573d0170cc12b4e06885f9069d2b26030823b20c91dce26a84cd0aad10ae3928f5f08551ac6009837c8357176457340d18356034460c41478472051a15dc2bb05291a8e28f8556894b27841c144a189f244ea24fc35515d906ae0d5849f094a0ef20d5c1ab094a1284582837b17f106ae25284a1160a0dec1c583850356173457e903917b506ae1c2838d0d621a8c2e98c1f093e12940d58af5077e2d2c5c680ff159203a43b9825d16e51dce018877303de1c8c5878ad28357127c25281ab077d2c3e7aa85d6960b2c1426984db09be402a582c6a3160a2bf45878bcd180a0e145ed4bcd87220e2c5e64b0f8996137c26d903920452bf657e8b0f071a301257ec39707162bf2582c4a1094a3ebc6128397160944de31486270d5a402c8ad4c43845608a462151338d5a1a842d685a92253446c330508d8d7a4232893c2b12585446e307860909c9444e7078b6e91ff058447f5111872e399a86ec62b0cc1436e0ec82430cb208fa59ec1cb01e902361ec84368047023400f80170046488c04584df03b21efc121479f8212426a046c023011a488a1b3c79f06cd023626f81d9108602343df868e8bf301ac59e415f81c600a2097c4f90456057c2fc40018002002c09743d582160f5286bc4d909a21562864c4d90a3e14740378028a147152c7a14839855e20e27a1d03b02f520e602380b7024a02940898839077615440b591f5005208fc0f481fb1f2a3c6c0c187110e1e1d643e690a3121e3d0c53650a3890212aa78dc94f11a6259478d896884e716741394f45949227bc50591b314b521f64a4894f12ba46cc4b048398aa206b40b5823d1e9208ec5ee82d3106620e442b887d02820b8c7a2509d8d5a1a8432f4ff5881a3fd284dc1d12351422e24684b9034a43e22e0c47f0b8142062f3840f1fe541fe28f81d909fe19547c5926d0af613924e7c51f0476155a290c52124b5006600c89ce978f00645e3507d80324372300c0190c011b8e00c86e2a0f7006497b504d80324b1a825c01921ad411e00c92bca0770064957502580324aaa811c01925b905de00c81769c33006470c5017803249a2808c0192101403600c928aa017006483e492b803224aa0ddc01903753f5e00c91be879300641e44bdd80322f72591c01916452d0e00c8b42973f00645cf4fd38032450a5cec01917393ed600c91268df7006437d4d578032355a7d5c01920f53e7e00c9010905700644154f9d8032)))) (q (q (ReplayFast.packedGroup 6 0x3c140f78cd890af1f3c3ac8f3a906705dc0148491261509b606180c11ea24cf45168437023e3eaa0b2c1652762097c16e80ff10ae20cc81c82390a9a151c12c9055016e129c15782b1235e109c21193a908ca12445f2884127b641e41dc936304da216e7cf936c9067096482a825f018603041dc91490d4a090c08081d923ca27fc8f281e9016e1bac92693ad02d611fc84b8c050f9e13243ac8f891a8a3cea0b2d3b102ca08f41dc85cd0ba2172c5e281b90472407c2a685470aa209847bd9223094e20cc42d903b20f1216e25393fc906709847bd84cf1eb2004c83590a509b64c420b2d34b10660ee46198857276203a48a4820d05ba16d4157824304c21bac79e81e923ca092c21d9381206a059413190310d6e12c43e787591e7643f47ea8c6f1bce34243218df482cb1bac48593ad140e1af4254847f0f9e1f343ac870f1e7643f443e8075052205940b787550e86049c42d885f0d994d2e41983b9186606e49d8858d0b1e172412d85cf20aa090c0ec91a31e82163c12d90552762090c8d18581275a4fdc334866d2696351450d53ff922a23f435e9158906720cc1dc923f276209847bd8237203e01c425382dd140e133c577907927fb124488793fb9e223cac1c78d4c95c74ea4571842690674fec03882dd10654fee9d8885704b6478411b901f094e0abc15891af27f34ea49fc51af894e12548808f2d1c4e39f471e8265235d4fe6044842708462f945ef92f0a7ef4eb4440c47f1fc9215e17a93b0906720cc44091ab10ad4d8e25390c526c6256a9fad0c512694fce06a906aa7e30e541c48cce9c1b02bc12b485190a2325c70682131b81414e829895aa7cf2f6c7d54aef81fe459c13084c9099602bc577901f04ad4df69be8426a49b4eb42ae924ca7630bdc9d891ff03b2442442153db892a112421153b18d8a4f9c5e383b927b6152c2e5800d16e61f1481d93b1221e4fbe7958f1127db0e1c1c78eed207235329f5cbdb06c14abe36292aea7d3096c82a53e78b9a4f6a9f2c47f090225aa9f1c4a727563fac48a807f14894f862bd93df801a2dca9eed0a504c13f9635e8fe509514f6e36293db255f4abc2e953db8d8a16342c7919da02e2fee158865c8cfb1af433e4b0797f62c1a33ec67d2079281e9d6890b0d7a467439a8a069f3b3e7478853d983ea407a9ebcecf1d7a000c1e5835922ce32ba9ead1e50a3a3e1c1a553d3852645029e8cac91f0e4aea9e7c10301fa06f2251c4a30d694f363628bc697270a3c5c981dea79702c41be53c9a276081a9e0d3c11cad4f1e66c8df3044a39f263fc37f099d21464288c7f041e31c2884c31d22114f16119822718dd4f0e8978dbf18f239829e0ccaf044a3752998c00d16954abe2d085a3266142de95781bd1f1642da8e4cecf1baa34b470b84ef1596144410a91c8842308a41088c7ca77f07a41028b8d828a2e3289fcb471c1e44fc1a545638626158a9ded04d256d444e88986fea7274e4c482445d82ee11729d5d3ab13654eee2288fdca77306b405a8f4ea50f11fc94353b787d6065a9dac57110023e149d9d30d03794ec61dd84909f0b05dc7c2427181a609c29d7c9b905be28429d6ca45149e284453091b313e94eae7f589b89217242c482520593ea25244f7920511e14c167749304a753109c9d3c42308961242957cbcd255d4e96582912a944343c451053a3983e1852943c48b12813d067a0928709c94a5e0229296a74318cc2954ba3829a2e8a89ec5a722792cb64148c8e931300c4596446788ce26229cfcb0f17b6108a9cec2c905ed4e6e7a782f6a7232b349c848ff805e23fa9ccc57f0c014e5e1728968a72b3d447a7937aa7270b9452153919b1a3d3c999538f8c02403460f8660a71b0bc477c9388a71718b41788664a7131b145e391490ba6197c2d0911aa70f141c7ac53858c224ada9c1c6ff23ca2dba9c0ccdd1e5e37dc0f78f0892f708144bd8202a6ff36fc64a8e7f03de39b29becf7308454dee28d8638a6f318ac0aa4a33a292016a4fdca9d150a28cc5c289fa96270424589489785ca0b8c44b53778c620b5a9bac56f0ce94dce0da8f7d05014dc60da9044a1eb43d47bf536f8c620b6a9b6c57f09c936b69b2823e97470f7421b4851844a08646d648419746124241bc84110a221344228836a6d7404c89f5369801a1ad27fbc4f709f63fdc701536781520eca9b2c51f18094d8e7a290c510f94d8660f8c2508452afe61f8abf1a7904ce0b08132a6bf0e1478a51a9a3521ad29aec2a3055e048a9adc6ad0d4219829acc51d250d4d5e35781b708753dd609a8028904f3dd44135351801a2b4a592c6a726a126f647289c1126e2c944de5355a02e19725d3c451174d242e47c890b11e246cc4834a2194d245645105029a052197c316820aa6a72f6c1f753518afe18c29a7c62904154cee006933aa61b006c986534d88ba19d29a5cf590486004493d53499f76166a9a3cc251fe506e60d481b902094d16117821718f94d0e99e8c2b02f54d062658f58a67f2e34602533d820203ec0de533b8c621ad299ccc13266f0c3413e8f7100ca4ca299ac06504114ac600d92b0a6670b6415182daa663446c609532f99ba3bc41ad8f2e97772eec014532d84c6214c18686b5050218c42938208a657169c1318853061a1b1480b86b4a6532e341044445920a290c51f8a45088a) (ReplayFast.packedGroup 6 0x2e7236bc00902362654439823f0b360964439811b00120834078845320721b5c4ca823f0202003405b854701d24154602820b02d6013c505843321ca3c6a505ced11d6a32bc6ea8ebd09ea0d5c368499581fe21ce22988730ba217341dc81b90b96046c00491f50a9a151c11f82611ef6133c80d8f59065e004400a820b01b23de45ce860b056d21ce22986d7141521465b392d48daf173422944df984a10e2229c0090236137c004811b08a60922352c6431cad114e22986a500120ee408d8089020603f436b90550b4e09444e4927d1c322f7458782b7099e213628391668daf046c004845307721a9491f8087020603f4120826115c6082c7bd84d30dae095c0de930d20f2124440d4453a7d2002408d845309bf03fc12444538012046c2298248893f375c75b8ebf093e3b52229c00901e2046c22983b90482468c043820b0a4e173c0f4814524f619a41f8858f22ce160442484df27ee10ca424d3d71baa31e475a44dfa2163f72229c58f0012459c044808701e2046c00683b90b92173c08180fd274600343108241234649ec10586a709be17143d893b508a610d226fc6a7091e4eec2248435216d03c608d80090aa2188489b805a801303c4004881289af0e1c76240f1909a03c4004887302360ee49428fa109ad0e6e08e81bc801321cc07885450a960024186901f139249bc7c8885126550026545884301d2046c0788873109a0ee426f8a770b9604045458009136609642a5839b0c2212548808f9c87371b1433083192731002681c854b0a8a02dc1b287c513720e6c5a582b500110e6e4d986bd1f2a40842da916f132a43fc6329287207a1f343cb839b109220ea545c0f110e60ee42e5810109be29dc54589950fe240e4810934521fd2a2e0a2821d042e2b024cac5450d8a4a7c5548ad30c56007c0d944df94ee03c43f8811b20b629dc362884d077203c42a5854510e6030c060811b04b2172c26b87f120720d947d087c509be26e4943899515160d2c87f8b5913252a2e3158f5116c22f0435a4995932a27044dd8fc1126d29de07f887381e229dc0dc85cd0ba22a2c43985011eb2098480985590026407c8528b6a90e72a2c4098872951729dc08d80f10b9a488c2e585d103724e3c2a583b909b627ec9c289cb9eb20cbc00a91a69393094c82a484b8a8a1b1442549979ef60982012c9a1139627244cb8025139929de078884d14172d9c1dc89fba5aa09824bdc6c50cc121ce08d884d04c24c1c694484d8b9a03c2425c6012251135e0018ed11d863e2426b47fb871e3b0a32fc6c50cbd04c62c6927881e31fec40980f104b2046c42593a5135216d4074905502623d344bd8d4482634e9472b8ecf195e38d40988e16909703fc078413180a61444098484799520e5465940f190961fec40988470772046c0789161227a3ff482a825324fa13248b38d2881e3046c07889a91cae02149eb4847908e212e08d93a50ff616d407488131cae34b47678dd51596212639387470521211e9f487fb22c2478408d85b51026395c8e4808507951fee08d87fb146520fe9d789148ff7163408d805b24f218ac0ec8853077203c4423883f109246cc425426d890e122c5454165a39e3e7a08dc3bb02ca21cc3fd8165109a046c11c823d2072097c15782b10776407c51f81010ba2172c1dc8009018215342a38f4504da2b4c55493a9003a05ec81d86b5085e2fea3fdc84d023608f411c901f0a9a151c2a883bb02ca06e461985cb077217342e882611ef6092c911852d05ba0abc1588a0b20363d6400880131552429483586b5140e185c04689fb0ed6192c4038a230ff6298a505d207084e4d84211849109ca0f64503411b909a0eec0b2811b0182030c12c825f20aa03fc1dc9149048607648f289ff1415046e42683bb02ca16d4074811b077229dc106824304c247947bd9381147e40d426790fd158607843938747051e098c571cae309a6132c8e34ac395863422571d06b0026006c9478f5894ef046c1dc8c33037221341dd81650b1a163c12d85c90b9e415412181d923ca3d04505cf45147d046e1dd816510e62f1c4268237203e0eec0b282dd055e0ac41dc810301fa467491f86a504c23dec08d916715de132c0de906b261a41e424889fb0ed6282a4fdca7713f5282e7ca91bf121e29244f78a6f1446282c53180d30cda05d208dd2072752108c57181bd02364052903c4950b89467607e81030772022404383bb0b1a163c12d91e10b92173c9fc8495001a17143d893b50946114c5fdc19714a52f1e17a884c96e74a148354851803e4cf2426d207178e2fec1dd816504b241543f8885122122132428cbfb178e096482a87f1240e0bdc8ce81650b960eec07d8101055e40e42a586590a8a1b140048b732076124421393eb032e2734545897d09162142903c0ff178d2fee17b86c5233a45245fd4bc785ee481c2a586c5233a488c5e383b9077649340dc85cb16e640ec3e2849116e6152c32c92230d8a0abc130857b201a3094210832b1035493617b9207233a329c6c6901f04c2429491993dea40f0bdc8ce9223255d46762e682f70b1e16341dd81650d8a481c8ce81d90d1e2132903c6c50b1e16348ff919ca12f48cc00d9206801302dc3529039001128b62288490940f136c2bd937b0d6921f6253887c92173d4421c487d8922443c42fcf291be6)) (q (ReplayFast.packedGroup 6 0x15c48154a61861a33ca096c031025929260048f1e93a308847ae49cd9f7a3ed2136c26d090a263a4d8d10104da25f24b0c2e5117525767dd8201218d21f67768ef30806361242dc0090046216a424cbf51359210e7348e471b763d9c6b8455d939a27442ae893a8f4322b414189e687773ba415b410d9362264c4ce8b85135500261dd8008804b40ec249401f935e26ac4c983370f41002600f8009004a1b149c5401f8b9a0094004801f029e052c0868ef91f550436004801f004a1b140da81a5035a172c5fc810d0616488c6198d8d04c242942bd8cf3271d1eee4d783371355007e0128009003e047617892e0804b009412f811c8f3b172c2e881b287733e246a2419d890211fc4bb411d804a096482a80c1018602dc00f810d00120c2c7ca811d22920ee422282dd2226210c344939d267a05ac0ce8a49147d06760ce876b0d7a29d20cecf9509621f3c3e587bb0f3a4f94862905312ba25844b489490b3a0672222c2d71f7a3d3a08ec0251f2a096482a811d0182030c05b801f021a002418580e90b6a435c81c8f4f10fa139c27f83b9267a05ac42482dd055e444c53193a9253e111487f8c6521763ee43938747149244049e38290909321f49ea8fbb0006212449ecac1136521267ca93e5218a12ac3e787bb12b643fc6328223127a251449c90d111a1210e56589b8823b03fc012c025023a043442481d90d1e210a424c01f001200941dc8c33109216342e485cf0b1e28b4086830b0c621ad49c1866905ba16045304ac9a30e336a530cf9515922984524ca5b136629b44878a4900fe3eb2530d3e51fca4f8c48a8a75149e3eb45304ac9947e4f947f28a44945b4ddc0ec82d2909300941dc82611ef60024619801f023a452416d91e505ae48fc5e280e90b6a0abc79e84cf2702131c248903515863ee4393874708a60a4453b8225072e30fa263c46308c2102424a43998732303c81e4025898e047400f810d00120c2c8ff8d8d077203f40818ac90b1a163c8f085cf0b92200431886b519de023c0219113227e2124344852b201640ec8d48a9f26c2065c0124849a0ce13548ff863119de023c021830b0d6a4784424939d279e28b42e248498c620c2c35a85c50cd2160423282b70c2a0fc47ca884927562b045808fe51f922912564c009003e0ee4086811d229209846778f7b221a133a4e4c4d320d5131e82a825b0b4e043480f8acd008a0ee44e4927d099d047608e8009021a007c619887d0a02131a43ed36b0ab1131e1dc84578b9a27ea162c501099d047608685cd1b1a0ee4942837f16ce133a00fc4c7058a115c004830b0c5a03ec06081dd01863d3c08081bd023a3eac9c686c50b96007c35a44c78012115c162938d0012115c31686c5058a077418585cb0d6a17b4806857b04c1115e1dc82c503ba0434004830b10fa030c0608f4f05462b2407f82991fa64324080933d2072172c2e89343250a4f542ac8fa1098e13fc00182cf0552115c53193a9032e2fa44d68229143b088c64a42739f4e1e74139495d92ba4c8450e427384e642bc12583650afd2b2e94389b3133a237449a4ac98546002443e80c103ba030c7a7810d061603fc99e816b016e4e944dc928727ea26ca43ec2c503ba043400482a310fa2b246198ae31596404a571d28505b218c4565c50113f52b2643e810d250a0b145b38d8d18fd21f615182c5021a00240749149247e2b245e28c3305b2479413093a51ef6133c5b789b310fa118c230840907d52b26162810d1592018488689fa9593002408682c50546452414d8d8d03ba407c808826b008a134c26582611517400c26742c584be0ee42e682c50b1e00240ee858d0c621604086830b151617249d285cf0d6a19a47ca89b913664a1c7f54ac1921e0b945364a8b8b1e00240ee858d0c6204349c891e11b1a010c400829b05563e7c545867527b61712545c0090616173c35a4a7799b239f41198f28858b002416282c30b1e07742c686312665043600482ef0219298e9d3849490e714cc799429f88c63fd48ee410d821a097c086858f0b1a0024185887301121734310863114c607f4805829f01aa40b41dc85cf0b921ad43e2825b2771298e2e690ee90e7163c2c691f51866172431885cf26ee0b640fe92c4821b043407f8872932b3ef48084873821a00248fa80c301820a7c439854d1f3e151c2728f4f06160f2411f86a703f60ee499e81771f5e09642bf4873818603048fa8f4f0616091c8a4933d03f60b5c08e8faa898f030c0608f4f061648441698fab023a4cf2086c10d0112488c00493d9061609848e884c7229248fc877810301fa0f2405781bd059a133c8b390c30a0e000c1f882b72166104422f86d71073443c531847314dd1b5e7908f291e5a37cc2ec812e898f4f6456485470a9a3b847a482550c62471427244539cfa34741c68e72821b0ee46198bc524460024185902d0492172c2a3854d0ba2098411f84e51ef615ec35a82cf099e0cbc80d82b702363f2c1f28453021a4fba229d2c71a720e5c26343e59a5a1fec768411b88c610248ee40f1a0720922004c11b001226548fa88730182030c36b8f5108a615342a380f1047e07a40a283e50d3e1ab431783b901f64cf45ce91e51072082c00e8a77011a3de42f182b694ef03040618f51141704049a143e58186030448589ff00da468c7d580d907ca) (q (ReplayFast.packedGroup 6 0x2148f189d318122c6447186630c22277415a91e91e3d021600f816923fe02446ed808513f2436435685ab0b5e0ef488d9144810b185400f8169011e4874566804311d23ff465384d50c52469c308835f092a02148ea90211c32275423cc479136523a630a8091011e37b482b8253010a2b34021830d02d2007c90e8d8d23fe376c316905320fa0adc9e7817b228a0ef45f88b1f08aa1bc42128ddf1362440a30ac091003e05a46ed90d3093f096c82b401f82d2023c0428d8d0122376c03888e904c2127c83591e3246647442698d290cd6419c07e88131f26088c1d98f871e8a007a24fc8e9012205a46ed855b011e021490e8d8d23fe127c4fc8cd721b21ab469483bd10263ed416a804305560a6c70e449f91d2023c042826104a6092c04881691bb6156c90e8d8d23fe2b34021894510263ff44968d2909921354293837f234e0edc30a86cb163a0fc47bb8dcf0c7a089c24f928713712516130824b0ab632042fb8f1b0ab6269c80f91d51fa2251429b8f929903142415b829b1d7d23a60b48ddb0ab6023c04288e923c6274c58c858119022dbc40983ca99033c7c4c989b7137226bc4ce89b50612166435f848b093618743368fed22b1274e6ed8bed20cd23a60488c81012205a46ed855b011e021490e8acd0086096c7e08ef913a63b542818e1d056d239e474833711cd38765b78ec51bbe269c4d649d39bb6086e82183bc82d305a40478085243a36340488ddb04363874835826109b640542be857705620abc07e83b3077a435c31589d29c3b086c1788169011e0244130824b05620abc70e8f1b876e4b5270ec0851bb60ef45f890d9194e2c7470c8be513664f948814e199fa2089c98a419d833a28fa10dc21b02d2363439ad06b04c215f4267421b8562024417b81691bb6156c90e8d8d0a1209841298e190022086c1db8c7e84371b2c1de85b11e3505a66ed816905620bc4047921d1b1a024439a83b7100238748b08c090d8e086c32e862b2251387615882f11c391cd66ed816905e2160416e808f00e244f484892371e3e3e54240903d0f9a1fbc9ff873520aa277c1428998a27b376c0b482b105e2024470ece1d01b2164473a84c91ffa304c14050b58a7a3d1453849d39d8a3fcc0cb89dc82d302446c689d310020edc2c082dd011e376c03882b1055e298c12d904302d1274e15889d2959f3d144da49d380e2376c047808505ba0bdc567855b216a086c4e98b6f243a44a61578ed51d8a3fcc0cb89ac93a7478c5b7855b2512443c7a289d2959f02445678c8184b62f62567cddb011e02145f883bd01220bdc1588b6f020603f42ad921d159e3b5412d8ec520ae32040cb8a39262a4a2488782271359443e78983891ddd42d66ed8bed2555023e8578ddb011e443c85a50d38ada434a887cc090ebe44168bf8f52a16b376c2ad808f216a42cc91282611a363e748ca8fc8a16b023c6ed90b50ab63f2486fcf9d1cad42d66c683a51ea5023e8578f53011e0ac415787d91b1a298c8978fc91471023e6c6808f2166346c7c6c3a723862eba047c063011e010c6c68ddb23060e9436a8f8d1c720ac485a90d78d8e197285acbed231a125488284909f1b1b546ed809105ee0c2c60090b5076e12cc7c68e990b2142d6600830b00c642fc0488ddb0d963a642c884c9231a054c85a50d38b8e20b484e50b584b64ccc82b8e0ea16742cc85a8d2099e32acc67881de977705dc23080b517751f163e286b4a1670e1c8594bb19e1a0dfc1be86731ba1210e4218c791ac236dc5d88dc69e3f3c7c4b350c99fe6065a862cbe507651f5624987d5084542de786863d0d6942ce1c78d18a15f398468e83951d013afe1298ebe939b18b44e6507d859a414c15b5055a46e244439a8a0c9f2726d47c98a70a0a7094c100911aa03f271c4cf89c121be24da80ac4d30996155a808cf7b20ad2c7658e8a3e9ed33bbc6cc84051e613d0e14488b699e300dc01d8cf09e370364342830d13f24cb416482011e864f3a70cd21d1b1a1a1470c86ad272134be1f98f269a2b26b450282df1211302627e8bed0aad2c066978d1482d327748489237160224d40b488e2960327748489237240a0a1478d49dd981226b24ebcf6922e527567948eed06aa3c124d3cb01237925164a289d713ba1d544d349d393a6276c4ea919f11d53f966ab82809f8338742c84fb5a43a3d3c56692511c313e9e16682b69f3b4e4c4d44f5da1f62e7a7a2c53b0a6e26da78fc935050a252278dc91112ce29cc51281c1025612242214ef9a2c601848b080d904fd3afe10084e49c7f3afc71f4ed589b64c0a762c427084612341f74ebf9e261f246cc4ddf87e24eda6edc0090121368e0048023255d1e9678987a51ddd1c4e63c87129a0f0b9c01a8d0899e737d463c8eee99df13bc1138fd4981f303c6778ddf071a3412677c3850712342a607cd071bb60e4c6f546518ca23a648264bfb9ca6345c1c48e4e83db00c40f648ff87fa23fa5eec6851b4500663428018825b08940964adf807a2b7a5e3d1f725c51b9601e86e4978315bc73a4b9da2ba41f2371c4cb0dc52e362459282837718dc0dd499189b62642577c685173920ae342882a95c716a48c54acb888e10242658381004213341f6466f83d22e320bac66f02e92b060e090d2903f0c4c40f45fb861217ea3ebc6bf0fad2ade08f8ab694c7) (ReplayFast.packedGroup 6 0x3d64130804b002a151436480090046482426d85a1076a15f42bd8bf916e63a6c25c81a30352046c70e8cfe9d3705e48d34b738c564704207914491cf2dcc10e83b5061a3a6c94f88e69eef395c3d0c7a113513a6e1da85cb0a8a152c3648009004618ac8e091450bce403458c91731d3640ec25c81a916952c66315925f223a06dc58c4e9b869e45cc008801b088e03146944b73843a1b241da830d0a8a0024473834b069e18ac845801b07460df469448e7843a0ed47bb430d843a0c34280800900464a14984855920263e7c28d832b1f123d6474d801316e50c3610e80091f8a46742d383b524e24a1493e93090046204c7ce8b6f21f6472480984ff061a38241908a1d196e3b7c44d807b11cd0c36186902504c2206c13a84b5273e467c5cf51c990264c2494282811dc206d476082d905a618c427f919f1c12377c02384cea33f04dc762519da50a00248ce851f040e006c1d1906aa33b08747e2881325ca4c24364800900463b842e583b5233a467c27f82111d8a472425c8465239f123408651c9834a0aa4169519fa50a156499d863105b2069489484b8a33b3e747048321042232dc8cac89b231b01ec4714fc580063f12812c68b232a3b127e2c21d076a156428e8f77801232bc75a8ebd06ae467274dc6c91eee0a040d384b9091a19d226fd35909ca409426f4e09935a24241728a569a27307c95c496192c2223254bc57d04c1272e2d38f5c934f00240118ebf208908760048023152e4f3410e81e9028a172c30090b50c9e105c15592e126e2403a10eca97043a00342a5800900461b1442585a1134e0c645fc84db1395269e70e918c843b3f1454b80090046212c2d086c51d36087418c8bf9134e34548108d1304c2467c24a9075203d269e54b8fc51d36087436286610c560024011854b279a344c853826101521a2c83a89a69a270024011884b0afa0964267421d8012008c42585a1001a152c9e68611169640ec10e847b855620d210ed021107e26cc68a847b091e344a10bc21d042e08bc63d421d991e08747044fc5952e152c0048023279a1b147e281e9028a172c3008fc7183e2d2c80685790b2a46367c482608c031b140048023063219845fc8601231a08127e2ca970a96002401193cd1096395c6578ed11c2e08647e28eb51f1234b4077889a9f8b385c10c89a90d8a0d5c75e91c90cc218ac1a583a71f894726006864f0cae3f128e3c18d21fe2afc0779066a38b4a5426751c3936e238c03d899301923f8a8dec25920852a5e8de893d0012287444d89b7152e1f343878935133a285c4dc51b385520aac8d951bda50a000c2ac90130a16147472b8caf1c2e086419c8ed10006375427a8031013a098c5ac91bd1f1234b4835838f01663b0a8decebd195e3ad41ab89a8a33b3ad47688a1d233946ce6ef937d13590c6e18d8e80a33f02a412a857e9d374d1474d519d9baa4754576838707223b0c7668faf1942111c9755195808e2d94062518d84a6105a8c5d0210c5a477a8c3c501255945ce1a5925d2381162e2c581e2a2c71414197516182f2413a8aec33d097144f600e8f0c9f1702b49e5837d00363e2a894c48d1fb9373e308832a992714146e74c399872003c6495111870a39da886c4231d8a45a457a505d8af619d24dfc9c720ba26fa869c66f279131f68f28c7c80d701ac1d950b583b6387488d50b380120efa853c6a70c4e216a83ed26f0421319e6338c79191d3a6e72b8c95043a382a6c1ce571d3635ca50ed3c1143a4f041178d82a0cf0e5465b505b81c6419282cc62b23bd0846108905aa01314048044daf8c620b6263ecf8706962d1c29282d8843f087c6d78c7ca0ab0c645fc50538c560d4210fc21f043a336a80fc32110f93ff61c38f109fdb31bc1ac8de69f6b108c213842f16c1105e28f84169eeb1ad429086389e83006c00e921701a13c3600d817b22753be631882d4923f403c3f8491d923a14e448f4ea389fe155270ec5770af62d2a302c119054117fe0bd80d0897f181425f85fe9c3304dc7ba4d83992a08a46df42118422360a6e7c415065536ae2cd8f9b1e9a10d421b85271f21287650e8c6e9b1b13fc3514d839b5631ba690c39719b9109624893530849119e238847b08cd347e084810b1d45346e6c28d9507e6365a68cca430a72290267accf506a1299e52689f314ce2e145134cfd9be235941fe8df899eb3f74290401f803e03fc0484945884e25142114cd782ee118a427c2dd1732345241bc84f106d329e81d845e827304e4587c00d161d32063088426964b1ab45924b1d91c6429c488439b8052046608c839a963340ec35a4acf8d8e4bf2566d0b5159d278667a8cfd071e0e546c149d38cae0dea152cb7709b60a924d3c423084e40ac22389e0928b112c1f7492d8cae0e02474c8e91a32444473148e991d20e441c98d2091d33a1c1ca8d1e8f8b42cc68d4735a6b6479a32bc575262d194678687c486d70dac36646159eee330413c44bb80b2099425d412197f24ca208ac115024116be185862d1d31021632b8650803f16bc0488085003e01146c69167159a132c66b906a8b5f0244042801f252e376c88691672186363490e805f099616bc1de906b061a4ac49e786a1209e12340bd45af97e241aa1afd0591e8105a6740808f9ce60e3c68e4085a3c2007e6c680850e6a376c0b4801f011e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ecc12147f38fe622f21e2d04307893ede92a80e101ca0d32709d2471d090f161e291e509923eda0a2d0530289371e17a8c088db71c4c70d8e370db63b7a64ecdc71c26084c64e5073834e12e2829ce7518120bd49734e8da5ce39d2700c00d1d3134ee07d9106905f20bc2134d0d801a362263bcd0d23a11be67468e010df231da65fccbf01de34ea7bbc1ad08c53bee760827a9dc309dc5cf4cf983ee00a2531ccf91ae909e61e28e0e828b0ac412f827914c641640a28ee11eed051612182ef0289298e12d827914c60abc1218efb04f609f482981b50d5a41ca531ca6317da3b5412d8279055e421c7078205040e3fd45b7801d1d894476119822718d544366cb91ef1e59298e87d8bed04be0bbc157820b003606fc7fa8a631ea533e662d80ef19f143ee12d9087a0860f0206ec801261a0372770c1cd020a035c7704145839a07a40a29086a14f1b1c9aa5087978a3b1a82cc1cd2349414e36382f10cce4ce2828cd6515da3612812d0d913f20f024dec9a9137a22b2807d0430ea62fc21f9d2451cf20fcc7304ff5837e44bc51c4c49806600f4624427984b609e2732cdbb1cca08b46474fdf83d205140ed827503ee09441cd427984be09e27e9ced517da140c95382fd07653f167308aed1b7d3ed658791cc9f674a2c7074833820220cc99e4f8b8b363e6c8d14c7980aa46c25efc9b922b226724dec28914810f1682191e51056492c13d427997be09e41578bed092a0ac417a8c13137a0bd41788b3520ae0f124dec68f13792f7e13c82af0b2e12545ef8495136231e25efc87d11220e4c6cb8ecb1e5909e613c82f51f160abc0268279048607a40a284dd0d960bbc1588427084612445ef8be517da3b541ec93db1fa618e435a8bbb278607dc0674f8b855e09e426e8f8b05623e7e0df93c29f17013412181f70562109c211849117be2f949ed8ec1177509e613c8f778d1e26a276bc845133909e6158827905e2304c1e290571dad09e615782b10846109c02691b509ba1b2c17b82c905963a642f7827917be12445f28fd317764f0c0ff91e284f31b2c0e782791df7370c9e14279a75209e2770cbed040d0f1676b904307893b5e5f682049d8f2fb46024ebb9d823dc26fece0f0406465c03283b2954b0de416d415f9bfa1af43618aa481bf037c0af4eb99d32421c35a4b2396460f0263ccc791dd93ade08c8f789d6748a41e04e9b868e4e821a4cb1f069117be2f78b949a5f02d47a84d2b8a2202724edd2ed09f213bc77d4947920a256c52186471401121e89089da890b121c24289469a4734ac69783ff1a4534be6978ef2931f1a7c74d47eb8a721faa237c98f08de261a74dc6a70d5a128a737c11f236d1e5e3cb839c9c3b02f40794de98d4e1ab435784a29a8334246ee83891bd1348e1fa8eea98f331e468483931be534562bc8fa099eb3f7c65e8397187532e6004887088c740ec231487190e20efa655c935017a226a2ffccf5003600742ff4c81917a120c4494b7386e618c2569ce63192e0d5c73741bd81a206f456980df00512d1e055912c92c30b8c4fe42f986960d3426982f886a70d4c33248899f6634b223dc47b1a4632aa43dc9611135087e1718a04826332bc43d8eb480df01bc10f8009004604c44444b198c52414a1a4c3ab03790c2e47e82df13f90b5631490a6853705441a4421f91120024011821f00de091c409858d0b1e18c416a829b1f3e3b847c3830b18c6173c8d986b480df08fc2e6806e93a30e5465c49a781464d9a4a7c89101de239e62c840519bd22469938cf68c0332dc0778d3482cb00240118164843f180410f8601048e41444d446018b9a1802427c89f1122228c42288988c03213c3004889847e01ba43dc3571d790d260718348909f08fc7e24601848e01ba26bc94f11a60b8c4b4447b9d7235046544379836a4ee20d4c37903520e4426b43799d763b5c1c28ec6843b072c0e2888880df01bc8a4805b043a0de423d8f9d1a8a4b2c8e28259208911ee8958ecf195e3ad41ad89a886f3383c6a28f9d00123dda10fcecf195e0d6c75a421d80de452402d821f076a0874186c8131f3a0b6663e8d44843f01bc8a4805b0012087410f88131f0e0b640da8f7f113624f47ce8d4523862d1c1d380b7099d087603780090b6a395c7678caf1da2385c75a84e906b6274413187a0842f108c2188fb483533adc1c58eb280e730ac062406f83520c342a2854b043a1b2403781e9028a172c300864f1f8e307c20b82ab25c2403c0da89a680df239c186821d0d9201bc03984b9034a2e644279021064220fc2428eec80e701cc037821d11ce0c341bc91450c5a408468a83b5253e0c8410b89ab1dbe0cdc4d7437980de239c186821d08f6193c36480090046408468a884b0b420c845e786b50ce6124a039c06f043a239c18685450a961b2400480230c563e1c8a290211a2a212c30485cb076a12d458c917323820c845e7914280df087418685450a961b2400480232412136c1da9059253e01cc25c81a3034a069c03786111902107408b813700520fbc1bc91dc80e70874364830d0a961514473800900464824371905909b612345b9916f0b4212d41da910d1fea4514316929f07e218ec8c58f8b031a429c12a907510f619ac154807296e718441864073857a45b477e85d900e5239e47381a9843a0c3480d90390a96) (ReplayFast.packedGroup 6 0x5265098919029223ea2f5cb73164910be21785250bd618e22a1cc310a853f0e7a68b3e9ccb11dc26745218a420d426d6c66b044a32d265dc38f1e2532d682f8cb488b31a1416181ff27ce17d20d9ccbb1cc902c61d980b108b206ca3a0c34d069600443a043eb87d60ada4d0cdad049124ee7fb8fc28abb15744d081711275477e0ec806d005147268fc91fa88b311641c051c39f6e403a642cc850ffe33228dbc39126bd46d630891a6905f113c9e54779892220ba27bc4f70ef1129608f80b108aa1292834c00d279d2b2683493c515913c6678f8481212135566aa8f35071e3c627c1c9a913663e0c4d789b7159a28ba68ccacd1a3145a67d58c329387270c2c489c6a23b096461949bf8942328a4ddc9bb138626fc49b505182fe39f23cbc7970f9933ce7d5810498f731ec0e388b695bf2bd48b483ee887b10f456f4c7b843a243a10bd361042d2e4683b8b90965b2cb44148c6b041e31ea65dd11d197532d665e8cb5071e30ea1eec02107ba242a56fc3b119e6414476f8ef31bba10ac90f443d95da0ec467990511bce37e421e8ade9eeb44bc7e24ad5a08a4cd413e414f8d5a1bfc16d814f15a9085e10b84271eea108a76ec30f06223b728d9c00f19a146c624a826d2203440442f4c1f801a307a498c9310321467e2458442a33b0a0c4f95197801a30928c5cd2f24bd45ce337820aa2df003468946018c023982880d1651cf902ae12b8e0d01564eca136c9b1220209b28b2ccd901de3532295c6b50a5640ea7bac49108923dd28a8c1fd0e65443e13a92f6a1f742ac72d50f19d9a34b41c98eb4949b0de45cc4a0394062932216c3a308593f9600482fc939b0bc44e64e9b8d0a3f92436c6c310d917be2d68e9a894f15bc2f7415f894e057a862c4d927991b8e34286e2a0db0bbc00f501f83ba49d2803c1db261d221e0118009110d3fd60da932482eb0b8c0ba4f9f87164fb214fd03b053d3cee2578f3a9f0302249784f21838641b208dd03b0235281e2bb8a0692bb076495e473383ba4b122f1c4ff0bc511be4ae8f8688cf1ccc233846e9a5f06b40da8d2e9e170de416b421d83920872770cec11bd3355c7b84de1850e22a267cc69f1bd1258e1288cf88e27255405e84d68b7b1afc2de45ff99a2003c61f447588ea258c4b540199bc20bd46048f0b1bc2371c17882f50e26008c0a28505259a2fb476a8019166a1a3c2ff8ee1135a10847ac83c7002a1b1c25c926303464c622ffc68f22ca141419583c713521b1c25a848d24c617fc87e4f0b828a14146f0802305ea0bc46e180198b222fb476a86e325020062770cd731d06100c73e43e18042048c1f083809bfb3d345f88dfc9d2f0c4402a879e9bc33a340a285051bc2007c17b859117da15cc15183c11eb200448218dc3040e1a3c37f89a906a243f26f2cdbf1cfe32541168e9688eb11d42458a689bc337946f081449bcb43ec1778de49d2f3a0c6b98dbf1dce39226f2c1450a0a3d640088bfe92c711cc4b14de1a3c2090a663c3dd26b905ce0b98a72976f365c79683fd1e412e7e7858cde94cf07dc77049db83ee2e7a3f0cb9f04151c4e8b1814482cf00345b54145828a059c384c23d003d059e0a28167003d1b6e8f193c282cf0ac40b3446b802a401a1d8c9db25da37942758de082cf0abc12d825f0db60bbc0a28dc7046e3a5c16e84dd17da15b43548bb70e12033c23583b102ce022404383b71776124436a416782ce0f1a384cbd9198d1b6e0a282370e1227e426e82af05de371c1068e970b0203fc08180fd04b61b6c98a89db03c21c9c3a38713084e11943f0848d076e1ec47e480e9041a4a248878a31852214dc533471385de371c389901f12be296424589d48e2703f408180ff010e022424981770e26065c22392f1128f00345ed471394ae27ac52a8a051212166490146db948a251c51c8423084e1f841db84b3091a1ec43898bcf15ea10a436d93c28fc343141de4709855e0bbc0a28dc7046e3a5c16e83c7204a059e03885811f02109c2328f9f1f92249c3f983af11ea050455081670d721c2424687e10a6e2084878915914613e067fa8f811f91450e1f0935c9f0323d43f98aa30bfa1ae447a83af124e2a8430f81411f013a5e74b904b028944fe0bb8462a25b094477d504b80c642fa74bc2b11d2e051407f806317da0d3c1a883b7074e0abc10b92069f9f085c24a4e97828a007c11b83c7204a05140318bed06a2022c02189ed1f460ac41d28e971f3e44b41d284b3096a3f3c211842f0bde3ae60068eb89d2f3a5c825912d8daa109c80f8aa2a09712cc25a8fcf084610bc7004fcf89263d4c55181971daf00348a14e97837e3d4a6e3c2f5003d10b6011868b209506e603189ec828b06e40a290ff085a147474b926a885b06e491581448373371c216825f03722aaa74bc2f522a13a566518bdf9d2a0d5c74b442d9b8e051412f842d1dae371c17a825b04be16048968bed17be2cd43474bdfa12248dc78f8b1d09021e1c7e78bde885b07341db810517da10b276bc1451dae3512896c0d92086292276bcdc704b616041e2912d05ee383c151868f220e3c7c1db89b91dae4242896c25b078a414a843c3c52345371e8438dc71d1a421a895c2390d45448689e8206a10f05148438d44a20f1bfc89f5087a10e051487d8dc32455421e87d9052905f107441783eea0a7)) (q (ReplayFast.packedGroup 6 0xa8c16e85810d1e0b6c09d84551372213c4d488e3211a26ca22ac0190b1e163401185cf26aa0bdc31882a305b606942e4825b04fa1a3c15783b508aa12e40268465239e418a22ac27d076a0bdc1ef86310a56274c55243e1817a0b2e6a78c3f1aa6342469e80b909d610aa102c2cb04090a6e89d8ea0816332d4116866a81430a6c05880a106530984164d1d1099d0a6e05880a1011e0bdc151826123a230cc00482c90d960ef4194832d05363d62194d1d10022004c919906b214a218426986b50c6e0d4214dc4c909960ca4835801b040e1bfc16d8a1305350b265e29223001207341db8be909a6132c9e4832b0d1e046c4dd8acd0c7102c6050808f05ee0a8c004868520b231841308bc518661b2c12980b1009a142431882db20fe3afc4e48f5c816302841308253001241643658c33178a1a1404782f717d243642d882cb04021ad41648491092a02c481d42c9a0b23cf404782f705720a8c00482c91592250c6f2826d02fd0b2604782f704c2094c5f490d90596002482c86cb0b621ad41008c33178a1a14058932309c902c61948fdb22863d72050c08f05ee0a8c06180fb02020304050850905920f840478455076e125405893a92679115600483df1a8a1b6a1f0c10101f602dc0478009084e0f846a28e0f07be1bfc34783b7075a1574365883287c3478c6bd8a3887bf383c88342c984b21a141ef8bd920ae0b2c22c8d568143096406080c3011e0bdc151871d05ba023c84480a108123e6c08080091f12132416483b70fcd0b262328009077a1234890868f021902c600482c91e9e1a3c41b40a1811e0b7400480a11c1e1bfc3479107076e3e0a050c08f1f1213449cd933d0996132408080fb05ba002455783e102ee484416580a1076e1b2c05840a188aa3e24265837f001213448f18b1d014201fc566913119c20e2c66640a182ee013c050842087c3040415c80090fca282c8908861020e1a3c4dd8009159a11d41f04aaf8992002435691f905b60edc89090cb0fcf2b247c1471d84b2030408080fb0186023c17b868507be2f6482b939b03fe0b2c22c933d1aae05dc2739057176a410c13180e9078a4dfc004871d159226ea38ec0e915921c72041c0830fce2aba65dc3d91071023e157808e990f08347ba42c59d0636fc64a8da51c150a6e3568860811f023c17a8239053600249738e7504c231dc5f490d920d6004c16287810f890b1600492e71cea033c430851d058a154a5f4c009077a292482c93f28f6f43fc7e2429b81f6023c81c82f505de08e400480c30182096413d87b70d960a6c24a8b7384da46bc7968d971d96294a14dc009077a40e49738e750ad24bcc14d937b0ef2109c81593db0d6a033c18d429b81f60a6a3dbd03900124b9c73a83b71f420c6c06180c116e6002497383b71f4239d481c893b25e608340748c871ea24cf45f48493087e112c4df819705220a2c3db8a5897d32fa40f087270e8e0a2c91a923b236e32961c58ee4990f0edc08080fb207200249738e750ad24a7c6c4819714b228e40c68b938b1229525b9c10101f640e4004856925e6109c9cf848d1f563b140a88a0a94274ba47ac49bf8e861d143d4872503c2359467e8df11f2e37e24b1c50502891b3e2c48a44811f023c12f8009028a258c2828bc504861b3c2c88fb3259a15bc2638a1292c714143cfc0091f811b3e04781cd0012097c5e291a504860bbc76346399e5e32ec6a7445581d24dfa047c08f020203ec12181d9041a03a431c83b723ca115413181f71f562f6c08c825907be415c3568bb50bea355c273937f01d21b3c38ec71d27021e7c7f6907118611c7638e938100622e4c71f8b9e8f3f321c6398ccd18ba1f246744455848618e41db91e5011e030c1778101041a03a41518259198e013c00e913b1e1a4dfc1db91e516e602844b1848d0841028607484550896258c1f884271eb2139c6859381137e321c6398ccd18ba329418980a100761e7a4dfc0e91fda078439487ed1fda2e7c42f867b137d342e9c08d0b10be0e2c7894d0b86b2217c1c58efe92c742246a246cf8d9e258a663c3b723ca040407d81d91f56082c5ed84c91f124e7c0cb8d451471258e0048a408c73023c00483bd237a0bd4177808f04863ecc12180e926fe002436583bd0182030c08080fb041a033c69d8b731a8a42247ac84c9099613341058c0501620e04034808d0c711c769c08df51aca379c38e8c6e87c33cdc7578ce11b3e37ec017873087bf1aa410bc25920ad023e04791a5039a0364121826305ea30cc5e2820d0012098436583df0b364a5410b849507c246fa10bc27705ea0bbc0ec8217206e2bbc1948cc712c50f86074826d092a3cac6aa903507c230c62dc828e87c31d1439281e11bd60e3c68543df811e098415180e926fe46940e68009077a2fc4807843f04a631848d281cd048607e41318f3d18662f140ec820d01d24e048d883f120560f844b1832909ca0f7c5b98b9f172637d46cc8f2303be46b47cb4b939fda16e45c94b73801203a43678a40939330949ae46cfa702420c62a85b90d9e0154783408f84860bbc5e2826123a2023c0e68105180a03544e4408f84863ecc5b980e9011e4e025b9c2431f660bd400480cf10c20ef2553caa71f2e35f2509c49110724402419d31f032d0a6e7a8829b106524662f6905d0d6923ee28785171c51) (q (ReplayFast.packedGroup 6 0x3c0466883591e4521be364886e95730d1c96442cb8596128a463c009003118be12d908687c718bc1f147339f761ccc7c342d7836a0b5c99a427fa08a09fc463820a955f0e44888490392ce240c4494aa781523e32552c9ed149b01843a44a219f6e2fc2047c08f04910a8608c860505420b3461549d3803648524e4c00d011d0e6e0ee91d301660e6a4dfc1d902320b349368028937723f41728a26931f4c345a342058d4e1a7c337820492eb17645864951855e065a4a7c463035e0a047064943883a0cbc21048fb931e10d246ac25b2089231e2a38248918710147f04859846e007a368c2250da121460a99086826708a4099484f8ab6404c037420f8a22027c3928f5f0e463d5427d820f06b62b845d286d2906f0a1c21548339c1e09741e2480f8476007a215c4ef045a02e41ac842a8fcf111c3a947bd894614823d1cffd1e551dc675a8ed107223b323a5cd57246519263248cec81eb03d459e8c7a854300a40fd82a08b1713d42c547498482007a38ec11126791bfe106801f274901ae0da806a8d671ab460083b28d5712d421341ab862a06aa31fd0d924e118de5fc93788c6312e436483c0877b42cc1de45158032174a1f0c7a310b107ce5a58d128363007c04483e10a9e3d6400f83e10a9e00240d8917f03e607ae07f8260836307cc07f826103e6007c11d800903d60ef408180fd01fe0f842a7863b010e022411e820d01d216040d884dd05fa39d476a8a4d10c215bc95d8e39169634bc74c8439279e1adc5ed816b1dd205dc0bd8f950dfe20e41f68095056e303c1f881250a2a1c5c05f8d271a6e35642ed8c148a2b25940c387151042288453741b1801207ac1de86b310c24aec5e781b103e603f407f801f07c2021c04484dd1f0237343558bbb092a20e458341f3803e002407f83e10a9e152431b8bcf23a618c40f9851515f518de00f823b001207ac1de83e10a9e1524043823d0c7e18dc0ed8009077a16a435080ff05fa206c90484948c6f007c044808704760f842a4854f001207ac1de863f03b603fc11e8637216a4aec318881b0dff0c64248817720f118fe1df8c070c6f31dc43046319daa401a29fc0090b210f8600492e71cea0f8400f823b001207ac1de90d901fe08f4130863123a22184067853e8c63007c07f83e116ce08f496d8d288a7f397468b838f1ca50f8600f823b001207ac1de90d901fe2d9c973823d0a5a01c429f82610c620f8486c8861019e1f12318c0b320d514fe0048e8c87c30cd49e880091f2a12bc21987bd12ad0aee1f0910283d700240f592e71cea0aea295cf1b04c1134607f84ce85770edc07f885104c107ae5b3801f047a15242a781eb0d8e0edc0048eb301fa003400f8089010e073415d8f7b03b61b1c00484d11e920954128901716724512268cbdb097744fc24942bb83b61b1c9048255005247b430886af273d07ae00f83b701fe09842a7800901122f848bf92ef231607aa05fc037200202fa0f5c01f01fe0984363854f00120edc75985910b5e15bc2af82fd1daa4bbc8bf823b17c22d9c07e823d039a021c044820d001a35047a9930516961344246939f15ea3d2404a81eb1dbe34f41c48efe83d707ac70d8d35097638da0f5c83b0e46001c7aa874d057609340f58e0485772d643a583891d3a3c3c15d8e2089a300346c48cd70c6d0f861f091bb1de110f6004889a87c30e4c1c88d50877f147431f436d8cb617442ad430397b60c0a09dc48d07b2422c25c86a7224900660068aab04be0ac400c91e1028a371c2e485cf0b6a0db41df906d0122083411b90d9055e096c09d842716e504ee24a8be507e204ec21e8fc9262a4a243d2863107a20e241aa8efe87a33bcc71b8ee51202386a06fc0df00c60eca1b6c0190efe0db21d8c8b5117a22a44578ab911490db6158801923c205141da858f0b1a17242e785b505ba008c268820d046e11ac7d18801055e0a8c12d853f094633e41f0852b175e3f741b684490b890db621f8429032e0ec44df8f531a8233c439187a90c62347c1e88e3b06da3892318c6ff19ed14ae21a852b06c114fe23583b100e21dc436d93470c62065c21e8d410f4a4a2467887251ebe14fc37f8d1f15e62c4455080bd118e3eb446146ff9b1e0e246c246dba6c23b1235ac06321cd18de24985c48c6323ec3a48f068abb3f247e244d1803e0066158825f003111665f883b3035e069c0da92f5267d10be7268c8b045a36da16dc30714010b2e2f7903a8277108c1f0842f0d69006615780190b6a0a8c12d813b041a0bbc12190870596351421e88ad1eea253c30042cb83d2421c10685cf0046163c2c693550b6a49dc0088459077e0e7c821927b04163f7421f82db059622b405e88d512e625d4870895085b7418c1f88f3d21fa2e7c29a908f05b6077c880872324e63dac3d48aa71e4633441a08f0088b349dc009801120c6421c10685cf0b6a0ed44008459059622b4253c0bd12b511661f88f3d21fa2e7c29a82db22021164131908f03be1c8c39380070e8e3214077828e88b349ec894820a85b70b6c0778c6f1946316422ac4f916250b6e40788bc82770abc12d82a30032173c011858f0b1a4d5417b82db02750f8621384a708450b6e2c78279057216d456482db126e0f8444e42db95923cf45cf919518de328c7738c58827700642c7858d0046173c9aa82f70c62) (ReplayFast.packedGroup 6 0x29640048a531142211450f490b81b2292406180c11ea2242c96e844b092537360d88dc71559365631d8909001227ac52a86bf147214dc6ca8c51140a4284813880d03d21fd44fc8593114216f2628c0d903ea0bbc88b89f904f606c46284d95947224240048e09135a156c03f8ecf19b641b417b4be19aa23cac1c68f14976f0e3c73943f597c22edc6ce83f51b2929ee1218fb3049123fe0ad816114f50fb627c88fe801b00341f6409b801a026a27bc00d09ed1c76006871c974b00345d24605801a18121b0c00d06c10b2e00682ca931f00344c7427f801a09fa4dfc00d137d0a8600682a0961b0034586408f801a023a5a3c00d168d1ef600687bc91f7003447d41f3801a07ca290c00d0a410c0e00683028db7003436d4459801a1162050c00d014124660068918934300344d04adf801a2b7a055c00d015536de0068eb6869300341a444df801a137a0dec00d037936a600690d2884b00342124da5801a4d1a6cfc00d227936260068f409b03003485a492d801a24b26bec00d273d046600681188ca300343284657801a195a6aac00d216d2ec60068bb0824300340904a07801a281a042c00d0109128e00684a29a8f00349b04a0b801a282a6a1c00d26c9350600691a89a6f003499e4d2f801a3602695c00d2651349e0068dd09a3f003489d45e3801a178a57ac00d15e9034600680d09a3300347e34a9f801a2a7a68bc00d1ef130ae0068c2a9833003460c4c05801a3012555c00d155517b600685ec904b00344124d13a1f20f648e54a8980f22412238c519223511b600682771f8d119e233846d08e22a242418a869a17120c0e290f31f4a427a550c401154133f67f98c25801a47c46124cf1802a04dc8da4ce99a8a3e7266bcd5720ad33368f989b8959b346456689a886df00341b74cc7802600844ed4c0f8026303a645c4ef1a552f2600485b117923144642c1b104812e4e3e6870f0f961d945c9909e98f718449ad4c618cca153c9044c158cc215a2607c0212259276e4ed8b9c980314048094be9803e2b225ddd1c3077917ee0a185fa97273f6484a42f9874e0be25b5d2951a892d8e0d783ab08c52d2e00684ff0b9a20b417e856f16963a3257fc4db10964c22550c3ff1b3928561ab8a149407140491e49758ae20edc5bd8ba11491247e8ac8443102e04943b293d3056d22865c98a58902336a46ea4073801a012403947df83ee3bea3bbc6592461087e52b821f12111da627a84ef1d151d665dd83c68dcb041c8d346778e521fb44ba46239406241a0d5c5110355167e5bb8aa111a5150e004851489db014c01984ed0a220d6c2a1456180120244037451382c22622286c51f123d13de5b58664887b03bc44942c1887a2282137c2b924dd014627885db005e13dc4618fbf0cf219dc3ba80510eed075e1d38fa0819b188c388870d0eb21f6c28982c0813700242ad80a080a31b945b181c10e9a2eb40b88bab0bb604240eb8405007a0c3c06683010aca1c8402888110a1a3572028c05101361b32066c61f060e050408481d7007a0c3c3b4876d0ece1d6440481a10fbe2bfc85080cd0a1a16dc2b0826f0b3d07560b8915910462ca441081d500a20682243c487138d159e0858566806b00d4017803d1875204697f881121412f865db840307ee3c9a5edc9f513720a0c45e4bcd90fa3b2c2008f2c959700345e644f789ee351a041c35900aa020a4f0c8391b2d158e6948cb502c227821f0c3e121a110a635f8ea4854b2b2c20483330026005415243d39e260e3c6a7833b9e260e1c19d8eee86df1c748e64229845245d219dcbdb06760cf46cc433b97b64614798833b1e461024844433b9bea3c4c3a583fd06de1764085803b03a20c4c3ad85630e46142c3d486cd07a6013c214833b06a23c1a5edcf1307163ca24c4d175001626224a5c00113111c76089871d0d151d2e4a592d08d5f173493c44e383b61d2a14dc6af05350f7600a83dc87c7138c1f146fb801a1bea035c6ad00d52e2613b9096843b087463d406580ca443a5c2c1b10121258e2c7896289ab0c4c76e4203841213540ec84c91bd2080a0dbc1b71fe928f67de8f0a91af13747e9435395520d4a1afd35706bd218e3428ee087c713541f147a183b63afa2eeca4512b6122c2ee895a8e5f073424692528bbb06fc0048a410b121aec48281c113ce166418488631436235c33681710886208c41088170fde04a405d872f0eca4a448a08a3f076e28dc24e8b890bba1f7a0ccc6c70cca2b3c9a7419183320642239c48304e743cc42287550f9a1604125870f1a8609820dfca4513ce06fc3d08a3f04e60ed451e8a3708e62e1450d47a192b622b48799077143509ce3d081bf0d92008c45689e712b6286c24580bd03862e3450b82650e221c343ac8bdb1662290c35c88230b0221bc1da8f3b0a9a151c51b903b04e64cea5edc7a1037e008c89b855105ea016a5e7c52d04912eee2d283bc8d370c1c35c861f0d352e96023807294fb1afc35d8a7c96ef07040e1888c96e729cc24189668b23258c2c84b518ab649649354b3d81b22bba292c439086e14941a74b3995d60512360ca430d8228fa07ac1cb210a03d2589c3f121912c361f8819707db463c22384db015a0fb45a88bda960f0e9c5d747d38fa6411a57dc3a717410d862b8844716ee283c01083ed06c213342e7917e95c3)))) (q (q (ReplayFast.packedGroup 6 0x2c0c1c4839317f90d1605f8deb160504ee09d869f06890f3e15a800e81a320bc23b84b5096603446974355905a308a0cfc395184502fe05f8bd1033e2c0c0078507065610548b38ad7182e30741c6835917ee0bec5f343478932125c54e8987017a233c00492bf153502fe0078bd10a0e02fc1a3832b04c231dc28f860b20050d1e2e692cc817f003c5e8850716060d1c05f8c030b9a48e417e856f26624b9a05fc00f02f202fa1a3c00f08360d1c0bc838d166d0d1e0078179068e0fc4207838d181a4a643d68793071e15ac616825b17010d1e95b800e868b1a7468942ff8b9a002400c8240854f13fc2e8933102ce15620f2c3a700c636520cfcbd103ca067a118c8fb25920a9a0cfcb03001e141c0bc832b1eb2468400b819f1666060460b419f801e05e4283849d0932126c24b896d12e625bc4b8819f068e0bec93441e5801e106c5e841958bc2043c1eb412f86aa1cdc58d40378ade4cc2007c037160604bc024929b025e0124196812f001e079420481951846305c1c58bf704622db456b4231825e0bec5f3850f001e308c24e834106b23dac3f18057172d0796097903903ca30749498c2883cb2af456b4195825e40e460e412f832a2f440978391182d06565e88195185208c456b8033068a2ccc0f282ff1fe2230c6058775088e3dac7d78055074e2f9a17fc35706b62f9c17f8c1c868b2b5c019800f18460f3c1ab835b17ce307428e838717ee32841d3810106890f3e0078c2318523fc4605840d001a066a1b8c033007a2aea1a2c82f26a10bfe1d383bf105e0ef425a80d084632af40ca41e5801e308c0cdc38717ed06565818037825e0e540978037068a305c1cb812e817f0e5c5fe40938822490a01bcbd105fe066c0978c29006e2fcc1e787b30e5a0e5c5fe833d16561d6c5a9403797a20bfc0cd812f18520bec05f803703ca024c0ca849b092e0dc20cacc0b086e10d40ca81ad0d4e117c19e8b3281270bec0cf809283cb126c80d90c3088230441188ad0833f442c34f813a8127003c09780b7132e126c1da83b7012623342c488ca8127126c05e89850b12260a01bc49d0932126c24b8037151e2a041da8a910b122a4a01bc2fb093a126404980371242126417d8093076e223c05e88d8806f302c2ec83cf0f661cb421b8435034a1a7c31984b9067a065458a8b27006e07943ab824f164208346608b16832b0f3c3d9872d0eb62d6a05fc7890f0a1cb47b183cf072e02fc606875b067a2cba049c6f10932125c53c8a1925922a74494869717ce024c3c487850e5a3d8c3ab83cf16ad024e1718195033e1a3424d824f0126448c8bb90ec86e32a644c08589017a2a5400488c885ff0e3c097419b98520fc40cd82ff25424ad49218bd285ff04bc61482ff06e20d165e882a506890dc618f83f109264acc1a2c38f17ed0bfe17f839517a10bfe1f884411815093e24e849b068908c68bb8be2833730a41ff83f12552490c5e8412f801e308a05fcb5316be0a945ab400f9852097c5cb80bf001e15c417d92770026200497c801720c604bc2829167033637a411883b522fd08c624d8497119203bc56b419b801245fa097c50522ce2ad417d8af90ae2126c8b18ae515d21d6c3918f6b22ee1efc585400f84be2c0c5fb80bf18522e5c83192770a0a459c1c6812f001e2b442048ada825f0e348b1906307e204bc6058409182d04be04c849d09320f3c3d987ad0e5a1e4c2b58371097a04bc58a8225171d04be3ad825b168102fe2268bbd1796307405f89d7172e0e241c9825b179611341fc85811852127424b82310c8a128c0978b5316be2d3c2b883a706f6198c53f848d150904be322839300721a4c0cd868d1bca04bc77e87230e52131400387ed097e1a0440b876505fe093c5be40bf9796275c22683f9172e160461481950d1a2f5c5d984eb0462191412d8b4916e200dc6f2812f012e1c8c39484c50986001c3f6824d049e1df425f8287017e122c48f4bcb8f7e2e5c4eb844d185215c42b98dfb17662f2c5b8856b1bce1e526fdc57113ae37ae1c48bf69bd333e488549d784be2c0a251c35513ae464222cc393182d113646381448597128c165844d20761124294845887f3097c61483f917a1379e3968b491bcb13e41118b8e87f34a8458183f907e20e245fb836118151cde39b91909ba31b1c86e4dcd86aa46424f7c9b3050627ba6cac3bd08ee12cc697433f8a3a06c42e683c7230649ac11e8e392289015624e849b00aa0d5c19f4d8b844a078a22cc6f108b136263458ff2994b46dc6528ef08f471e8c7764cc3801243a2627c1b1234a350a613cf471fae3eaa59fc5ed056d2b1e26584db0ae6281c811477d8c8a1df45634a518d92174a523c0d1069927764ee8c2704c601da4fcc8490aa22a8a4f5c7730c4e25ea485d07b1fd122860688aa890d705347d548698b56446a3dcc119056d1d9e15889c88e871aec89a436b8b12063219bc009036227242ad428b81b247944fc8b3f1b123d6a03bc8a1076e365452b890913d6214c4508a3912be291c4858a5105160cdc7db86c7039a21ac434800900ee3aca145c9090286036430b86ad189e3dc43dc8a1f04961d9c84a8a5880ef01dc0d88dc70cc901de73680d901d2469466180c11f6a01fc03b80751aaa362c1458eff024e0dac3a1490b8d8e0734004862b1b9a242c75948a192be) (ReplayFast.packedGroup 6 0x2b7c2468d8887f31544106810b100a246c2f183f115e50a560b0807b1d6a285475e41658ba2115c2a88b3100120e8c2a3820b16ca0a542a690410b9a05942578594852b00241d191e50aa21534820823b0a8e3e847d78f7b0ca2136c223827f26024dea0b2c5b508ae00241d185470416098c10691e5047631942e6818d09ea02348ed8b8b0e4e1d1c14785d10aa22cc42a6904107f601ec48981650bc60fc42058af3021610020b2cc6523b642ec00480230b6a246c4028401232e13942af858b0bfa1b94579408d852a461c04685510a9a41042e691d50aa2059425785cd011a0a548c3816503ea1774857429582ca02342a685cd04c204dc09a8a670bba474419787c482cb05948c3808d0476173410684cf014e4a542da90ff031a319455f87570e4e1d1c14782631245029e3009295014e06320b2c5cd0a9a08ec2a89041011a151c0b2829503ea09848e8832f099d0a7e61f914719910a562e6808d04c215442a38009004604d409b85d10b961f845338ac7244d0596004802307f20a545d1829f12aa04dc15491c702ca48344e987e0853f32bc75e8357065e3ad214ac0090046166c8f285a507f201b48d18cc71c31029e1ca8abe811b00241d1800920ea15442a690410476028c053827f0dbe02342cd829f0572029c2e680a3208a08ec10683f120720a5410683f6852b02a40c68c650bf21c8c3a682a907f62f7c14a84019dd60e1c78743fb8b7633221fbc5dd1f890a7e053854d0b9a002401180a9164a029404685512082151c14f84db0be628b40d285cb014615342a38009004617446a0429f853e2072046c5510a9a410411d808d034e044c1fb80a704fe0fe61548fba87ef002483a411380120e8a046c0470aa21534820823b0a8e002401183f7035a06bc08980a50272477c014808d1b3d0fde02380090046347c1fb80a3014e30ac0a9827e87ef347c7a8901f00524b747dd8117180a039429243d7a33a26da10cc2250432357a163c2c7059e08fa1e7c38d072e333a179c2f3047d0f0e27f81670aad0e16337820686e30b3c2938209003a345a07ac0c901e90d5613188531aad0d1e120824900c245ca006c00d11fd0d16006869a819b00340664051801a01420eac00d03a90c9e00686e0859700346ae42ad801a1c6a0d0c00d034108ae00686d8833f003438c419b801a1f720cac00d0fb5063e2e583c2825f13fc79f40bf9a8a177204fd0430bd1017e02f90e680cf21f45e68aa11b2d015665287a2804b0024011858d00321aba007c4ff183e1392006c19f00aa0c9c05f819518460034004838717ee0e8c1df400d832a308c04f8c17064e0154007812f001a102c03383a70335003604f8c17001e0c9c02a812f001a019c012849480cf0c9c02a851d23824a7a012c09f182e003c02a865500ce4cc4193851d09fe0edc0118024801b027c0ca8c23070e0032033c09f182e0c9c02a800f217e0eb403383bd253e3d6c25a85e708163b5c0c7419580aa2d2c007409f85960c9a02ac05517ce08ac04f8071001e067c1a28bbd16b64e94605813316660ab45d4883b235a06521a2cb5b001e179c04f819f006608ac03893a5068a307460b835b081600341c38c230a062dd431d883b215a1c8c2858f6d200e15ac5be4345833e0b2e05f838507222fdc57d8c22849f058408583f722e908ae0cf809f001e30745ad822b18160b2c127422b801e08ac127c2b3166508ae18f903307e210040068387089a308a04fc19f04562b5c19380bf008203fc924823716d22e5c5ad824f0f22027a193c05517cd08ae5de8ad7033e30745ad822b049e4a343ca424f817e01545f38aa7049e2fda0cfc00f17a2141c0cf4303a692421a165c3fb253a20620cfc0bf1f122f42097c4ff0a3a154a02ac12f060601540078c1d166637343c48b5b0e5a0acc5788bbc825f0c0c02a819f017e302c60e8dcd025e1e0c1f884010f260034127c3870ad6308c12e8b7c806f13745f6803680ab02fc12f8054806f2d0c27f926b006e139202acc2300aa06c43bf80be80ab093c1a28bd109e60e441f882cb033e003c1a38371064e1dd47b5805515a2102c56d4347801e10642098c0c868b093c5e883870722067c605800d817e305c0068bf68607093c5e842cb849e2f441ab8ad6849f003c283819f017e3cfc2078c0a833f02fc007915317a202fc0cf83f107f60dbc599419f833e4a640ca800f16660ab45d4419f8f561d3c02a824f1b9a2b5c5b4880f183902fe58180bf079e0d141818be7033e2ccc1fd812f183a0e543ec8c22833f003c1a2840d033e12d41658c0a8607067c1a283a701a21032165c447015a0c0a0cfc0bf0932125c1658a790642126424b82cb150e126424b82cb14f202fc581839306aa126424b849d05962a0c1d3849b151e2c0c0078c1708164b241a387d9033d0d56165849107ad0b2e208840d017e2c0c007849b092e0e5405e83550b6a002444383f9059623221aac3bd160602fc1ca800f068a0dcc1aa4411881a02fc581800f0d32127424d8497130225e441e839508222254004898b11b625cc190897d0816432c4a99203131a1834964880315720e9c7bb441181d20f1c58180bf072a125c41e849d12f2126c4c0840d001e0b2e61185a50a06173c2e6858d059510365818459017d0fe624e849712f202f4462419f817e067c58143d7817e)) (q (ReplayFast.packedGroup 6 0x3f141f885e280d700142a685cd041a3a0468e8dbf215e0e3c1cb8757065e406c7398e7d0e4635cc1f882a5082a1ea473c83d51d0500162a685510b9a151c00480230a5a0014232808d05ba08e409b814904c201ac19a859f18ee04cc248903b099e131c3ce831f0c2e0d743c687d1101a12ac536819f8ed6192a099c5cd026e0984046823918ee01ac2a683b515520044073cf59099d01ae0cf80e704c6173409b8261049605240468239047a00142328551166215342a3800900460ac41778c77099e1e0400990a504ae17449b48a07086e06b40358463037a04cc03d85fe837b098c1d8419f8b9a04dc13080050fce133c204901a81cf173409b8261011a08e40028551166215342a380090046039c1da8491207631dc26783b3035e131a073c5cd026e09847bd84cf203608342e6808d047a04dc1308f7b099e1e0400480e71e7a08e400285511662102420a81bd26e6067c8d980ef114906f62e6813704c23dec2678781002a004c00281bf001206f41de920b091a05ec96e41bf801212d40e741bd8b9a04dc1308f7b011a08e40028551166215342a3800900461b8c27282b1037a1244420894e837b002401185470a9a023411c86e309ca173409b82611ef608f40738f3d0aa22cc410685b50d92465c6a38781033e46cc077828f0e8a1c940ef8ac4833f34246888d51187e34f427a80530f31052609b808d047217340de8551037e1b241da808d047200142328b310a9a151c00480230bba4dcc371863f1efe167c272835f018e06bc8cb85ed08c64dbc16d814912b628ac0cf822b0f8e1c348aa88c1117e2e0c45541bf811a08e41de90d90bb906f663b8260826f023411c82591dee00241d1854d1f12039c00282b1054617742cf8137155245c40b2c3b51f9d04de2e6854d1f1224ec05b80e7011a08f416e800508ca15445988547041a31940c685d103c21ca43f691db02ca3a5448d84a10b0a04da0b2c00900460fc40cb8b0d0926465c81d885a826f0784391874d0e5a07443d781091622177c48d86790bb62eb45d58305213e050409b80cd0e3d04de18783111dbd039e157808c81bf0be41df83a7002200740a883bd105e12d40de408d8aa22cc42e8808d183e039a046c0df0ba202342a88b31167e039a046c54d1f120024046877f00dd039e00280df026e15347c48551166217342a380090046139412c857f207612441da877f01ce08fa09bc5d10a9a3e242a88b31157a08fc0b283ab0b9a08fc054863d26d215341da80090746008c12c827f0bd6124206fc1bf0b9a09840028551166215342a380090046125412785d1077a0b1c0468137026a01bc63b80df01150b1e6a38a8a849f002401185470a9a06fc0028491207612542a88b3116ce1e041978415002a0adc2e89369058e345a0dfc5cd04c200142a88b310a9a1b240df848d049e2d9c3c0832f1f96005415b8d17058e2462127c5cd076a27ea0dfc5cd076a09847bd901b099d04ce48688fd219e241a002c20d0b9a04cc5b390390a9a0cbc3c0802b20360fc412785471286001411c83e5002616d47cf81bf1e22378c49141bf837e0e5c0ef84f51aa61ca433d87ed094210321f2c2a31d56366c6fb8f2b1aa211547994005865e16d415b90c70abe0a540df80051b360e5c67b400587ca001469c8161072e3b420dfcdf7072e3422002c1df15e61cac00586fd025a00140df8d50852b365c7668cd91e5637cc8b2816109ea2622127c13320362d9c2a6832f207217342a3820d081e182c1588295049d0fe60b08ecc87cb348461f424f87ca0a7c5f08f9f158613d47878f11049e363a099c1330562173415d8009026608e416e85510a5a0bbc1578067084e104c0548de30bba295c48488b1038e01ec52c83f9140904ce0048411026610b420941338b9a0154099844d082201bc04685511662151c00480230ba24a540b2800f20860dcc20c83a30d16082c5b7841e883315442f1413380de0234099854d0b9a151c1068009004616d420c84e51b0a3bb46ee8ef11de6157c01d867b0b1504ce0048133011a01bc3bf841082670024099842700ce008c2a3854d0832139422b85cd00aa0aec1de83a708b226c466c8df32152443222cc0090efd115e2e68009076a0594037877f152e206a20cc5511662174459f41338b9a151c0048411083211341d184570266136c2f285e700aa3e843f2904308be082c0d6902c88af0ed40b24133889a04cc82183bc8267002420884190746151c10585dd0826002401185470a9a139420885cd08321a2c11d83bd252a0dcc5b78c65031a476c1f783910ee204cc66c444d84b2104220cc41100de1734004842d00a9104e2e680548823173415d440d8b1613142af8603218e3ab21eac5d907aa10fc24844018062314a1fdce7b01de352a1fcc6b91a610a56801826082670d5c0998f0282cb039c0b241bf8916162a0b2c4570ba21544598808d0a9a410411d85cd0a8e083402a91e5001216d40548f7b0ca20dfc1de855f09721a2c1d180c50346069c01590b1208a09fc0df8b6f059e063463291db1b4a162c27a83f11d2a1ebc08482951622122c66c40e788ae47942e88551166215342a38009077a0e8c25a816503ea2dbc0df840d07f202a4417865101ce0b4496e43f98476319410685cd031a13d404691db0aa2153482083fb08020a541fc440da32e) (q (ReplayFast.packedGroup 6 0x3d741ea83d984b232221eac29909fe001409183c508760aa46ef937d1c12000a091c12307aa0f64316861112f50f561ea85450a96002401185a727be40ec334865926e6048c2e68113000a1b14130824b0af6403426f91971b8e0bc42cf82af080a351c21083b51eb2119425a8ba707ca2984063830722121042180c17103421db41804411881a104c4cd8410860f0c1c18289fc882724e449f90cf126510464d181a1055a1db405e830111311036468888b11de2e34470440587aa15142a580090046169c9ef903b26e61b1426f8bba87cb367c104412387aa152c36285a70012008c1f2937327be1514002840515aa15ec80691970ca640ec48c927f0b9a044c1578123041200446cf8333125a073c25a881a8247007c14081af02463b0480d804c880b0bc41f2c3d50a8a00141ec862d12f636048228ef705560b5a1ecc3d50a96151400285a715aa360418c825326550f5636290310b4e163400480230d8a14543574151887210d40a88aa88793112422888a108690f0e20490c2877716e41e943b19bae340c1c68dd2875b044c42740379daa00da19fc51d067e412c93593310bca00da1bbd0c714590a9e00282a686bf08ac56e435d8a5a0d3e1908362807300e4019803f186d0d2e7c381fd0e650cd64b088fc858b34044dc42b3a31226ca156d0bd0559080e7338f651cbd062e4f788b683133d4c558845282df31647fc8cd082db49046b9416b800a090a094c2030d11013e16d8101001206c415982c7066e1dcc42e80fb176a02dc14582570d52030c06083bd1f2a16c41d684d5058a17748488b1d1e3e3c6491b87870f9a1c3c0c4881502de062c0b5816d13ba04940948d371ea2109452f8fab009e3194884909a858b095c1de83ad03620acc163828b01d243fc16242db8516002416d85a907520c4673a84ce858f095c7ab800905160b6c2d483a91cea133c0ec8101058e34dc68f8d4302963eaa163c2c703620acc4e4820d23fa076414585190d5a029406183c904160c445f783f126b6033c3db43118d5a076416380a5056600240d889c90d42030c1e48c1507750b6e12b83bc858f095c7ab80090ab6146459a81d9202a44cc2d942b384ae0acc2d483bc856706c400486a90d420f0c91890db08e10a2e12b81b1001248bc90d828b0eee436c90d83bd0b520aca145c1b10012486c91786a10d5a0b6a12bc1b10012073412b81cd076e1a8400482c70622097c19a91e50696472414584b8869706c419bc9c9047d0cd618880c1018603ec16381cd076e146435681b100120cdc9ad92f30ab615a490c89ff047e098c0fb8335161e0c3a19bc31101f60edc16381b10012272419b885d0ee6472416a8263055e0cd60e6833500ee35f4762433587e234340cb4311858e07341db86a10d5a06c400491a52392486416dc9c90cc10b1e35486a10d5a00241e1923123da0edc0e680090d4212e43bb84ff0d520f0c17e82db01f60c44061801d058e2f243ef42c7836200243bb86a90d420f0c28c83b7039a12e416384ff05fa0b6c07d8fb5066a17746c18904866b08340d880e921fe063463281bf09ea078c39387470522162452c896b23d22452188c0090eee06c435486a1078647d428c84ff05fa1ab41878015004235544a384ba85b714640d8800905b50c3e0048fab05b7469491085b285ab497c619815110d50b1e350834f06963d6c00e840b1dae372a12bd22f2436095c32c89c88567146435086ad245e318480d4257a4a63f2c9ad424f8cae0ddc36383bc8227044c012800525b20bd408941bf98ca00ec8ed4113849e044c01286c50012008c86293890a9640e42e581bf10962bfc2b081e70cae15e41d590030c5a3dc49df41e787662fc482d41bf8012008c127802527120ef42e590390a96431412b81bf1b020a9c81d83bd0b9640e400483a30926079c318806f034e09fe7b89064837f002401180252712451431681bf1ef6105c216806e84af093c12b90390ac2002430886c50cc20c641d1862d1a55095e12780251465093e0128da3003e0bc40898009004615142a590390b964f7c32c903b04ae0abc12c849315aa019c4fc824e84af19649ef801f05e20abc1f8800900461514362863b1a8e108c80691810af62b5412785dd1d2a31948ed8f671235093e87f93c283af00946d141bf8a96009412c82d4829307fc4e641138012044c3bf86c5037e052400285cb055e04820a4c6c50012044c0a4865d0566016a0dfd039083619740a4c3a30379044e01290c50012044c1da89248227009486281130d8a0024011875910e2456c2a5903903ae048432c93df084e40ec24841218d8a01bc0a4806d0d4e0482089c1130d8a06f40df865d0562016a0dfc1130d8a06f485f936904b206fc8448009004600142a2854b1552079c81d8149078a0ed4247865900ce212474941d7808249220dfc65703ad06f6353862b0a4105262a580050d8a01bc33081379a3209e2099c3d90921023602e83b280d735942028df8800b00142e6806b1d0239f41c883971cc240e468e406b80d60234246813300d600142e68e81215e0ed468e838f0f021ac4739413380d600142a685cd1f120c6c1da8fae811b00142a885cd0a8e0834004802320360c6c85780df157a328487f85e31ee901ae002854d0aa21734106800900d63e2418d83bd074e1dfc65090ff1eea) (ReplayFast.packedGroup 6 0x1a40da81a5035a003c166811904fd003e007833109fe3df40888d7f00d206d40d281ad0a3e053460282070572054c0a5820d000a4204017812f020a0cd44fc83af025634e421e8cae805f32347228db91caa00bc12281de829b3df40da851f03b205340328ea308da21a47b8414d801e13fc28f8335037a0552007c069034a06b40078153029a09fe93781551a85003e0d28069001e49bc0d68d4309fe06d457784db0a3e076488d8334801f13fc0d6851f03b2052c007827f1efa0694034880f029613fc088851f03b20a54975828b2266446c2d5856d061e27e472b428b89fe0a543508f7d0a3e07641459208852b147c19a428b80d23df428f85ab040e395c63d80ce84ff179c1a1840b07de13942ba91dc801f13fc28f800f0caa0cd2118c06520c9003e16893690a3e0764007857b0cae13fc81d856f183e052c0348f7d036a08c457782611f5609fc1f88493035109fe00284ff066a395c3088aa28463076428f82d126d2003c2bd8069036a09fa0b3c00520ca3df4032411180d204448328f7d00ca3df4088851f0006155a088c28b047604447be919b04623b4c6578eb502ce3af41ab81550bb908c68cd823b041a044403481d9046200a40238f7d052a32ba118d19b051608ec08880691efa06d40d282a70df60bac1188caf1d6a3af41ab85dc846308ec0028069034a0764821823107810bae428859a854f17dc8cd823b000a01a47be81b5034a147c0828d2d054e32a4423838924d62f0465680b308b10a9e7be820d23360a5675a8f7d1a5a147c0ec839307120a541ab8ecd1d86037c75e42959efa34b41ca8389072617dc7688da71d9a3b0c1f8836124c90a2e7be8e5684633eac8d241bd836a06940d6801500420ccc5ee895c82cf13fc00280690a3e154c8b892611f3610da0aac51f09fe00142a98069036a07640fa8aef02ce055421b85e70461059e27f846d0c0e04ee1aa8f7082670cec6d0412d807e312201ec03d0076315a06dc48d0275020626984cb0669000609680db0ba2172c0028081000214047ac8013065640e40328261214a47645fc89eb19e104b606d85cb010200042808f59002640e4153806527b9036e099812d01b61b1c280832b01023d6400b91672072152490484db0516059c0de81cd209e2f14627817920a906f62808f59002e020409680db0d8e0cac2a4920909b60a2c0b3801107820a5418c866108b22fe40de900317e2082a14ac5011b9e04b2145c5011eb2005c1458b2282cf02042809167047d04ce0408501065604b406d8f59002e405480b91ea81b700042809039078e0ef406d8133202a1a8c851922c82670f1c1de804f025a0204000850106560fc47ac801722ce0cbc81c820d0a922f141308d8102661f4c41c82951cf904ce1e3826122ce30cc1de820d01d218ec19583f11eb200ac008832f0812200c1a8886120061d4c2ea843f026617fc0b382eb20320f92175d16d09ea144c6ce41679da645b46ea41339bee17fc7998ed11b360fb4792412d825a020600085011eb2004c81c800b066a410426985190102409483540818a02002c19a85d102ce001428d904100023d6400990390546098485290f505ed002e00085011eb2004c81c826100164f7c2e582f52435002e35490a5024644ac812400195561404000832b0b9a00dc7ac801708ae2d0c91c92cd089a4b9a000c5010656173419780011eb2005c22b801122ce40e428e9171066a13943158e010d8e0f1c61990f9087204cc4f040018a023d6400b845716860cac2e6803707e200ac0089167065e40e40058c0924722aac966914d17da0834973863b1ff611348b88aa90c56410c8a283c701d230cc19b90f90872082c099883905720ec463882eb0ec61bf43738001010111362268864825b14048b3924e8017002c2808f5908ae0cac2e68037207248e455592cd17da4b9c096844da28a18b4678412da2ce3d6400b832b078e2f1408d883909223362005c5011eb2005c22b8b430656173401b83f10022459c81c844d044a302491c8aab259a45345f692e70ade08fc22c80e9178a415c08d820b0c5a451441c849107f2262457984f9001604b46ac444d88aa113222bc5cd1da91136280832b0b9a00dc1f88f590022459c197844d08ae487c39586fd181248e4555914d25ce15bc11f8d83129603a422cc3c70782451436390430c5a45ca22bc5cd041a084c3518e0a88ab13e4226c5cd006e3a0a21bd1a308da421a216c3850d1110961e98f34883f07440178fb90e461cac36686fd00ea000220ccc6919d6380c79c8e8f1c8638bc018805304ca322a20bd211082b052c8b444139e3e1c5c848441184be2f121eac4fd04910cd62ac80050aa506be19a8a2681cb166c11f40a798fa3f5a032c5d1000a007c0d785cd07aa06bc00480a701ca01948cd806e814f00140918f7f1802096400290130b9a00240018f9d10f6029c26743d58012411413081a7036a2e920d7c3d5056e00145c281af024613fc002884e835f0f542e680050246169c280903918024a14984855904c20a0486c8167035e3dec15b916f02f2103c9a643d5800a169c1ea84051a2e005400e926f0f0201ba202c00517090f560028b8507a90f966b28df10ace37e21eac0050246169c0048023250a0f54140806f036a14046d743d5800a048c2d3901318020b3416793690532))))) (q (q (q (ReplayFast.packedGroup 6 0x344848a3912be01ec0a0817102c60c9c38180eb0e1e060a006c1f105ce0acc14482eb060e153c2cf82ed120a256c0b8800d030a0c9c0758c3a801b03b4077800c85db0a2431d830b00f603bc17687610e52077c684430b8a5a0a2431d830b05da0c3e3b0872903be31ba185c14102c61c1c3c6834e830b05040b187030e1e05c419380c701d62bbc0c2860907fe311a175c59f24de26f4711893521b201ec0b889ab01960c9a159c289049226f471189dd126a01ec0a08eb105662ab47db8d4485cf167c1738a1b143e22a44fe88fd028201ec0b187070f1a092450d88fd00f60d72173c30b133909fe10482af0022005c0098e190086012c023812504fe092492784fd04c2167c12582d109ae087c967848921d606ba168c2af00050af61df881a84ff09fc0f890d9078109fe7a6855b137a204c23d4209855e004400b8043009601bc14a820905520ad413f820f24de3d349c482a684ff3eec13f862d12f509fe037859b00063e740178d448413010c1578295009601bc00b858f04120af4427827f0402402c81681b511a90af600b858d055e1aba104c043055e0a54025806f0022083c93782091e9a149c15382b50cbd0a9e409847b13510a56002824885173dec40d427f9c1e02fa12ec76f0f4d091e8d180be848b0f5419a420fa0fa2dfa0f8cdc3049208fc28f820a83df10dc6e840399b8e1f0a016c039057a31ac0168d0483db1b141da887083cb304c2d485ad20990766173803b1a0d075600f881305ba1f0c81086631fd24adc1de8d45155a1b1c60c41bd882e2e620dcc62d132906de24a82ba82cf2c3c37d8f4902090576002886e82af14dc21241558382053635d8589233d052e7008590825f12a42c487d6824f0e4464d41219ef615f41a4411192ae000a06fcaf7168a1c8a04ec677243d026627f8334811b018c04640978b9a302202cc03f1785015e2df86f71c39000e02b8caf0006459c72b8dd500ae32bc0018eb5012e34b48ea90f107123b0c2b881e51d7a14fc02c85b50b9a1cec767409780ae2af4657405980ae32bc001809922ce3ad41e0805907960e9c7618389037234b202cc00300ae32bc04c91671d6a025c768832506460f044e7833f1c2e3af402c85171cae43645c38dd5013a45345ac409980ae32bc001809922ce3ad204cc003012e3b4404c8d2d071245fc761409984ba375472b8e351566177439182632086001c3ff8ba11d85025e18f8057195e160455e91d480af037c04b80571d9e01c40018099000a0eb204cc00300e2015c76780df0222493c75a8ed1070e3b0c04c8ebd0a3a4a5411f85568133375406f8eb502223b4427d8071143a0d5c50a80e90131044612f809681bf015c0008ece8133025c02b8ecf070e0e447618ecd01522ed4650863d1afe4cc48f78ed2812f015c76780df0b9a37540388889143a025c85c91f500023ad427d8a1501323af204bcd2d022238d404b8071143a395c6ea802d00ae3b3c28e851f0672385c5ac81f08223096c06fc0571d9e00048ea40998a3a3ad469690f10712037c761405781323b4402b8e170a5a01c46ea93a50172044475a8b9b070e0482088c0991da2000c7c48d2d071e044476141219d7a4a5476140998b0214b4038800301323e246968249024d026675a8dd500ae385c05c87231ed6026476192951d7a07bc2158fb1068102666ea80b90e46001c296807100ae385c1c48d2d04ba395c12488331c6a3af43ff883703dd015e02b81211da207a42968071048e02640a540579d8614440978e5702963b4427480570fd21cb40f68dd4829737540388e5700a613bc368820f11122bac75a412f86b20d6c75e82fb1d6904862968071070e3ad40018f890241049e7678099195e000c7688f59024e004c6ea8ec3074a200405c8ebd073e31e2093cecf195e375405c872309de4e940018ed1071a3b3481f8d7f062600b404c8bb90656324c93988e507e2198c7698ec902ba055c8c989c502162bdc32081d5133d048669687fb195e3b3c696811185f61a9475e409982420444097814b1a5a32bc76783591d7a0bec76183130132053476984eb02aa3b448b19063159222246ea8d7f07e2222c20f81270dd105567678111195e0d6475e82fb1d86052c7d4414d8222052c6968caf1d9e0d6475e82fb1d8605e41c68ecc82430004088ccaf00063ad41ab835b02223af476785cb0242213a0a5ccaf0006052c75a835b02220eb4767414b80063e22097c003025e3e24696412f995e000476783591d7a0bec761838f1da2096c71a8dd500063d640088caf00023b3c1ac80b91d7a1c8c17d90bf000e3b0c24f87ff1c1e20c2088c00306ae0d6c75e923d1d9d00be0028230801f069400781111efa06d43dc814d005e04bc0078f7d0222052a0a6c2cd001e04447be82b6825f01a40b3402f8c7600bc007811100d23df40da81a5035a0adc166811924b6469c8c085d50be2374424a812f0c6a117c233412f9afe125422f812f08ce00ec6eb412f88be119c6eb916d1db100be007811100d23df428f802f1f4e0822017c00f02223df40da81a5000a04bc01781f5056e04640a5c569234d00be0078f7d022206940d6851f005d04be00781111efa147c09780010a9e003c08880691efa06d40d281f515de189c4c88319036d04be0d281ad005f3e9c602400f801e184427f8294801f) (ReplayFast.packedGroup 6 0x90412d83030362007c120808701fa00240cc88d7077902ae07f884d0a5602ec20581b105621d2400f86210c16184c1f684d30a5207e447d80aa87db06c43a4801f0c42021c27283ed167a082a1f6c1b10e92007c88b8f8b09222b8c1de40bb909a03fc1f683b701750fb60d882b1003e188415a884d01fe206c1de801f010e02241f6837521ee00a21f6c0ff07d71d4c13040ab89a6007c07f810303620ac4130874903fa02aa0e2c1c504e50f964f18de114490ea61e5808d026109fe2e583a904fd0f8e04683e185620f7e27f924e87bb18441b743d987f233621b0c36126610f5652e8a4113e20f8448843cd807a358a1ddc9350506224a19ac7f30916240a09bc4ff0a3a0cd42ab85cb026e01ba1ccc6a3042104fe00483a3027d0d4631687f086031fc410ac00100dd079600b82b6839305c41808fd90559061e00b82608297005c0014145839225fa08dc0d10319043634386910b85005e4638016810b07e486c405380a6085200bc963002e05148f08f59002200040c340199ac208b46bb40178032046c4b18009028a3d6400b810d010a418c00483bd000207949668860810b0eec08d8963001205147ac801700220cbc831810d063e2ce412d8581078a280c7078b1917da16448bf814b010a0d442b786b71a261a247ca883913660e6471e8e271b2e37cc796890108a50eee08d8963001205147ac8011021a2ce400f8c9324e630246098bed22fe0eec1a88c3310050eee00488648237258c00481451eb2004408682f71fca046c9398f9b17da45fc1a88864823700242ad801f01d2046c42f8ac9066d046e004814505ee258c7f2849f1eb200441518bed22260d42086c1cd021a00240a2906324a60bdc00f8b39076e258c7ac80131002005c00a832f20b210441518bed1daa0ac4619811b07be453c67f410d92c600240a28f590022007c59c905920c62fb410383b7091a3024232868902190ec65d5842e86cf37f47c88348862f3e7400142fd9c1e3d342cd846f1f3508f6002808c81cb4aec0724037800a00da101c203110908261438a4b06ce2992046c08d03621dfa046c23d062e06c41e082fd03623e8c130880f21b24294235870920d6484c040808d0d8e439c10442fd847a06c440783c121b209847d1857720d508f611e84fd05f908f618b8037181208f427e8b67036239d45f6917f0102451471c83b1034e0ecc1e043b1a28a38e46e886c724a60f0404683b3004611ac87386db092636945b143ada1b241aa101caaf04050e963628cb8873f189c2fa4371a5f62acc8ab8d868343255426b893108650566221882104ce05640d043618ce219cc485435d86860faa148c3bb05210d661738663136d0d5e004859686a74784047434f89de3dba1a0cc5d01de33ea19fc0d1099d0cee0e18339817a058a19bc935091626e20c8c6bd03223e62199c62d0c220bc48a24129841a04a2198cc830466089c63a432790260bdc001432599ea31044e88ce285cf30bc001429b85360b9a191c69f06e10c5e0d883c686271afc3f54221844213b2187c0110fbd0c2e3428cd6860b18a427b418389b2060a176c0311b1500fe01f8400804f009c1ee42a1899a0f8a0eec1dd05410bae0048d3a85d318dc9b442e78c2a36a210ac2151915086610c8d6885bf1b1c1a942db8b9e19ba168cc1f254d0b1e44580bd11a10ace23f8e1e854f23ac476853711c90a2e497891c850318243078aee84ff013c1e04209a6622fe49b48627234d061e12180190f3e0bbc0048bfe81a30e9c06883bc82c716243a1415b97b21772025c26320c900ae15780470056003402590ae827f08c4037402b805613f400680430096011c09f8295220904fe04b802a827b31f4409402b8096010c006922b0056010c9d2804b001a004c023813d049224dc09f8317113904fe021804718660aa47ce92e1204104f69d28c8d1b72396c36e872317f63dac1d28801079a3942076c57727c102ee1458260801b0abc008801700263864021804b008e00ac092800d001230cc15482b5017608345bf80ed25c2156a05dcc33001204fc2ee81631e3e26744ee8b1d038205c41828209076e29242428321018e061c77987110e1a1ed41158407062a176405d8e9102b6327a05dc141027a1cc43a880bb1a09082623c9091246e104a0b1c23f0492147c10592e124d60204835413f9866416409f8163047e0924163849f036d058e06c8fc302c649bc16d828082c7198c153413f80124b847dd8c510ab63edc6748002801b0abc021804b001a04fc0b18fb7078a0f647dd42018b3e27741008172827f011c02180110026005c70c82af04120034168804b0056049415482b504fe083409f85dd15461fcc15c8c65123646e42fe87290ec20ba213fc59f1b8626f44ee81730306351485c826104962874100c99d126a122487541858d8e4b4a0c1c4c909a6080477c4163801a0824157804305523eec0728dc2801b0abc006800281db0834107400d824a010c008801700263864157820905ce167c00688931172053445e400d824a010c008801700263864157820904fe07c4173859f0096011c0068a55148224444b38a0d00f605c416f8327136a03ac124854f030a30ea006c04304fe18ec0158289001a23e41748a0100f60c3a006c1250086004400b80131c320abc104827f05ce167c02580470056)) (q (ReplayFast.packedGroup 6 0x4f46a285dd204205240de413d8276029c01980090eba03c407e852d241e1b1c07d81cd005211ec2ee8fe91b26198c567830520ae0f746db82531bb104ee053803301e203f4296920f155a0edc014800918fa47947db86890bba26d40ea85b91f1d00ce07880fd0a5a483c31d80a7076e00a4074813b191a393c019822123ca381a019c029076e029c07880fd0a5a04ec7288e5d09d2323431d80e91c9e00cc37f8082827704ec87e8acf204104ee55686c702233fa460c40fd81e203f4088813b07a63a2a09dc11101e203f405383b70052000409b813b21fe00a41db80a701e2000409b800910ba095c363902117f20c646c681bc8277397472983871c9d044607880fd014e0edc014800901fe095c000813702220ea410b85dc822300a41db80a701e2000409b82570186030400481110bba40840a49024826f4a7c09b8dd08223002405380c3018203c408881b90c5a3f343514111800200240538029107e040c661822f0446162463a410386d626d207fc3d31e5d03f636380a7076e00a40048bb5015234541bf837d01fa195c5fc84cb202a1cbc3158f3f05f203fc2ee81d508f503fe1dc90211cb503c605383b7005200242ad80c1018603fc1bf84cb1eb2040c08880f11f3a396a088c029076e029c004855b01fe03f406180c106fe132c7ac81030222000c0048f930b123332088ce8b1db61774085c2d91025040e00480a7159903fe00480a70ab603fc8a986ff136a0d642c4848707a503fe00480a70ab60edc014830d000502ae11980aa81fb0edc5da901081e3351409e8db0814f00a43b380290492030c07d81cd001203f428f80a701e215a404c80fe81e3095c07e80a7005247d406180fb039a494c75380f101fe0d8424940fd805208fa078c4b304ae00a407891f501f607341db851f02063eac38e8d7d1a8e026427f8b3d01fa082a081c48d039a367a053c3b7005208fc8f2824904be03c48fa80c101f607341b78e19014e347c034810b039a0edc0149253229e040c25281a90012255c257818d0b124b3a085c48d1b3d040e1b781cd0052002492983e1083903fe0ee82b681fb31f461340dd8a3e08c42aa40bb849226da057c4eb22d64bea055c5b913690276327860908da0b5c09d40898056407a043c89b231a26a2014c0ab036200a488a801e805302740578859015606c400f80ff005209841a980dd041a021c15483030ab9021e00f8029015e216408180fd01fe022404380ab013a06c4130835300122fb405d8d331ea626fc0b640dd8156007c04480fd020606da05dc2610416098c82183bd01ba02ec03b40dd81ba3d4a057c02901fe061c642801e813b00a4055801f01fe03f408181b1001209845f680171daa1374057809d022244e40858002822302ac0aa81b1003e005c120808701fa040c00480cf0416053409282b702320b3c16681111e922094365937526d105560048a70829b244c5138a7502aa25a2088c0ab0362007c1a98087011203fc07e8103023226fc16782cd1e9220949ba936909661712085c00912ae181448981e5024a135c0d781c1029a29d2057c1b1003e03fc0148261002e177489c84af000502760d8801f01fe00a413080170482002426e8ed501560d4c5f68087011203f405785370216033c105809d06f241a40bb937502220edc43086b30d963ae2088c0ab01fe06c45d780032512191478b83891de5027600f8087001203fc014826117da06c400b8241015e14dc085820b09ba3b540558353011203f408185711f0a41a44ae89bf02a6079409c809d076e0f54525410b8362007c07f802904c2005c0049139022102be00f80ff001200a41308ed5015606c41a98017011203f408180af2272410c30283bd03ca04e43d280dd81ba036c2f440af8362007c07f802904c202ac1a987a5003e021c00480ff005209845f681b1002e090410584dd1daa02ac1a9808901fa040c2b88b07137e3e140f28fbb12ba04e404e83b70f6212349448eef07263ca204ec3bd06ea1de2014c1db0156007c043808901fa040c014839b016631dc0b38859056d00a601484650362007c05580ff04b6092c044820d01d202bc7ac90c307860cf427383f102d221cc31c809d158607843938747052102760ec8d9b1e4a37dc8c9809d02162bdc0f082e70c821c8c1518b290e9a0a5c75541b787e202ee09c912e815f096c2684029803e02ac07f825b03b6021c04480fd020602bc01481670232251c15b842110b20cb463b881a815f06c400f80af02062d1c0598021015603fc12d81db010e022440d8f592186000c26683f10176117423a86d6815f02bc05980ff04b606dc827869d08c211d49fd41b7820641b44c7801f01fe0abc12d885904a22d1c05981b10156445400483bd0bde05a440d80cf21862194930842081771d240e982b7059a469a055c2b103d602ec055884d01fe3c6c0db41eb83d602ee12d85030176007c0d88087001209041b883570c160c2c5ff4371817600242cb801f01fe02ec0d8824103fa44e412d82ab06060ad428180890c42021c00483f10c161394953856d10c20de451e886520d21a7c0bb904f08ca06c400f824104b60c0c00f808924ee083407f81b101d20fdc7e4931506e21e943938747146102ee4268611003e06c404380ff01fa0a041558241017609848e8881b0332125205dc1b1003e) (q (ReplayFast.packedGroup 6 0x22412a824f016102d634882b28163466405a4089939a022402640ad801245e452040a7871e332a050c22f16f100ce05093850052000456480010066028405686670052272431d8017001e0ef400489b5178a029c4d4849509220cf41f88409087e131c15183a702da2b845cf8c550e96475a057ccbb04d902b6050803305e200a44e48017001e0ef4000831f1f1213242658029159200244da8101016e003c053846506ce43644da80f11366333450485890f2d029e19b9050814300cc00b80010052029c15780a0814f0ac40194083866244c2019c0290002092407493a50066198c19b817908364adc66c8df31e52365c1f884ef07b22622019c03307e200a40008249274a000c19b8009136a000401480e91f3a3d1466d8f291bea05e419e8f311b3213e42894033805200049d28249136e00244da8003256e418c17385890589003e00783b7005200cc7bd897504c100ce0e680b1001e020c0198029015a2f1400086c7014e02bc26785af134102c60078029076e02b40008a4901022dec057c009062102b6014808300660922041c0ad016200240578029076e00cc2ad8001026e020c604883f031a040c2c48cc281630024057855b076e073400780010d8e095c5fc855b24a6302473240af815a020c01980a7076e00a400480b1015e4e9419392e51f2631f47a287bb1e0d02c6056808300660edc014810b010600cc1db80290d8e2ab40888d44815f00cc36391610cc5020e0538033001e00a404180ad015e09240578009006e3a3405781cd228a18b45e289a0815f00247ce902118122b3a056c0330005020e04180af00520edc00780a70bba02b40408a4916f61f12057c083006600a41248316815b00cc01480010492020c0198316810718ec05385dd0066003c1db80291492035c16f8083244a36e46468e51000243ea041c00f076e00a452480d718661b1c05385dd0066265c3e2800122c240a41248b99204100ce0148767039a00cc9298009015a1dcc041862b076e054412b93df0792217415880af039a003c7ff8029009a124c61092c2815b00cc0568082815f00040bc92a2815b0ac49514083839a00cc9298017014e003c0048083015a095c80a93df1ee6008483540ad876e073401986c724a6020c0588009014e02bc0148d45015902c660c8a47023e3dca056c009076e029c01986c7039a494c04180af184a005c00785dd01621cbc05684ce8163003c1f387c4815f10241b48cfc815702c40604083839a00cc92986c70c76005c053800f076e00a400480e901060fc439780bf015a035405581790cba081405780fb0d12270a07dc02918d226a2057cb9f15c24e0434786390bb202bc56140d5801e07341db8029178a291a055c3b7039a00cc363925301061cbc05580ad88ee20bc1be8a0f015a4b7400d802105d103061e98d5a817f00cc041872f076e002480a800106f602ae00b800f099d020e0e6803324a61b1c00b800f076e00a40418a390156095c0008e6527bd02ae0558d4508822b82055cc19148e11442494083839a003c014808301aa0412041c017001e0edc0048083202a000463f40838066005c00783b7010625445d884ce810700cc363863b014e003c1db802901d24adc921832b0e82110419686671e7a139c00883850d12334479180831e0100ce15782b10065029e00781cd00524692019c029002e026a007c1cd0156454c00782170d4245740a6400f81563e2426480a70066454c09d800f002e0edc01480090bba02fc36392a30cce2cd460c8689136a33342c49048817f029c00780090bba0edc0558f8909963e8401991530276005c014809b067a2b244da833702ae26da055c029015634dc88e80fb001e030c06080ab1a6e0edc5e3813b0052415c05f40fb814e003c06180090eba00cc06080ab1a6e4e6c36383b7178e04ec00b81cd00521aa414d8689136a03ec5ec80fd02b503ee0558d37014e003c09d80c300121d7401980c127361ab400b8e1509c6182486b40ab80660abc09d80fb039a02ac0aa8167027a1b1c9518d471afa25120b3c2b10065055601982b1029b1a84356813b0cba04f60198017014e00a404d40ab806602ac26d82b10012003c05389dd027600cc00b80fb039a00a40cb8d0d2546026a055c3b71f4204f4004800f014e277409d8033002e03ec0e680290156251c6e5844b00a902ae96b816f01560f4a09ec13b0066005c284813b0012029c007875d0066005c01490a7013504ee053800f018200243ae803301f607341db802904ae0ac41b6855b000212e49ef865302760b5409e8d3708a22bd41578866827b000412b80a7001e00cc00493730bba2c7478f813d07e20dbc8f4413d8012029c01982570ab64f7c00790150ee62774397867481fb040c666400f8066005c16e80a701f607341db8029001203a407e8257056240542ad80011f424f7c32980c1018606dc49d813b21fe04f469b800f18ce382c3698dc51b7a36ea09ec0290012029c07e855b10ba0edc0e6803304ae0db49ef86530182030c09d82d5000243fc07d82b1036e18ec25c8451055e1f54421413b91424a7c55b815081fb03f40148ac881fb00a407e90fd0066005c053800913863a0207ec3b7014e00cc00b91e50d120024078c9b51d0216244dc403384be029c014800901e203f4296920f00661d7406080c30276) (ReplayFast.packedGroup 6 0x2401186af0b921734120802123c2026e04d928900c2439c04481fd0e25026e2e6801700122a92013c5cd002e090403085c90012008c04d40218b9a00840138017011f166c1204027803e00842e785c90b9a002401180170b02163c2c6825b04f21abc631806f1eb200443de834d0cd20ed4001893d110226e2010c0210b9a0bfc0588f9b011d008600f85cf0b92002401180170b1e163467c82fd1f0e01bc83191630042009c68b40b18862173429480170b1e023c2c68376811f005c31782408043005c15b808f016247842e680090bee0c7c00b858100424e9419b868310421e6c655839c816b29346f740b1811e00246498aeb002e17348f08021274a228c477833707b2298a047d063081e0fc40078c93002e000491c91e1078215cc01093a520860cdc6e18e7b1d0a37047258d7507b2043c1a74021802e00dc1244015801e02d405f80b1011e177409182f7002e169c3648a51076a00041589309010249c493e82af16de030400a8021018a133a060c6db162628e205fc0b10bba048c058808f062d02d64568a3f12b6286c84c8a448163256c4828a1b115a290452281c7067102b607581810391023e2ee85a7000a445c04782dd002e0bd42a1815d043a1adc2ee83bd21b207a40ce8a3f10ae40f2047c5dd0b4e0014011808f14a2092412080610137439c0fc8088811f28fc3758a1b148a11cc4ad40898b9e402c54f8b3e80ef005c2c6858f145a45446d7406980d2013c0358225225d01ae4738cb680d3013c02c8f69044e44ba02cc4050119013e0358ddc806b005c5a8403380ce2772014cc97024e323a00dc645136d003e007801b1f2a0164034803500662564514899d144e43cc3e887f5005216245ae82b30bee1a44047852d0b7900ce027896b00b205c403486c327ca1c5c0928915003629d446e80b719da1f3c4048035137200cc0148a450a6e428450882ef18a2092411f851f0102091483582610166158a027c00f1f2a016403b80688037003c7ca803500b2006c4dc899d08e624d200dc00f1f2a016401482f524ce022411f852d0a3e013c05f91a30416006c06b80ad0136252423989f4813702b4183800f1f2a016403486c30b32026c48a896b142205c43c38145223e05043e585810eca08ac0698267149e41bc1d98a6906e6439405b906a8137026c03440ad801e3e540348059145223f405a8589223d01de33682b280d30164004800f1f2a29cc4b38b7304e6289201ac059001200d45398967144a21143aa902f1a1500d603b800f006a3e5402c8029077a16c424f80690a5a14ec71685b70b82291203bc05900d216e429d8a4512b6211450d4069813601a453a800f077a01640048035246e003c7ca93e5207a1f3c3c58705122a1a141318033005243648218a4504a201fc5a6836314220c840ff814900ee3864061804c8137003c7ca805927ca16245ea86911fd501a602c806901360b944698589108a23f204dc0590a7204bc034c53900b2003c680891510fe220c4b58ced0c921f5c3e784f11012067c30c861b0b061c843fe8ea90c0500d602c8069015a00d4361800f1f2a4f9481e87cf0fa220243fa80b101360a144f98539025d026e058800f0182026c4f940c18a72067c34a8428816329d418989f4806b01649f2805900d202b40078f950d8600cc014903d0fa21fd4058939705ca29d401a89ba816323c41898912815b003c7ca806900b202c405685990b8224543bd8a44815b02b40078f9500d201640198029129227d447889e3006b43cc3e687ef0e1e120c01a40b1815a003c7ca8069041a0164019802900120a146668b1d1e3e02c487987cd0e1e1fbc4f18035908a342c33681710e0240747f38587016e2cec01a82e0815b003c7ca805900d21b0c05680c1207a1f3c3e887050fea03a406c80d5148903a606a85dc81b31b0c0078f95207a1f443fa87cf0e0a035404d89e681ab21b44788b4d13bd030623f848111be25343bd8976816333342418f1e815b0bc4001409b8b321702034c06900522872034c09b05e20b7402c8069001229cc0048a0d015a46aa04dc009041a156c02c815f00523e4c0348a71159a02b432484e1196203542fb8125013501a6004891080b3003c0148009016201a406089b312ca29bc4878a3f0b12122c29d807f00b20b7406c8c09263a338206cc90f147e01fc66e40598c7600cc0078029001203546718cbd19ce32cc24882b106da194c0278ceb26d231d402c844919a9035600b8c0919610306007890f016201a400789b314da14e401480090ab6438c51f4069801e29bc03480c0817f07dc05f40c1801e2592034c0b100d20304014823f0492147c0078f9501321aec2c4848b123e288a060c0290ecd01a601482f524ce47d411f8089018206b40d281b500d2350c6798b0f02320a0415b40c18052499c02782f5047e47d42a4854f001e02fc00e806d01820bac69b804f0066003c5058e6f2076113c99889431a46294a060c02905ea08fc05f806d03ee499c027854f001e0024060826122fe2192060c04f001e00248e88864817f02240149267009e0bd411f91f50a92153c10580d915de0a0431380bf002a0a7415b813506322c0205fc0330052276c7d5802b0099022601482f5047e47d4933854f0066003c004862d03f60222058c00f001229aa044c415023a24ac14c8fab178a)))) (q (q (ReplayFast.packedGroup 6 0x8b4109817f009635e20bfc00107a5020e6488c9a80973a3c71980831cee384402587c88053005c0bf81b3165a0ac40a3802882ff39f400b83911d01035619b8e7d00cf007c1578259002e03541588067033208bc0518227207210940bf89b5208a3c4471e8cd91b2e37cc79689010856389c7078f04844f40e453b40678562035400f82af278e109c03389ac84073364794801506b63bb206ac2b1066e007c12c8017055e03540cc903901060f4c1c58233044e31b206ac33700d2109c4ee826d034241143649072816b005c37584ad137224d45c9899c80a303dc82181768053080c01480511d1e399c7438d791b8a0cdc8f78083077e39c2028cd7b016a01446ba83911ae102d673483911d11014605a8e631c96014456983bf1c2502d619b8391105206cc723926f05720352007c00f0169021e0078086831f003c0c7423d801e0eea118c00f07c908be00784c08457003c19a4221801e37ba100c00f040107b600781ec83e3003c0f8402380462b9a10ec00f0819062e007818a80bf003c02f421780463762102c00f0b3d01ce007807283ff003c5ed41fd801e0b020fdc00f16ed07ae007890282e7003c0b941e5801e439a0f0c00f1549077600786b483b7003c23541d9801e1fca0eac00f0e25074e01190a6839f008c70c41cd8046137a0e5c00f1955071e0078ca08383003c64041bd801e3d0a0ddc023277906e60119394836f008c98d41b1801e2bf20d4c0232235069e0078e9e834b003c6a441a3801e2e1a0d0c00f17e9067e0078e22833b008c83d4199801e2d520cbc023202d0646007880a82ef003c6e1416f801e249a0b6c00f1545059e007895482bf003c1d1415b801e23da0abc00f075d055600788f282a3008c4ff414d801e27b20a5c00f11e905160078fa2827b003c34540c5801e031209dc00f039d022e007808a826f003c44d412f801e22a2093c02309c9048600788a4823f003c457411d801e22b208cc00f1161044600788b8821f003c44f410b801e229a082c00f1125040e007888c8203003c45940fd801e22da07dc00f117503d600788bc81e3003c45a40e9801e240c19a87f311e607141f24023801e008a06ac5db104e2eaa048c5fd1581021648b89f080b70ac400780d5010a000c01280110122016c89c895512ae167c26b92cf067206ba02dc00f0e9201848738aa5016a0054012809111ea0ebc17189271206449c047805b25110216012808d001e02d4042802501d2140c8bf86d481d3003c05a88e8810b0094007808d154900460078091047a18440088dc71b250046008804380422942008c0f10022003c04886c708d63e8c07b804324a60214074885903322ab45104085875618f41748bf91a4e04847b88346808703dc07880450082010c008800f08d63e8c04881a7096a021436a88e91f1a235a042c4b5034a068c3638085074e2c6440d80170cc90216011925f068603d417a875f010a329c80740f7801e0f0207acaa312060ebc0958d1a81e3003c048823d001e022c030809101d3371c12040d98042456a047d2bb011d0356012808c813b035428f809c81af002452040d586a21432063c021247e10b2061c021197101e600788ad01820ed451b80cb002a030c00489a9120a01e407b86ef0e1e22b44ad8a45142e286a060c00f12b622b400489a9002a241403c8e1d12b628fc37987d121e62912004c95b001222b405e8a45091600140108015247e45240c88a1b147e05c41da8ee301823c82061c1c7120902fe01091488143003c1e3409ba1b20ef202dd11903022752012c0090122001455280b500420aec012800901220014010877f016a34a491280d107960052012c02500120244002802110e21adc3bf805b00e206840048021012200148a480250eb2433405a832880b710140128021074900960128001001202d2012c6c90042000c6ed80052292174c02d904b16623f2401240898042098203bc40922f9009e0029030804b3e740028021001212bc16e8025004e43bc52881fb04921684135808a804f002445684af1f3a00944f380150d8228fc25380f4804b001488b4021802e009c2d2802101120ecc0638bf1076a1734004802500ee007c0018317127a21ec87e83d70142021c6558fe280ef022401285cf002e009c2d28021076606d42e68009004601dc54682490006478406a84ae8113009c06191e1004217340448571002e002401186af029602fc2d2809b05fd035638992888113009c0618571002e002401186af029602fc2d282ff00c2439c04481fd095d030e00b8295017f376c00b80bf00de17340108d45274a009c00a80170ae2002401186af076a173c2e685a50b0222744e389c1136e072c23f8d330bee0b4433e866905b502fe2b880270b9e17342d280210012008c00b850515d649dc9d28013066e02fc3578535070226dc001910102f2111c31e82c70bfe4cec03d8896816321d477a835b1a1d009e01380b1002e0a5400a858d0012008c35790de817f00542c78017065e173414a8d83274a2392058c0270042002400b829501622bac2e68535274a32aa058c02700423312013c025002e376c05880270b9a09042c6858f03d202fa060c0c9019627da05fc015146e290c52289e714361ae43368bbf0b3a09c439f83450c3a28040dd8a3a816317348f08021002e0f2c6ed80170b1a) (q (ReplayFast.packedGroup 6 0x34304860f0556449c41a81830f4221da006c03d003218243078611001a01042fb80131e9a012c344882b0d6e1b1c125802c8097364c332933704a6065a020c00d003e014c9c28018807b00347f4403b840204ac49a402d82e6267423c8f4b12690066331800d801a09640098050801b004c0168173001a0a4c0cf803d0a3e42e41308ded04960c8c01d8041144a259c8a28701003101060098289020a04bc3aa9145003100ee102803a807b081400f801302e6084401dc935026e004c4ce8339136900b6155800d8026003415b84ff0caa182404e861106aa3a6c41586e3106a07cc0da80e10496096412d8307003e08140cf8669039a00ec69c899d0402266c09b80ad1269003615a802d04b204f4006935b1d7500b60068013007a0984016824b04a2094c15a8b670a02065c39a8319088a01045ce851f01260e7c0934041824a007409a820f040100f6006812509fa171c3518b9d003e09f4108813504960802016c013011a0ad4130824b001a0494009802d0422080409a935b173900b615a826104a200340a48f4d24de00b431d8bef07e200546328e950262063477e8223026e34fc1ca8cbe8027048c089802104c2075c2e5803d27be429400991d10a96008408980e6807b044c2e58041080a1b1418c803c808300848628d8104c100fe081828311e100f65fc830080770834158821104c211b406e4029825a00fc1e64019837a29aa003c259055e00640038abd007608bc04a82a32072090c6b9820d008200a201dc2b1003200f4003803a80830bbc843403d800e00f455e922a807b001c55e815f002e00f487f83bf063500f60038019056200ee1578c86805336fc64a803b1c923a5c7364007800e00f400c8259016e005c17a82ef02ba012c82180f6800f00a4020800700320964033403d80520104003801904b2057c05b801705ea0bbc033815d00aa03dc01e824280ab005c0ae82050a5a08e4039904302ae07640a5816f00aa005435c8f61022101ce102807302ae08ac0f581d9029605bc11880550d72191c411816d01b60214104811080e709ec13e81b50d5a2aa421d406780ce001410d80e880cf0bbc121803d0779014e6a28014807b410c1234029818a02a4051800700320abc09e815f016e005c17a802905620a8c177930d185604ec0ae804b181e08e401e404b860e08140ad8055045607ac0ec823102ae050c4f881110cda03240e4403d802e1424663805303f21ab435485f5096a06dc35583e88053031401482b1157a001c157803f03a2006410680171276078c39187251ebe005c003893b00320bd405480a5014609640af80b705ba0a8c1778205060e00f4025846500ce07ac0ec823102ae05bc0a580550d7219b4411909f0cfe0afc0a08585019a176c43c872080cf331c02986ad0d5217d415083db092501560f581d902c608c2029c017181e2bbc11c8508809702a400b8054807b08342da9045000a48fc0ae816b14f641e410584911072142c21280b10a8100a606280a9002e001c5f58df6800f40e411780950332006410682af04b2005c0148263181e08dc01e80ff002e012c6fb84ef17161c8c00380530ffe3c52029c0171c81012e0258db300a609346da40538b721ce43a2828c809716e401d8cee807b066400b8133007a13a46b28d6d0aca3fbc126403d98be359c6c88d6f189602e2014c01905ea00a40f58019016e00f423281d905de08c40ab820502de0c1c0b1817102820ab44f880c9022100f6014814b0032096405b81d904561ae40f582ef046208140b7830702c6427c336861f0e2a066c4f882691c7900a611780a30032096400b9045000a075c067815d056208bc0528199002e0064002923f098e124402482af02be00a48448a13084210c409d8072805308bc4d383bc803300f481c82590032014400b803d00960064014801f055e09640af811300a60ed400a8081054631940df8fa11d2a019c112862480cf476c08482b1002e246c033826f0e61019e0c6862508d20f42029c5cb056211945f283bd03ce410c18e818b016a26da025c03d0562006401482af04b2057c81c8aa922e20f140b28176807b005c00c804b17d200a400f82af04b2057c01e8d45033208bc024819321123e240518b9f07e2102426484e701fe3fb40e8904915c216e418a85d9136a044c82289b7040e14c4029803b01be2e2a01ec259055e007c00c83c51c1e00f4029cc591aca35b46b58d9900620994029403d809609641e28e0f002e00645f48029003e057c01e81990092064c8448a13081203fc03384191c8237dc71589011e29019e7cd85b9136a044c17b403d878a383c6e4803d26264b7c0f180d10e463d5431280ff06b6175c70d404b802a006600c804b055e01dc033801f245501de00b8dbf00961da400c8029055e0964024819300ee020c84484091ae62e2c3918e831c163a047188e7f035639e2041c3c51c1d01de025801f21fa00644d4404ba072012a033c2b11ee900666df8029003e0abc12c813d02be0ac4025822f0106019c626821900ee0062041c6f9193a01de03b808280cf028c3ad87230e9a019c03b9109010714040249065028e49bc5b289cb10c61aa41cf900880cf1a2409482b905860ec2025c2af003e00a4158801727860c6c06890fe8053007c157825902be019c06a8029033236fc15880170106) (ReplayFast.packedGroup 6 0x872009c033017e009c36480430b46168405480790066009c02180130036001417b90fd000a148c151814e804f00cc010801b000a0ef40f680270181004e0198069017e0024010802f000a004c77183bd17e243642cd8dab00a20212019c00100360ac4010800904c2092c01780050b6a32d43e2866b1276004c00a8dad05da098c393821d0e8e01ec147401b800600bc00d80090161006e019802f0002012411a8005066e0024010801b02f24fea00dc009000a00844398663003501260008019005e00240028021012a0f4c6ff8c4306b100ce01780190012008414f402f805e00cc00c800500ca004c0248e0f000243fc03c4049805e00cc00c8214805f00cc0178019001200149d289a9074e072c29a4033805e169401980490d8a01ca024c02f006600640028079004f009c56489b6804f00140138045808a01f40434045826e01fc0814027876a00640028cdb0a7a0cdc01380050169009e00480050042098412580268067000400c803300120abc0264033801200841f58049000a00bc019930906ea06e401783b5000200cc0408009008a04ec1a44049801200042e8802f0b4a00849b48261016618f4004804580420aea019c0090042048c491402f80120222013c941021e27645c689a4804b3e347e44019800a007a004c005003e001c0898005003204fc00c8009004a48ac03c4025800a02fc034806f0026014c7718f4d0b360f1496590cb1f76054c0194019800a012400c80130b4e2d940624019a0724e9481c8049000a26dc9c38d32801300140048025009245f48498018804b01bc004800502be0dbc01284950d920ed40178d8323ca01dc6a280c711c900961b7813d001200140108025102638241f98d7b224e0d72012ce4f1cba0e4472c4009800a004c03280050026169c5b28003018a010c582847900921254101400580122af40024009800a001c14a4005808a009c0048005019a0ef2004c045004e009411b809a800b029c0048005015a01147db82fb004e02fc0348021055e0ac4028809d010a116c1fa84211072046422083fa810b02bc9fd405189222d840d684c680130abc056805100120014010904880a300840428045004e02b4052800505620024131820d0b6a0ef45f885351fda2e7c1cb87570e4e1d1c14780c301de02f41528c5900a22b82056c0450b4e4ac411040a5800a43f40044045815a01140108e80808b029402280ad176d02960568d1c808b02942da8045000a02b417d90fd01ad02267bd8088814b033c02280050b6a414c05240cf808a0a52066c5b5000a029401083a7099d032667b852f1b35030e7828d4d19b2190c79540ad815a01140028a7a815b002402280050a6a01140108261000a0024042802120920e3c8e890c0808b00840618045268202b2061c02104c24744058c021099d02b60a2906a815306ec32e4085815a001405f8085015216d406b80a705ba083401083d305f602c419e8179054a43f40cc8d4f04c2301c06c80431f2a2e7c21a80c301de02f41a08c7300a2334a061c0fd01f628bc08040b1800a02b405483d30332353c1cb8f28815b001405483d3010a16d406b8b6b0485021605485b501ae029c0028021017e02141de80c30d6e0b741e983a7015a011418f8071028a3e540a883630f1e1e3438587d10962243c8308a5a815b2af47e84085800a39fc002808500860044609409582f2454c04a40a9800a008479740a7804a0a52052cd4501ad028e5b3800e813b02746208c3d0716311204ec3cf014e3caa04ac3d31a9e10941c68f1c804f1b240134093801648aa048c28b054d0156022805480a30ff4028408d803a0c3a042c02102b9020e00581a480ef008481840738042174a013c021004d01a6010923e80cf033c0094055809230e2028c4f92325012e00b834a80830584114403f83ea0bca01ec589122100ee010801707324e92019c13b24024b72016c0210141006669993a5136d004e0098993005a00cc00c81fe8067004c49a402d8026267200cc1710cda00640e1800b002626dc35c8287136a03244718b9103160ed44d5859d05962664016870d142d00b600589b70d721d9400691410c3a0a4c88989ae8033004c0c881fc8027068c0098019129207fc4f1909903160ed44f480cb0386005405e8a1700fa28d200cc1210027002c14181ff047a04bc07d86b90cda05c400981b10c3a00343e58019034e062c0e084ac80330a0c0d183b5023e07ec2fd803e802708f4141812f02e207fc336800b01f61ae40d181fb007e004c0d0801903160ed406d811f01e2034c0ba810b25ca0a8c8894019825e07040e240138d720242006c66d06121d940ca82692129002e0098177001a0ac400981730076004c005801900661194016800d002e0bc46e382610a120814029825303a63d343448935133a09cc4d9403b805a0064005800d002e004c020803d07e20984034819f049600ea020c01701da098201ec00d0026002c00c803313ba108c01e804b005a005c020826080971124246818f27bd0106009800d04a2002c00c803313ba108c01e802d002e0e0c267403d8cb616c482193df1a8e094c5ca4033884e00ca016c00700190066157800c80170034178800d0016003400f80191592004c0b9863b136a007c00b908318aa162478490ab1e5d00667a690d9002603da006c0410032))) (q (ReplayFast.packedGroup 6 0x1fa004c009003200ec012801b04b200a6181823e801300a40048025031a01a2004c0090d9e035a004c01b04b2027401480250032006c11f803b04b20c0c87f82490a3e0024023807b010e03140af80210dbe269c10582050072019a00dc009005200640128249047e00ac13082c903ea07dc13b8275198e094c4ed81cf022e2c3c09d801b00060754753819c803700640128249056a215425b8003043e153c0114009803200ec01282b7047e00240148069004a4cbc028818c8013006c00c800902c2000a00dc019004a08fc00d802f006201a2035c019004a0922018c02523b600c40359295026501ae01d82b7004a476c028c03b0b363eec0128437012100c68ed92950a5e33da017c0011b3100a600c80250002092200dc019004a2f3a00cc2af05620834014801b0032005c0128c1b000e2bb4267811b057500a600d801700323bc200dc2af000e0ac4106801b0722006400b8051072a00946a6833f157d006e00d8019002e3bbc69a8239071e098463b8ee480370ac41068025003200a48a587270e8e0bbc00b852d0486006c028835b00d5006e29686011cc230c4131824680330abc00c801700fa006400d80250002336a00dc007041a17e4391874d0032009417782dd00760ac401385b9040a001400d8307006600c462c802f081211f4668807919be328c584880502fa03ac0a0835e805f020c095802e80630094018809f0cf602f46204031986a0e5c62d4027804a325200cc0070002005c00c8f2f00e613bc00b80191d0200ec0138031010203bc0818eab1e2a042440f8075002900c6158820d0062077c39187a90002009400b82a5010203bc9c08f331e4a29ec04a92d08103005c6a840738562005c00c820d0062077c39586fd0076009c0408eab1e663cac08480728103005c00c8d50804f005c6cd80198032009c0008d4f01de03d42c4803280330ac4106803103be1c8c3a680170076020400c85b9030e001400d824b006603bc5c68d250a662eb4064408189ea0834018818723a2098c00c85b91fa901f60128cdc80f3009461f4073880645ea01dc00b0076000401289e480ab009401a403b85520aac01d800700760a4c12f8259016e0154010904300a600247404055804a360c010904300a901a600a808b0d9e3a0202ac08500ee01ec043914121aa01ec102909e80770a8c01d4041813601a201dc025008200b401d800b00e6092401a825b06324d6c75386c71ba22fe46ef80e515da43fc01091a72086045402a403b804a00ea039c041004a096c7308021196e410c8028052808300940398a1d12760094026800b049242bc00a8321000601ac32684cf02c2010413f8053020e276a039c025196e40143008102807708349d284fd007501460288aec80d700940358aed064a32d4068818d072a30fa028c891072a306a012c02500b2079403082af0e910096012800b046e005c028802122ce05142658abd0759015e102803d00a60194024807b00ee021c0a0861f0d72003456e4051804a002c11b802121b2001c00b8328804b028c0098059002200940018045840a075496784d7035e058c03940258026002c02c8011000644e401e8309040a0784012807700f6021c0298049010a1ae40b883290b022ca40ac9158804b44e401e874903c207a40a280450b0201440128f5280a3022c53e873d0239011613091d102d100460ed8011056e427436381851a2d00f6090803d13ea252419d89e280730ccc03b847300a1007e26b81af259e059c3119095019609741d0400b8026002c040804515120472005c08100fa002c29d8a45023a256c19d8a1a801701f403c800b003e047452280a512b5007e03e80790142002c19080a70072029402b8e1d14b20e441c386ed0dea007c3e087f9021a1fdc534848d19b100e603c80a106420c7c08c80970072024a04bc0f500fa162403c800b012e3a02053c10500f2028403e800b0102029c02c8097063e25ac2c4915f031a1fe401086f5074e4fc407940a7803e01e40058c9880f3007c03c40a58b12015a050c0a100160062050c01f0016323a03ec0330102022c03e801f0142002c64a40a18066007c040808b00fa01e6021807919b5020604089b9026e267419d8934813f33940c08c46813718ec29e809a812b10fc04a409da086008204dcf45010102563a9809e800b00144b34091800a0f7a045c005148100d60028034811300141f14087800a08c2042c0050455020e0028a54810300144da407f800a07c203dc00503d501e60028acc80ef00140ec4073800a255a037c005258101a6002808280cb00140b74055800a05b2029c00502ad01460028154809300140a54043800a156a01ec00513e100ce0028110805f00144884021800a03da00dc00514e5006600280191d02005c8f091630002006c9d28249256e324c19b8d831d0a18440484019805e00640138021071e39cc74182a505f639ac73c8e6d0bb200f40198dbe807b00141528c9500aa459c05084cb096a2c7c565808a8067074428784e9017210ac56c87228043006400080211a3900be0bc8018804346140104027800239fa00cc0010032454c010401980323472010c0070037003c3318d33274a02ea00cc3971cf9004e00280a08013001401e8914800b00640178009000a00842da8261049600cc0098cb50f8a02ac00a81fd00f6) (q (ReplayFast.packedGroup 5 0x40138041002900060018007000a009c00a8001055e0022000c00b000201bc01d40098012003c0354003800a001c0088001004e005401d805f0e12002c29682a905a600340298079077a079400e805d17de015c03d806900aa092c2c9800304b2007c1b2881a801b01fc023807500ee014435c861f001a201c8508048802300141578240800f001c294859b00da001401582a9055e0c0c7dd8b8904b6096495287e100622c3c0f2813b0492000425a82bc800f001415781dd047d0016002800b011200440038016802300440094017800a002c00880170562024200bc00b000a004401a82610002004c11c803280270014000823f004a009a008c059000b00441218027002a002412482ef210e096400880270492005c002801a8023004415881e1001e0904013801500060044005806b011e412c8e2802d0a06016c259804b00890046009823705de0b74038802700160042009c00f004e005403580630026005c11b814d00660982009c04f004e002c001807d008e019492b8423043d004601f80530041002e0058011002a009a008c2f5002200040098029003208fc01e803b03de0392014c13b00c200a401c83bc805308fc01b8259006200a4017802b039e04e2017c02f047e1524000804d00e6085a030c23b00a60ef2009c0110002004c02c823f00c24a9401d406180b2000403080e5007501868938dd080330164008c0130492006403081e50021015e25a848d02f62b2a012c2b700ce013c4848049084600948c0403398ee133a00cc2410015001600c80230b7200cc05e8004807f098c02b40098012423a01ec03f0079013e004804e80ff098c043407d8012204203dc08d007901e6607803c80ef098c03d407584c601da039cfdf007901ae004931480d34ac401e406780123fea032d1170079015607c803c80a7436401e405184c60192024c26300a5011e1318048807700246324039a08600f201bc1f7007900c613a803c805f094c01e402984a200f2013c0091b7d00960fa803c804700246fa401b801237da00ccd090013002c00d825f0032009412480010036002401181c70c49008e00c80250492000411f851f001200ec15b80990caa193c0d486570c49006e00c803b004a01ac0008029005a00dc27e825b047e0154181935b0d8e008c2d78571003600540134029805200640358025047e00040049295196900a6004806b00020094034818d20ce2afa013c02700130024014825f005d00a6004803b0032096c0128028805f0024016803b003201ac01b84fd04b60adc000805506324d6c8a286c717f2065c2b8801b002a062200dc02521fe008482183b301c6) (ReplayFast.packedGroup 0 0x30016000402180228007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36283 : (runProg 6 (evenMask 217) (s36283,get4 s36283 0) p36283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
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
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h44 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36283 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3848,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z961,(R (R (R Z5598 u32 32) u96 96) u100 100),Z961,Z961⟩,⟨Z2154,Z6622,Z2154,Z2154⟩,⟨(R Z2989 u26 26),(R Z7291 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z162,(R (R (R Z4550 u32 32) u96 96) u126 126),Z162,Z162⟩,⟨(R Z1180 u88 88),Z5823,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u38 Z2363 38),Z6776,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3201 u30 30),(R (R (R Z7559 u44 44) u88 88) u108 108),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4994 u76 76) u93 93),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1471 u30 30),(R (R Z6082 u44 44) u108 108),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2570 113),(R Z6901 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3432,(R (R Z7782 u44 44) u108 108),Z3432,Z3432⟩⟩,⟨⟨Z689,(R Z5179 u78 78),Z689,Z689⟩,⟨(R Z1922 u102 102),Z6335,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2753,Z7114,Z2753,Z2753⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,(R (R (R Z5658 u32 32) u93 93) u96 96),Z980,Z980⟩,⟨(R Z2185 u108 108),(R (R Z6682 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3035 63),(R (R Z7372 u44 44) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4781,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1287 u93 93),(R Z5868 u126 126),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6812,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),Z7611,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5031 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u38 Z1723 38),Z6123,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2632 113),(R Z6957 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,(R (R Z7833 u44 44) u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z741 15),(R Z5251 u93 93),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2001 u40 40),Z6410,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2834 127),Z7170,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4206 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R Z5714 u32 32) u96 96) u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2300,Z6727,Z2300,Z2300⟩,⟨Z3082,(R (R Z7481 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u86 Z276 86),(R Z4863 u100 100),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1366,(R Z5974 u88 88),Z1366,Z1366⟩,⟨(R u49 Z2514 49),Z6848,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),Z7657,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5069 u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1788,(R Z6175 u82 82),Z1788,Z1788⟩,⟨Z2670,(R (R Z7011 u44 44) u108 108),Z2670,Z2670⟩,Z3543⟩,⟨⟨(R u15 Z759 15),(R Z5273 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6478,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R Z2883 u40 40),(R (R Z7211 u82 82) u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4472 u32 32) u93 93) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R (R Z5742 u32 32) u96 96) u126 126),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2345,Z6747,Z2345,Z2345⟩,⟨(R Z3120 u108 108),(R (R (R Z7526 u44 44) u88 88) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4925 u76 76) u93 93),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1403,Z6026,Z1403,Z1403⟩,⟨(R u113 Z2537 113),Z6878,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3345,Z7737,Z3345,Z3345⟩⟩,⟨⟨Z579,(R (R (R Z5142 u32 32) u78 78) u96 96),Z579,Z579⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6222 u82 82),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2701 49),(R (R Z7039 u82 82) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3585⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5436,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2116,Z6578,Z2116,Z2116⟩,⟨(R u49 Z2932 49),(R Z7254 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z967,(R (R Z5603 u32 32) u96 96),Z967,Z967⟩,⟨Z2167,(R (R Z6654 u44 44) u108 108),Z2167,Z2167⟩,⟨(R u90 Z2995 90),(R Z7310 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z179,(R (R Z4733 u76 76) u78 78),Z179,Z179⟩,⟨Z1201,(R Z5846 u126 126),Z1201,Z1201⟩,⟨Z2367,Z6791,Z2367,Z2367⟩,⟨(R u63 Z3233 63),(R Z7563 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6090,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2593 u82 82),(R (R (R Z6912 u44 44) u82 82) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3437,(R (R Z7789 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z5186 u78 78) u126 126),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u38 Z1931 38),(R Z6354 u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2767 38),Z7135,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z984,(R (R (R (R Z5662 u32 32) u93 93) u96 96) u126 126),Z984,Z984⟩,⟨Z2189,(R (R Z6687 u44 44) u108 108),Z2189,Z2189⟩,⟨(R u127 Z3049 127),(R (R Z7389 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4838 u32 32) u93 93) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5883,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6819,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),(R (R Z7624 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z470,(R Z5047 u76 76),Z470,Z470⟩,⟨Z1758,Z6138,Z1758,Z1758⟩,⟨(R u113 Z2636 113),Z6972,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3493,(R (R Z7843 u44 44) u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5258 u32 32) u96 96) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z2006 104),(R (R Z6431 u44 44) u108 108),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2846 127),(R Z7180 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4222,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5728 u32 32) u96 96),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2327,(R Z6731 u82 82),Z2327,Z2327⟩,⟨(R Z3095 u44 44),(R (R (R Z7496 u44 44) u88 88) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),Z4890,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1375,Z5992,Z1375,Z1375⟩,⟨(R u113 Z2525 113),(R (R Z6858 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3298 127),(R (R Z7673 u44 44) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5091 u32 32) u78 78) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1809,(R Z6195 u82 82),Z1809,Z1809⟩,⟨Z2682,(R (R Z7022 u44 44) u108 108),Z2682,Z2682⟩,Z3550⟩,⟨⟨(R u15 Z765 15),Z5285,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2083,Z6538,Z2083,Z2083⟩,⟨(R u104 Z2888 104),(R Z7218 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4525 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1133,(R (R (R Z5746 u32 32) u96 96) u126 126),Z1133,Z1133⟩,⟨(R u38 Z2350 38),(R Z6752 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3124,(R Z7530 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z353,(R Z4931 u76 76),Z353,Z353⟩,⟨(R (R Z1416 u26 26) u32 32),(R Z6035 u82 82),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R u49 Z2542 49),Z6882,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,Z7747,Z3375,Z3375⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z5146 u32 32) u78 78) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u38 Z1874 38),(R (R Z6275 u44 44) u108 108),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2718 49),(R Z7054 u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3593⟩,⟨⟨Z917,(R (R Z5456 u32 32) u96 96),Z917,Z917⟩,⟨Z2131,(R (R Z6584 u44 44) u108 108),Z2131,Z2131⟩,⟨(R u113 Z2947 113),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z972,(R (R (R Z5607 u32 32) u96 96) u126 126),Z972,Z972⟩,⟨Z2171,Z6663,Z2171,Z2171⟩,⟨(R u90 Z3007 90),(R Z7318 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4751 u78 78),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5854,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R Z6798 u88 88),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3238 63),Z7568,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6098,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),(R (R Z6927 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3454,(R (R Z7808 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5192 u78 78) u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1941 38),(R Z6370 u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2800 u102 102) u126 126),Z7150,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4008 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z988,(R Z5699 u93 93),Z988,Z988⟩,⟨Z2230,Z6706,Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4852 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z5951,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6826,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3260 127),Z7643,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z5055 u76 76) u126 126),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1762 u100 100),(R (R Z6150 u44 44) u108 108),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2655,Z6980,Z2655,Z2655⟩,⟨Z3500,(R (R Z7847 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5263 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2013 104),Z6454,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2852 127),(R Z7186 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4250 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1052 86),(R (R Z5732 u32 32) u96 96),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2331,Z6736,Z2331,Z2331⟩,⟨Z3101,(R Z7503 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4904 u76 76) u78 78),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1387,Z6007,Z1387,Z1387⟩,⟨(R u113 Z2529 113),(R (R Z6869 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R (R Z7680 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5117 u78 78) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1815 u100 100),(R Z6202 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2691,(R (R Z7029 u44 44) u108 108),Z2691,Z2691⟩,Z3559⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5297 u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2105,(R (R Z6551 u44 44) u108 108),Z2105,Z2105⟩,⟨(R u104 Z2902 104),(R Z7229 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3761⟩⟩,⟨⟨⟨Z141,(R (R Z4536 u32 32) u96 96),Z141,Z141⟩,⟨Z1154,(R (R Z5750 u32 32) u96 96),Z1154,Z1154⟩,⟨Z2355,(R Z6760 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3162 127),(R Z7537 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z375 u40 40),(R (R (R Z4955 u32 32) u76 76) u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 Z1424 90),Z6054,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2546 49),Z6891,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3394,(R (R Z7761 u44 44) u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5152 u78 78) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1897,Z6311,Z1897,Z1897⟩,⟨(R u113 Z2732 113),(R Z7085 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3613⟩,⟨⟨Z940,(R (R Z5461 u32 32) u96 96),Z940,Z940⟩,⟨Z2136,Z6606,Z2136,Z2136⟩,⟨(R u113 Z2956 113),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,Z5643,Z976,Z976⟩,⟨Z2181,(R (R Z6676 u44 44) u108 108),Z2181,Z2181⟩,⟨(R u63 Z3019 63),Z7340,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4772 u93 93),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1264 90),(R Z5859 u126 126),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6803 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3244 63),Z7601,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5015 u76 76) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6110,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6949 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3460,Z7812,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5236 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z6386 u88 88),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u63 Z2815 63),(R (R Z7164 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4146 u32 32) u78 78) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1005,(R (R (R Z5710 u32 32) u96 96) u100 100),Z1005,Z1005⟩,⟨(R Z2238 u108 108),(R Z6717 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3068,(R (R Z7463 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4856 u32 32) u96 96),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1341,Z5958,Z1341,Z1341⟩,⟨(R Z2503 u108 108),Z6844,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3265 63),Z7649,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5065 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1783,Z6158,Z1783,Z1783⟩,⟨Z2665,Z6999,Z2665,Z2665⟩,⟨Z3519,Z7852,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5267 u32 32) u96 96) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2066 104),(R (R Z6473 u44 44) u108 108),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2872,(R (R Z7203 u82 82) u88 88),Z2872,Z2872⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4428 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R (R Z5737 u32 32) u96 96) u126 126),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2341,(R (R Z6743 u44 44) u108 108),Z2341,Z2341⟩,⟨Z3112,(R Z7508 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4916 u76 76) u78 78),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1392,Z6014,Z1392,Z1392⟩,⟨(R u113 Z2533 113),(R (R Z6874 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,Z7684,Z3325,Z3325⟩⟩,⟨⟨Z568,(R (R (R (R Z5127 u32 32) u78 78) u93 93) u96 96),Z568,Z568⟩,⟨Z1828,(R (R (R Z6214 u44 44) u82 82) u108 108),Z1828,Z1828⟩,⟨(R Z2697 u100 100),Z7033,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5309 u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2110,Z6562,Z2110,Z2110⟩,⟨(R u49 Z2920 49),(R Z7235 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3765⟩⟩,⟨⟨⟨Z158,(R (R Z4543 u32 32) u96 96),Z158,Z158⟩,⟨Z1174,(R Z5779 u100 100),Z1174,Z1174⟩,⟨(R u38 Z2359 38),Z6767,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3188,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R Z379 u40 40),(R (R (R Z4980 u32 32) u76 76) u96 96),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1464,Z6067,Z1464,Z1464⟩,⟨(R u49 Z2550 49),Z6897,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3412,Z7766,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z659 79),(R Z5168 u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1917,Z6326,Z1917,Z1917⟩,⟨(R u113 Z2743 113),(R Z7093 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3637⟩,⟨⟨Z950,(R Z5493 u126 126),Z950,Z950⟩,⟨Z2144,(R (R Z6612 u44 44) u108 108),Z2144,Z2144⟩,⟨Z2966,(R (R (R Z7286 u44 44) u82 82) u108 108),Z2966,Z2966⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3849,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z964,(R (R Z5600 u32 32) u96 96),Z964,Z964⟩,⟨Z2155,Z6623,Z2155,Z2155⟩,⟨(R Z2990 u26 26),(R Z7292 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z164,(R (R (R Z4551 u32 32) u96 96) u126 126),Z164,Z164⟩,⟨Z1188,Z5828,Z1188,Z1188⟩,⟨Z2364,Z6777,Z2364,Z2364⟩,⟨(R Z3202 u30 30),(R (R (R Z7560 u44 44) u88 88) u108 108),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4999 u76 76) u93 93),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1553,(R (R Z6083 u44 44) u108 108),Z1553,Z1553⟩,⟨(R u113 Z2572 113),(R Z6905 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3433,Z7783,Z3433,Z3433⟩⟩,⟨⟨(R Z692 u30 30),(R Z5180 u78 78),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1923,Z6342,Z1923,Z1923⟩,⟨(R u38 Z2756 38),Z7129,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z981,(R (R (R Z5659 u32 32) u93 93) u96 96),Z981,Z981⟩,⟨(R Z2186 u108 108),(R (R Z6683 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3036 63),Z7374,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4783 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5871 u126 126),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6813 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R (R Z7618 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z455,(R Z5032 u76 76),Z455,Z455⟩,⟨(R u38 Z1724 38),Z6130,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u113 Z2633 113),Z6965,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,(R (R Z7834 u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z742 79),(R Z5253 u93 93),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2002 u40 40),Z6414,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2837 127),(R (R Z7174 u82 82) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4210 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R (R Z5715 u32 32) u96 96) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2318,Z6728,Z2318,Z2318⟩,⟨Z3084,Z7488,Z3084,Z3084⟩⟩,⟨⟨(R u86 Z285 86),Z4876,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1369,Z5978,Z1369,Z1369⟩,⟨(R u49 Z2515 49),(R (R Z6851 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),(R (R Z7662 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z5070 u78 78),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1789,(R (R Z6178 u82 82) u88 88),Z1789,Z1789⟩,⟨Z2671,Z7012,Z2671,Z2671⟩,Z3545⟩,⟨⟨(R u15 Z760 15),(R Z5274 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6482,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z2884 u40 40),(R (R Z7212 u82 82) u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4515 u32 32) u96 96) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1129,(R (R Z5743 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2347,(R Z6748 u82 82),Z2347,Z2347⟩,⟨(R Z3121 u108 108),(R Z7527 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1404,Z6030,Z1404,Z1404⟩,⟨(R u113 Z2538 113),Z6879,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3351,Z7739,Z3351,Z3351⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z5143 u32 32) u78 78) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6226 u82 82),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2706 49),(R Z7043 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3586⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5443 u32 32) u93 93) u96 96),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2121,Z6579,Z2121,Z2121⟩,⟨(R u113 Z2940 113),(R Z7255 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,(R (R Z5604 u32 32) u96 96),Z969,Z969⟩,⟨Z2168,(R (R Z6655 u44 44) u108 108),Z2168,Z2168⟩,⟨(R u90 Z3001 90),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4734 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5849 u126 126),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u38 Z2368 38),(R Z6793 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3234 63),(R Z7564 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6091,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,(R Z6913 u82 82),Z2594,Z2594⟩,⟨Z3439,(R (R Z7790 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R Z696 u30 30),(R Z5187 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u38 Z1932 38),(R Z6362 u88 88),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2775 u22 22),(R (R Z7140 u44 44) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3654⟩⟩,⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨Z985,(R (R Z5667 u93 93) u100 100),Z985,Z985⟩,⟨(R Z2212 u44 44),Z6694,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),(R (R Z7390 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4839 u93 93) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5899 u88 88),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6820,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3256 127),(R (R Z7625 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z472,(R (R Z5050 u76 76) u126 126),Z472,Z472⟩,⟨(R (R Z1759 u100 100) u102 102),Z6139,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2645,Z6974,Z2645,Z2645⟩,⟨Z3495,(R (R Z7844 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5260 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2007 104),Z6434,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2847 127),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4230,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z5729 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2328,Z6733,Z2328,Z2328⟩,⟨(R Z3096 u44 44),(R Z7497 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),Z4891,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1376,Z5994,Z1376,Z1376⟩,⟨(R u113 Z2526 113),Z6859,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R (R Z3316 u96 96) u126 126),Z7674,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5095 u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1812 u100 100),(R Z6196 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2684,Z7023,Z2684,Z2684⟩,Z3551⟩,⟨⟨(R u15 Z767 15),Z5293,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2084,Z6539,Z2084,Z2084⟩,⟨(R u104 Z2891 104),(R Z7219 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4527 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1135,(R (R Z5747 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2351,(R Z6754 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3127 63),(R Z7533 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z356,(R Z4934 u76 76),Z356,Z356⟩,⟨(R Z1418 u26 26),Z6042,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2543 49),Z6883,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,(R (R Z7754 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z618,(R (R (R (R Z5147 u32 32) u78 78) u96 96) u126 126),Z618,Z618⟩,⟨(R u38 Z1875 38),(R (R Z6276 u44 44) u108 108),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2719 49),(R (R Z7063 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3594⟩,⟨⟨Z936,(R (R Z5457 u32 32) u96 96),Z936,Z936⟩,⟨Z2133,Z6590,Z2133,Z2133⟩,⟨(R u113 Z2952 113),(R Z7268 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,(R Z5611 u100 100),Z973,Z973⟩,⟨Z2172,Z6666,Z2172,Z2172⟩,⟨(R u90 Z3011 90),(R Z7319 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z4757 u32 32) u78 78) u96 96),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1235,(R Z5856 u126 126),Z1235,Z1235⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R Z6800 u88 88),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3239 63),(R (R Z7573 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6102 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2607 49),Z6929,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3455,(R (R Z7809 u44 44) u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5211 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1942 38),(R Z6378 u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2806,Z7151,Z2806,Z2806⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4078 u32 32) u76 76) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,(R Z5703 u93 93),Z989,Z989⟩,⟨Z2235,Z6710,Z2235,Z2235⟩,⟨(R u127 Z3061 127),(R Z7409 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4853 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1330 90),Z5954,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u104 Z2494 104),Z6827,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3261 127),Z7644,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z5061 u78 78) u93 93),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1763 u102 102),(R (R Z6151 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2656,Z6993,Z2656,Z2656⟩,⟨Z3501,(R (R Z7848 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5264 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2029,Z6455,Z2029,Z2029⟩,⟨Z2855,(R Z7194 u82 82),Z2855,Z2855⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4326 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1053 86),(R (R Z5734 u32 32) u96 96),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2338,Z6738,Z2338,Z2338⟩,⟨Z3106,(R Z7504 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R (R Z4910 u32 32) u76 76) u78 78) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1388,(R (R Z6009 u44 44) u108 108),Z1388,Z1388⟩,⟨(R u113 Z2530 113),Z6871,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3322,(R (R Z7681 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z557 79),(R Z5123 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1817,(R Z6203 u82 82),Z1817,Z1817⟩,⟨(R Z2694 u100 100),(R (R Z7030 u44 44) u108 108),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3560⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5300,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2107,Z6555,Z2107,Z2107⟩,⟨(R Z2907 u88 88),(R Z7230 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3762⟩⟩,⟨⟨⟨Z146,(R (R Z4538 u32 32) u96 96),Z146,Z146⟩,⟨Z1155,(R (R (R Z5751 u32 32) u96 96) u126 126),Z1155,Z1155⟩,⟨(R u38 Z2356 38),(R Z6761 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3164 127),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z4956 u76 76) u100 100),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1429,Z6062,Z1429,Z1429⟩,⟨(R u49 Z2547 49),Z6892,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,(R (R Z7762 u44 44) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5153 u78 78) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1911,Z6312,Z1911,Z1911⟩,⟨(R u113 Z2733 113),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3620⟩,⟨⟨Z941,(R (R Z5462 u32 32) u96 96),Z941,Z941⟩,⟨Z2141,Z6607,Z2141,Z2141⟩,⟨(R u113 Z2958 113),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z977,(R (R (R (R Z5653 u32 32) u93 93) u96 96) u100 100),Z977,Z977⟩,⟨Z2182,(R (R Z6678 u44 44) u108 108),Z2182,Z2182⟩,⟨(R u63 Z3023 63),(R (R Z7357 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4773 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1265 90),Z5863,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6804 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),Z7604,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5017 u76 76) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6114 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6951 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3462,Z7813,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z734 15),Z5241,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z6390 u88 88),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u63 Z2824 63),(R (R Z7165 u44 44) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4148 u32 32) u78 78) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1006,(R (R (R Z5711 u32 32) u96 96) u100 100),Z1006,Z1006⟩,⟨(R Z2240 u108 108),Z6721,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3071,(R (R Z7474 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4857 u32 32) u96 96),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1343,Z5959,Z1343,Z1343⟩,⟨(R u49 Z2509 49),Z6845,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z7650,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z512,(R Z5066 u78 78),Z512,Z512⟩,⟨Z1785,Z6162,Z1785,Z1785⟩,⟨Z2666,Z7000,Z2666,Z2666⟩,Z3524⟩,⟨⟨(R u79 Z755 79),(R Z5269 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2076 104),(R (R Z6474 u44 44) u108 108),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2874,(R (R Z7205 u82 82) u88 88),Z2874,Z2874⟩,Z3719⟩⟩,⟨⟨⟨Z113,(R (R (R Z4469 u32 32) u93 93) u96 96),Z113,Z113⟩,⟨(R u94 (R u86 Z1111 86) 94),(R (R Z5739 u32 32) u96 96),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2342,Z6744,Z2342,Z2342⟩,⟨Z3115,(R Z7509 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4917 u76 76) u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1393,Z6015,Z1393,Z1393⟩,⟨(R u113 Z2534 113),(R (R Z6875 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,Z7685,Z3326,Z3326⟩⟩,⟨⟨Z573,(R (R (R (R Z5138 u32 32) u78 78) u96 96) u100 100),Z573,Z573⟩,⟨Z1834,(R (R (R Z6215 u44 44) u82 82) u108 108),Z1834,Z1834⟩,⟨(R Z2698 u100 100),Z7034,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3577⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5311 u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2112,Z6564,Z2112,Z2112⟩,⟨(R u49 Z2921 49),(R Z7249 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3767⟩⟩,⟨⟨⟨Z159,(R (R Z4544 u32 32) u96 96),Z159,Z159⟩,⟨(R Z1176 u88 88),(R Z5784 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2360,Z6769,Z2360,Z2360⟩,⟨Z3194,(R Z7553 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4981 u76 76) u100 100),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1465,Z6070,Z1465,Z1465⟩,⟨(R u49 Z2551 49),Z6898,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3417,Z7767,Z3417,Z3417⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z5173 u78 78),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R Z1918 u102 102),(R (R Z6330 u44 44) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2744 113),(R Z7094 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3639⟩,⟨⟨Z951,Z5504,Z951,Z951⟩,⟨Z2145,Z6614,Z2145,Z2145⟩,⟨Z2968,(R Z7287 u82 82),Z2968,Z2968⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z965,(R (R Z5601 u32 32) u96 96),Z965,Z965⟩,⟨Z2156,Z6624,Z2156,Z2156⟩,⟨(R Z2991 u26 26),(R (R Z7302 u44 44) u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z165,(R (R (R Z4552 u32 32) u96 96) u126 126),Z165,Z165⟩,⟨Z1189,Z5833,Z1189,Z1189⟩,⟨(R u38 Z2365 38),(R (R Z6788 u44 44) u108 108),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3203 u30 30),(R Z7561 u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6084 u44 44) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6907 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3434,(R (R Z7787 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z693,(R (R Z5182 u78 78) u126 126),Z693,Z693⟩,⟨(R u38 Z1929 38),Z6346,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2761 38),(R (R Z7132 u44 44) u108 108),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,(R (R (R Z5660 u32 32) u93 93) u96 96),Z982,Z982⟩,⟨Z2187,(R (R Z6684 u44 44) u108 108),Z2187,Z2187⟩,⟨(R u63 Z3037 63),(R (R Z7383 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4802 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1317 90),(R Z5872 u126 126),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6815,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),Z7620,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z459,(R (R Z5035 u76 76) u126 126),Z459,Z459⟩,⟨(R u38 Z1725 38),Z6134,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2634 113),(R (R Z6966 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,(R (R Z7835 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z743 79),(R Z5254 u93 93),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2003,Z6418,Z2003,Z2003⟩,⟨(R u127 Z2840 127),(R Z7176 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4212 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1020 u82 82),(R (R (R (R Z5716 u32 32) u96 96) u100 100) u126 126),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2319,Z6729,Z2319,Z2319⟩,⟨Z3086,(R Z7489 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4879,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1370,Z5982,Z1370,Z1370⟩,⟨(R u49 Z2518 49),Z6852,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),Z7663,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z5071 u78 78),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1791,(R Z6182 u82 82),Z1791,Z1791⟩,⟨Z2678,Z7014,Z2678,Z2678⟩,Z3546⟩,⟨⟨(R u15 Z762 15),(R Z5275 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6486,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R Z2885 u40 40),(R (R Z7213 u82 82) u88 88),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4516 u32 32) u96 96) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1130,(R (R Z5744 u32 32) u96 96),Z1130,Z1130⟩,⟨Z2348,(R Z6749 u82 82),Z2348,Z2348⟩,⟨(R Z3122 u108 108),(R Z7528 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4927 u76 76) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1414,Z6031,Z1414,Z1414⟩,⟨(R u113 Z2540 113),Z6880,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,(R (R Z7743 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5144 u32 32) u78 78) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1871,(R Z6230 u82 82),Z1871,Z1871⟩,⟨(R u49 Z2707 49),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3589⟩,⟨⟨(R Z888 u26 26),(R Z5447 u93 93),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2125,(R (R Z6582 u44 44) u108 108),Z2125,Z2125⟩,⟨(R u113 Z2943 113),(R Z7256 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3862,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R (R Z5605 u32 32) u96 96),Z970,Z970⟩,⟨Z2169,Z6659,Z2169,Z2169⟩,⟨Z3005,(R Z7316 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R Z4740 u32 32) u76 76) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z5852 u126 126),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2375,(R Z6794 u88 88),Z2375,Z2375⟩,⟨(R u63 Z3235 63),(R Z7565 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6094,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2595 49),(R Z6914 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3451,Z7791,Z3451,Z3451⟩⟩,⟨⟨(R Z697 u30 30),(R Z5188 u78 78),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u38 Z1933 38),(R Z6364 u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u86 Z2783 86),Z7144,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,(R (R (R Z5671 u93 93) u100 100) u126 126),Z986,Z986⟩,⟨(R Z2214 u44 44),Z6695,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),Z7395,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1324 90),(R (R Z5935 u44 44) u108 108),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2477 u44 44),Z6821,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3257 127),(R (R Z7626 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z5053 u76 76) u126 126),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6146,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2647,(R (R Z6977 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3496,(R (R Z7845 u44 44) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5261 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2009 104),Z6438,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2849 127),(R Z7184 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3701⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4238,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1046 u22 22),(R (R Z5730 u32 32) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2329,(R Z6734 u88 88),Z2329,Z2329⟩,⟨(R Z3097 u44 44),(R Z7498 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4893 u126 126),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1381,Z5998,Z1381,Z1381⟩,⟨(R u113 Z2527 113),Z6860,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,(R (R Z7678 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5101 u78 78) u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1813 u100 100),(R Z6198 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2686,(R (R Z7027 u44 44) u108 108),Z2686,Z2686⟩,Z3553⟩,⟨⟨(R u79 Z793 79),Z5294,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2086,Z6540,Z2086,Z2086⟩,⟨(R u104 Z2897 104),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4528 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1136,(R (R Z5748 u32 32) u96 96),Z1136,Z1136⟩,⟨Z2352,(R Z6756 u82 82),Z2352,Z2352⟩,⟨(R u63 Z3128 63),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z359,(R Z4935 u76 76),Z359,Z359⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z6046 u88 88),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u49 Z2544 49),(R Z6884 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,(R (R Z7759 u44 44) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5149 u78 78) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u38 Z1879 38),(R Z6294 u88 88),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2727 113),(R (R Z7077 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3595⟩,⟨⟨Z938,(R (R Z5458 u32 32) u96 96),Z938,Z938⟩,⟨Z2134,Z6594,Z2134,Z2134⟩,⟨(R u113 Z2953 113),(R Z7269 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,(R Z5614 u100 100),Z974,Z974⟩,⟨Z2179,(R (R Z6674 u44 44) u108 108),Z2179,Z2179⟩,⟨(R Z3012 u126 126),(R (R Z7327 u44 44) u108 108),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨Z194,(R Z4764 u78 78),Z194,Z194⟩,⟨(R Z1259 u26 26),Z5857,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z6801 u44 44) u88 88) u108 108),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3241 63),(R (R Z7592 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5011 u32 32) u76 76) u96 96) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6103 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2609 49),(R (R Z6941 u44 44) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3456,(R (R Z7810 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z730 15),(R Z5212 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1943 38),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2808 63),(R (R Z7158 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z990,(R (R Z5707 u93 93) u126 126),Z990,Z990⟩,⟨(R Z2236 u108 108),Z6713,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z7429 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z244,(R (R Z4854 u32 32) u96 96),Z244,Z244⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5955,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u104 Z2495 104),Z6840,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3263 127),(R (R Z7647 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u90 Z495 90),(R (R (R Z5062 u32 32) u78 78) u96 96),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1765,Z6154,Z1765,Z1765⟩,⟨Z2661,(R (R Z6996 u44 44) u108 108),Z2661,Z2661⟩,⟨Z3505,Z7849,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5265 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2064 104),Z6458,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2859,(R (R (R Z7197 u44 44) u82 82) u108 108),Z2859,Z2859⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4328 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1059 86),(R (R Z5735 u32 32) u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2339,Z6739,Z2339,Z2339⟩,⟨Z3108,(R Z7506 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4911 u76 76) u78 78) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1389,(R (R Z6010 u44 44) u108 108),Z1389,Z1389⟩,⟨(R u113 Z2531 113),Z6872,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3323,Z7682,Z3323,Z3323⟩⟩,⟨⟨(R Z562 u76 76),(R Z5125 u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1821,(R Z6210 u82 82),Z1821,Z1821⟩,⟨Z2695,Z7031,Z2695,Z2695⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5307,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2108,Z6558,Z2108,Z2108⟩,⟨Z2912,(R (R (R Z7233 u44 44) u82 82) u108 108),Z2912,Z2912⟩,Z3763⟩⟩,⟨⟨⟨Z150,(R (R Z4540 u32 32) u96 96),Z150,Z150⟩,⟨Z1167,(R (R (R Z5752 u32 32) u96 96) u126 126),Z1167,Z1167⟩,⟨(R u38 Z2357 38),(R Z6762 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R (R Z3175 u93 93) u126 126),(R Z7542 u88 88),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4960 u76 76),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u90 Z1435 90),Z6064,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2548 49),Z6893,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3397,Z7763,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5155 u78 78) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1912,Z6314,Z1912,Z1912⟩,⟨(R u113 Z2738 113),(R Z7091 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3632⟩,⟨⟨Z948,(R (R (R Z5463 u32 32) u96 96) u126 126),Z948,Z948⟩,⟨Z2142,(R (R Z6610 u44 44) u108 108),Z2142,Z2142⟩,⟨Z2961,(R (R (R Z7284 u44 44) u82 82) u108 108),Z2961,Z2961⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z978,(R (R (R Z5655 u32 32) u93 93) u96 96),Z978,Z978⟩,⟨(R Z2183 u108 108),(R (R Z6679 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3024 63),Z7359,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4774 u100 100),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1271 90),Z5864,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6805 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z7607 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5018 u76 76) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6118,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3463,Z7815,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5247 u32 32) u93 93) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z6394 u88 88),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u63 Z2826 63),(R (R Z7166 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4174 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1016,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1016,Z1016⟩,⟨Z2241,Z6723,Z2241,Z2241⟩,⟨Z3073,(R (R Z7479 u44 44) u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u38 Z262 38),(R (R (R Z4858 u32 32) u96 96) u126 126),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1356,(R Z5962 u82 82),Z1356,Z1356⟩,⟨(R u49 Z2510 49),Z6846,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),(R (R Z7655 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z5067 u78 78),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1786,Z6166,Z1786,Z1786⟩,⟨Z2667,(R (R Z7004 u44 44) u108 108),Z2667,Z2667⟩,Z3536⟩,⟨⟨(R u79 Z757 79),(R Z5270 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R (R Z6475 u44 44) u108 108),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R Z2880 u40 40),(R (R Z7207 u82 82) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4470 u32 32) u93 93) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1112 86),(R (R Z5740 u32 32) u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2343,Z6745,Z2343,Z2343⟩,⟨(R Z3118 u108 108),(R Z7510 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4918 u76 76) u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,Z6018,Z1394,Z1394⟩,⟨(R u113 Z2535 113),(R (R Z6876 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3331,Z7733,Z3331,Z3331⟩⟩,⟨⟨Z576,(R (R (R Z5140 u32 32) u78 78) u96 96),Z576,Z576⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6218 u82 82),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2699 u100 100),Z7036,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5312 u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2113,Z6566,Z2113,Z2113⟩,⟨(R u49 Z2927 49),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3771⟩⟩,⟨⟨⟨Z160,(R (R Z4546 u32 32) u96 96),Z160,Z160⟩,⟨(R Z1177 u88 88),(R (R Z5788 u100 100) u126 126),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2361,(R (R Z6774 u44 44) u108 108),Z2361,Z2361⟩,⟨Z3198,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u104 Z386 104),(R (R (R (R Z4991 u32 32) u76 76) u93 93) u96 96),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1468 u30 30),Z6072,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2568 113),Z6899,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3418,Z7768,Z3418,Z3418⟩⟩,⟨⟨Z676,(R Z5174 u78 78),Z676,Z676⟩,⟨(R Z1919 u102 102),(R (R Z6331 u44 44) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2745 113),(R (R Z7102 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3641⟩,⟨⟨Z952,(R (R (R Z5587 u32 32) u93 93) u96 96),Z952,Z952⟩,⟨Z2146,Z6615,Z2146,Z2146⟩,⟨Z2977,(R Z7288 u82 82),Z2977,Z2977⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z966,(R (R Z5602 u32 32) u96 96),Z966,Z966⟩,⟨(R Z2158 u44 44),Z6626,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2994,(R Z7308 u88 88),Z2994,Z2994⟩⟩,⟨⟨Z173,Z4710,Z173,Z173⟩,⟨Z1192,Z5843,Z1192,Z1192⟩,⟨(R u38 Z2366 38),Z6790,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3232 63),(R Z7562 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z406,(R (R (R Z5004 u32 32) u76 76) u96 96),Z406,Z406⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6086,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6909 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3436,(R (R Z7788 u44 44) u108 108),Z3436,Z3436⟩⟩,⟨⟨(R Z694 u30 30),(R Z5183 u78 78),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u38 Z1930 38),(R Z6350 u88 88),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2764,Z7134,Z2764,Z2764⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,(R (R (R Z5661 u32 32) u93 93) u96 96),Z983,Z983⟩,⟨(R Z2188 u108 108),(R (R Z6686 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3045 127),(R (R Z7388 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4827 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1318 90),Z5879,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2454,Z6817,Z2454,Z2454⟩,⟨(R u127 Z3253 127),(R (R Z7623 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z460,(R Z5043 u76 76),Z460,Z460⟩,⟨Z1736,Z6135,Z1736,Z1736⟩,⟨(R u113 Z2635 113),Z6967,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,(R (R Z7836 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z744 79),(R Z5256 u93 93),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2004 104),(R (R Z6430 u44 44) u108 108),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2841 127),(R Z7178 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4214 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1021 u88 88),(R (R Z5725 u32 32) u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2326,Z6730,Z2326,Z2326⟩,⟨(R Z3094 u44 44),(R Z7491 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z300,Z4883,Z300,Z300⟩,⟨Z1371,Z5990,Z1371,Z1371⟩,⟨(R u49 Z2524 49),Z6854,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3296 127),Z7665,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z5072 u78 78) u126 126),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1808,(R Z6194 u82 82),Z1808,Z1808⟩,⟨Z2680,Z7015,Z2680,Z2680⟩,Z3547⟩,⟨⟨(R u15 Z763 15),(R (R Z5276 u100 100) u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6534,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨Z2886,(R (R Z7214 u82 82) u88 88),Z2886,Z2886⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4524 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1132,(R (R Z5745 u32 32) u96 96),Z1132,Z1132⟩,⟨Z2349,(R (R Z6750 u82 82) u88 88),Z2349,Z2349⟩,⟨(R Z3123 u108 108),(R Z7529 u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z349,(R Z4929 u76 76),Z349,Z349⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z6034 u82 82),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2541,Z6881,Z2541,Z2541⟩,⟨Z3357,Z7744,Z3357,Z3357⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z5145 u32 32) u78 78) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u38 Z1873 38),(R (R Z6274 u44 44) u108 108),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2713 49),(R Z7051 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3591⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5454 u32 32) u96 96) u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2130,(R (R Z6583 u44 44) u108 108),Z2130,Z2130⟩,⟨(R u113 Z2946 113),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R (R Z5606 u32 32) u96 96),Z971,Z971⟩,⟨Z2170,Z6662,Z2170,Z2170⟩,⟨(R u90 Z3006 90),(R Z7317 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4746 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1205 u22 22),Z5853,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z6796 u88 88),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u63 Z3237 63),(R Z7566 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6096,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6915 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3452,(R (R Z7803 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5189 u78 78) u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1934 38),(R Z6366 u88 88),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u86 Z2792 86),(R (R Z7147 u44 44) u108 108),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z987,(R Z5691 u93 93),Z987,Z987⟩,⟨Z2229,Z6702,Z2229,Z2229⟩,⟨(R u127 Z3056 127),Z7397,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4851 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5943,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R Z2478 u40 40),(R (R Z6824 u44 44) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3259 127),Z7627,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z5054 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6147,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2652,Z6979,Z2652,Z2652⟩,⟨Z3498,(R (R Z7846 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5262 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2010 104),Z6442,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2850 127),(R Z7185 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3703⟩⟩,⟨⟨⟨Z88,Z4242,Z88,Z88⟩,⟨(R Z1048 u22 22),(R (R (R Z5731 u32 32) u96 96) u126 126),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2330,Z6735,Z2330,Z2330⟩,⟨Z3099,(R Z7502 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z317 15),Z4894,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1382,Z6006,Z1382,Z1382⟩,⟨(R u113 Z2528 113),Z6861,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,(R (R Z7679 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5116 u32 32) u78 78) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1814 u100 100),(R Z6199 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2688,(R (R Z7028 u44 44) u108 108),Z2688,Z2688⟩,Z3555⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),Z5295,(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨Z2104,(R (R Z6550 u44 44) u108 108),Z2104,Z2104⟩,⟨(R u104 Z2899 104),(R Z7228 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3760⟩⟩,⟨⟨⟨Z139,(R (R Z4532 u32 32) u96 96),Z139,Z139⟩,⟨Z1148,(R (R (R Z5749 u32 32) u96 96) u126 126),Z1148,Z1148⟩,⟨Z2354,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2354,Z2354⟩,⟨(R u63 Z3140 63),(R Z7535 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z365,(R (R Z4936 u76 76) u126 126),Z365,Z365⟩,⟨(R u90 Z1422 90),Z6050,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2545 49),Z6888,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3393,(R (R Z7760 u44 44) u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5151 u78 78) u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u38 Z1880 38),Z6310,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2731 113),Z7080,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3596⟩,⟨⟨Z939,(R (R Z5460 u32 32) u96 96),Z939,Z939⟩,⟨Z2135,Z6598,Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R Z7270 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z975,Z5635,Z975,Z975⟩,⟨Z2180,(R (R Z6675 u44 44) u108 108),Z2180,Z2180⟩,⟨Z3018,(R (R Z7338 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z200 1),Z4771,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1260 u26 26),Z5858,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6802 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3242 63),(R (R Z7600 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5013 u76 76) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6107,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6947 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R (R Z7811 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z731 15),Z5215,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1944 38),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2814 63),(R (R Z7163 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4122 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,(R (R (R Z5709 u32 32) u96 96) u100 100),Z1004,Z1004⟩,⟨(R Z2237 u108 108),(R Z6714 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z7448 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z247,(R (R Z4855 u32 32) u96 96),Z247,Z247⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5957,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u104 Z2500 104),(R (R Z6843 u44 44) u108 108),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3264,Z7648,Z3264,Z3264⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z5063 u78 78) u100 100),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1770,Z6155,Z1770,Z1770⟩,⟨Z2664,Z6997,Z2664,Z2664⟩,⟨Z3517,Z7850,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5266 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2065 104),Z6462,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2860,(R (R Z7202 u82 82) u88 88),Z2860,Z2860⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4426 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1075 u93 93),(R (R Z5736 u32 32) u96 96),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2340,Z6740,Z2340,Z2340⟩,⟨Z3110,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4913 u76 76) u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1390,(R (R Z6011 u44 44) u108 108),Z1390,Z1390⟩,⟨(R u113 Z2532 113),Z6873,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,Z7683,Z3324,Z3324⟩⟩,⟨⟨Z567,(R (R Z5126 u78 78) u126 126),Z567,Z567⟩,⟨Z1822,(R Z6211 u82 82),Z1822,Z1822⟩,⟨(R Z2696 u100 100),Z7032,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3574⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5308,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2109,Z6559,Z2109,Z2109⟩,⟨(R u49 Z2917 49),(R Z7234 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3764⟩⟩,⟨⟨⟨Z156,(R (R Z4542 u32 32) u96 96),Z156,Z156⟩,⟨Z1168,(R Z5777 u100 100),Z1168,Z1168⟩,⟨Z2358,(R Z6763 u82 82),Z2358,Z2358⟩,⟨Z3182,(R Z7544 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R Z378 u40 40),(R Z4962 u76 76),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6066,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2549 49),(R (R Z6896 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3399,Z7764,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5156 u78 78) u100 100) u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1913,Z6318,Z1913,Z1913⟩,⟨(R u113 Z2739 113),(R Z7092 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3633⟩,⟨⟨Z949,(R Z5465 u100 100),Z949,Z949⟩,⟨Z2143,(R (R Z6611 u44 44) u108 108),Z2143,Z2143⟩,⟨Z2965,(R (R (R Z7285 u44 44) u82 82) u108 108),Z2965,Z2965⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z979,(R (R (R Z5656 u32 32) u93 93) u96 96),Z979,Z979⟩,⟨(R Z2184 u108 108),(R (R Z6680 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3025 63),(R (R Z7365 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z211 1),Z4780,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1277,(R Z5865 u126 126),Z1277,Z1277⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6808,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),Z7608,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5019 u76 76) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1712,Z6122,Z1712,Z1712⟩,⟨(R u113 Z2624 113),(R Z6955 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,Z7817,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5248 u93 93) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1977,(R Z6398 u88 88),Z1977,Z1977⟩,⟨Z2829,Z7167,Z2829,Z2829⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4202,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5713 u32 32) u96 96) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2295,(R (R Z6726 u44 44) u108 108),Z2295,Z2295⟩,⟨Z3075,(R (R Z7480 u44 44) u108 108),Z3075,Z3075⟩⟩,⟨⟨(R Z268 u22 22),(R Z4860 u100 100),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1364,Z5970,Z1364,Z1364⟩,⟨(R u49 Z2511 49),Z6847,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),Z7656,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z5068 u78 78),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1787,(R Z6174 u82 82),Z1787,Z1787⟩,⟨Z2669,Z7008,Z2669,Z2669⟩,Z3540⟩,⟨⟨Z758,(R Z5272 u100 100),Z758,Z758⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R (R Z6476 u44 44) u108 108),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R Z2882 u40 40),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4471 u32 32) u93 93) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R (R Z5741 u32 32) u96 96),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2344,Z6746,Z2344,Z2344⟩,⟨Z3119,(R Z7523 u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4920 u76 76) u78 78) u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1402,Z6022,Z1402,Z1402⟩,⟨(R u113 Z2536 113),(R (R Z6877 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3341,(R (R Z7736 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z577,(R (R (R Z5141 u32 32) u78 78) u96 96),Z577,Z577⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6219 u82 82),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2700,(R Z7037 u82 82),Z2700,Z2700⟩,Z3579⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z5432 u32 32) u96 96),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2115,Z6570,Z2115,Z2115⟩,⟨(R u49 Z2930 49),(R Z7253 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3773⟩⟩,⟨⟨⟨Z161,(R (R (R Z4549 u32 32) u96 96) u126 126),Z161,Z161⟩,⟨(R Z1179 u88 88),Z5821,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u38 Z2362 38),Z6775,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3200 u30 30),(R (R (R Z7558 u44 44) u88 88) u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u104 Z392 104),(R (R (R Z4992 u76 76) u93 93) u100 100),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1470 u30 30),Z6078,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2569 113),Z6900,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3420,(R (R Z7771 u44 44) u108 108),Z3420,Z3420⟩⟩,⟨⟨Z682,(R (R Z5177 u78 78) u126 126),Z682,Z682⟩,⟨(R Z1920 u102 102),Z6334,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2750,(R (R Z7113 u44 44) u108 108),Z2750,Z2750⟩,Z3642⟩,⟨⟨Z960,(R (R Z5597 u93 93) u126 126),Z960,Z960⟩,⟨Z2153,Z6618,Z2153,Z2153⟩,⟨(R Z2988 u26 26),(R Z7290 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36283 ok36283)
