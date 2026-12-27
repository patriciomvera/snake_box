import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s40286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 7969822193439333613606) (lf 57349)) (node (lf 1826959) (lf 1080987068958376032) (lf 1826959) (lf 1826959)) (node (lf 12027664488512300269574) (lf 12885590080) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 1004423677678944344) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731907717) (lf 3383707) (lf 990895278289027120) (lf 9731907717)) (node (lf 129205167055019) (lf 7600923328666862616592) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532684431) (lf 1080966173204283450) (lf 131405532684431) (lf 131405532684431)) (node (lf 16913440996) (lf 990866690986868744) (lf 16913440996) (lf 16913440996))) (node (node (lf 87970662170764) (lf 963859940924637212) (lf 7969885253729721565240) (lf 87970662170764)) (node (lf 65424633159703) (lf 927847081589604376) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882073) (lf 9298240000213807661152) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007711) (lf 765693303735009300) (lf 1007711) (lf 1007711))) (node (node (lf 12550643867) (lf 1008913531129298998) (lf 1098999269853724760) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 8265105201110486532124) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095537232) (lf 103360468844592) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3375389) (lf 134151827439652) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3359063) (lf 8707854085975643488294) (lf 1204363)) (node (lf 12953329809) (lf 963849490866044944) (lf 12953329809) (lf 12953329809)) (node (lf 1630345) (lf 16107044948) (lf 1630345) (lf 1630345)) (node (lf 16175177963) (lf 6936642379230459625480) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624500363) (lf 927831143100301328) (lf 129749620490288) (lf 13624500363)) (node (lf 131403384971407) (lf 79172890951696) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020456222141603906) (lf 9298122889031309770816) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1693423836756377656) (lf 134149814124556) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 14161240211) (lf 107213658685480) (lf 1098999267706241080) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 131948912214040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 105013292859412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958111) (lf 7969795161945964691476) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280076) (lf 1008913531397734458) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105565801365660) (lf 138549740404776) (lf 105565801365660) (lf 105565801365660)) (node (lf 1892581) (lf 990896933328093234) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 882806686598234148) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 1098981674580410410) (lf 9463472261)) (node (lf 100617059377319) (lf 92368640737296) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893197963) (lf 16912449656) (lf 13893197963) (lf 13893197963)) (node (lf 16040943791) (lf 6789149491433807593480) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 1597464) (lf 7748479285549995622450) (lf 1171471)) (node (lf 62126769446929) (lf 963856087935844376) (lf 62126769446929) (lf 62126769446929)) (node (lf 51132995625029) (lf 8855401038958056620110) (lf 51132995625029) (lf 51132995625029)) (node (lf 14020102025499227553884) (lf 828739302619283468) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10000416900) (lf 14631329882) (lf 1098987173883461700) (lf 10000416900)) (node (lf 8120639529) (lf 100066027552796) (lf 8120639529) (lf 8120639529)) (node (lf 51133398294557) (lf 134153237594132) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050817) (lf 7748479269057321205780) (lf 17249050817) (lf 17249050817))) (node (node (lf 121508719730837) (lf 1008919579315667022) (lf 121508719730837) (lf 121508719730837)) (node (lf 96718788228421268288241712) (lf 1008898683561574440) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876069) (lf 134153573490756) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 1062957271447273508) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3375481) (lf 846777889042399280) (lf 11208417415)) (node (lf 26940786663433) (lf 117657408552976) (lf 26940786663433) (lf 26940786663433)) (node (lf 120959836651660) (lf 9298167915131978907694) (lf 120959836651660) (lf 120959836651660)) (node (lf 7718199347) (lf 7231952413996934955016) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 13087211544) (lf 1098999267303587890) (lf 1187857)) (node (lf 4094107699) (lf 15033171992) (lf 4094107699) (lf 4094107699)) (node (lf 135804250415315) (lf 1008926169741606996) (lf 135804250415315) (lf 135804250415315)) (node (lf 141304224653501) (lf 801722100888141844) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 48929945329673) (lf 963877534318641198) (lf 1098993771087544390) (lf 48929945329673)) (node (lf 67623924949035) (lf 9297942725255005323292) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980386013) (lf 16376389668) (lf 16980386013) (lf 16980386013)) (node (lf 3178765) (lf 7969939277134040809492) (lf 3178765) (lf 3178765))) (node (node (lf 188431) (lf 138551552344148) (lf 188431) (lf 188431)) (node (lf 1614019) (lf 113261912113206) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 134155385520202) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 134154914824228) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 90119) (lf 3457359) (lf 7969840207837843128358) (lf 90119)) (node (lf 2214830097) (lf 131952335061104) (lf 2214830097) (lf 2214830097)) (node (lf 14430101703) (lf 131954281152576) (lf 14430101703) (lf 14430101703)) (node (lf 16040943819) (lf 1062972122370768988) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3539327) (lf 972885277557686320) (lf 2885787659)) (node (lf 1053944578863022218) (lf 8265006115321614434320) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998018190) (lf 8265069192104676802624) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986667575) (lf 1098997065461727240) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 1008895937198424092) (lf 7969903268128231079992) (lf 1543675923)) (node (lf 101717107957927) (lf 1008911876090232856) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769369) (lf 74773166686216) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105595) (lf 828743699055116308) (lf 2105595) (lf 2105595))) (node (node (lf 12550627467) (lf 107214598504502) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311931) (lf 9298167905236374257692) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471083827036192) (lf 16376127536) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3522845) (lf 108856349163556) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3539287) (lf 972870983906361386) (lf 1597587)) (node (lf 303139) (lf 79172890460176) (lf 303139) (lf 303139)) (node (lf 1777801) (lf 123159664394326) (lf 1777801) (lf 1777801)) (node (lf 16980517101) (lf 1098959682065825800) (lf 16980517101) (lf 16980517101))) (node (node (lf 1206973497100812292) (lf 963859940119330832) (lf 134154512121904) (lf 1206973497100812292)) (node (lf 1071961176664260750) (lf 981863891657768976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020456222074355730) (lf 1008911877701107776) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980599027) (lf 846753699786522636) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944596496403) (lf 13087719478) (lf 1098986073834946620) (lf 15944596496403)) (node (lf 3825655833) (lf 1080981565829988376) (lf 3825655833) (lf 3825655833)) (node (lf 121510733373595) (lf 860288693830090772) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067577) (lf 7305739396888977145876) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386186389) (lf 1135009371618508858) (lf 103914386186389) (lf 103914386186389)) (node (lf 138551351550108) (lf 837761895305265192) (lf 138551351550108) (lf 138551351550108)) (node (lf 1876131) (lf 134153237889080) (lf 1876131) (lf 1876131)) (node (lf 3162411) (lf 945857082320945188) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 972870983906623530) (lf 13221666949)) (node (lf 100617059360903) (lf 7600815242275805528080) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 8265006131814288850990) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 828737101985349640) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301723143) (lf 107214866432024) (lf 882803388868755506) (lf 5301723143)) (node (lf 1466419) (lf 819747494782369816) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 8855419053356566134862) (lf 51133264076821) (lf 51133264076821)) (node (lf 14020088513050138345532) (lf 7231970430594467725324) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1677910035) (lf 15033983072) (lf 972885277557784644) (lf 1677910035)) (node (lf 66524816023577) (lf 10469670940) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057693) (lf 12818186276) (lf 68725987057693) (lf 68725987057693)) (node (lf 1157563658807279808) (lf 1098981673104015380) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 8117414157133615939732) (lf 113262784872526) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171361) (lf 102266258800686) (lf 106115557171361) (lf 106115557171361)) (node (lf 1941733) (lf 108858027147334) (lf 1941733) (lf 1941733)) (node (lf 3424567) (lf 1062958370958917668) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3473785) (lf 101160438923312) (lf 1122313)) (node (lf 31338833158153) (lf 9664659472) (lf 31338833158153) (lf 31338833158153)) (node (lf 129757137633420) (lf 8265006136212335362102) (lf 129757137633420) (lf 129757137633420)) (node (lf 16443662515) (lf 8707691939896383438856) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361882121) (lf 10940022812) (lf 846777890384609336) (lf 44531361882121)) (node (lf 4094058517) (lf 819750793317302296) (lf 4094058517) (lf 4094058517)) (node (lf 118211661586583) (lf 1135030259721961556) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664395965) (lf 81369229459476) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 84628054144109948558278664) (lf 107214061633582) (lf 134153975234634) (lf 84628054144109948558278664)) (node (lf 94905178124558541550600218) (lf 8855301932278463594524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520860) (lf 1004423674323501094) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3326221) (lf 1098997066267033620) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 1080981569252753494) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 123157516910646) (lf 1613893) (lf 1613893)) (node (lf 1974503) (lf 118753631862864) (lf 1974503) (lf 1974503)) (node (lf 3227973) (lf 801731996492890150) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3293521) (lf 1098986072358551590) (lf 1138821)) (node (lf 4362346521) (lf 702640708586242064) (lf 4362346521) (lf 4362346521)) (node (lf 14430036103) (lf 117661569302606) (lf 14430036103) (lf 14430036103)) (node (lf 15772246187) (lf 6789032397843495747592) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 878287698908119056) (lf 972886377069330480) (lf 9597722763)) (node (lf 26941189349391) (lf 927820693713305616) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434513) (lf 963875879145603136) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781943) (lf 6936642381429482881036) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 107212853674012) (lf 134152767275064) (lf 5570453523)) (node (lf 135802102669479) (lf 113255335444504) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 134155384979464) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 945837291111579668) (lf 2105535) (lf 2105535))) (node (node (lf 1286173) (lf 927848738104918074) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 105564391079976) (lf 4362575901) (lf 4362575901)) (node (lf 9445746397716005191840) (lf 860290894866645042) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473695) (lf 129749620228132) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 7231925411090868355114) (lf 1409359877)) (node (lf 1400995) (lf 6420169578360718196752) (lf 1400995) (lf 1400995)) (node (lf 50033081278475) (lf 131956025983066) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211023) (lf 846751500763168776) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720907) (lf 1008895936393117712) (lf 134155183292464) (lf 86321394720907)) (node (lf 26941189333009) (lf 1080943083460100112) (lf 26941189333009) (lf 26941189333009)) (node (lf 1089990970954113218) (lf 1135012667536113728) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315739) (lf 990868890009862156) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677893637) (lf 13087801408) (lf 1098993770416455740) (lf 1677893637)) (node (lf 66524816023607) (lf 1080987063388209176) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675162) (lf 81370236452884) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034801) (lf 7969822183543728963604) (lf 8658034801) (lf 8658034801))) (node (node (lf 121508719730843) (lf 1008911880586788928) (lf 121508719730843) (lf 121508719730843)) (node (lf 516143) (lf 9298023796645367906344) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 972882535489667132) (lf 1892515) (lf 1892515)) (node (lf 3506479) (lf 103359462211620) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617319431) (lf 3342701) (lf 1098999266766716970) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 756683910288834576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906611403) (lf 9298086850338686091310) (lf 15906611403) (lf 15906611403)) (node (lf 13577380161132323242064) (lf 972852292208689160) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11745239183) (lf 13086916632) (lf 1098987172675502130) (lf 11745239183)) (node (lf 133603213631667) (lf 11677319192) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544200349672429731860) (lf 1008919574282502222) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 139105067245757) (lf 1098986070613721100) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5838921751) (lf 16107724912) (lf 8117540277710028996676) (lf 5838921751)) (node (lf 105565532897448) (lf 131951865233436) (lf 105565532897448) (lf 105565532897448)) (node (lf 12839492374438441861148) (lf 105015977410596) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3227907) (lf 891794095449096212) (lf 3227907) (lf 3227907))) (node (node (lf 270363) (lf 117660831105108) (lf 270363) (lf 270363)) (node (lf 9445602264933595545760) (lf 117659421818926) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906676933) (lf 134153706922054) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 115454224498724) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061023700435124228) (lf 3219847) (lf 1062950674377408560) (lf 9740061023700435124228)) (node (lf 11342766217) (lf 783705508053106704) (lf 11342766217) (lf 11342766217)) (node (lf 61028331806791) (lf 8855401025763917086774) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846315699) (lf 1098981672298709000) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907356971112272592904) (lf 819744752848519196) (lf 7305793459875714990136) (lf 82209907356971112272592904)) (node (lf 3825508373) (lf 1080959575597105176) (lf 3825508373) (lf 3825508373)) (node (lf 9076798002144061472918) (lf 9298140915524447191126) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345000124) (lf 134150350995476) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 84628054252200188107194376) (lf 864791194952532022) (lf 1098999268914200650) (lf 84628054252200188107194376)) (node (lf 103916399583387) (lf 8265069172313467502620) (lf 103916399583387) (lf 103916399583387)) (node (lf 778327) (lf 93464864358442) (lf 778327) (lf 778327)) (node (lf 3522833) (lf 828753594659684388) (lf 3522833) (lf 3522833))) (node (node (lf 1269911) (lf 1135024766928781398) (lf 1269911) (lf 1269911)) (node (lf 11953940565910645915652) (lf 105565599039546) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175112361) (lf 16375341136) (lf 16175112361) (lf 16175112361)) (node (lf 3162439) (lf 972868784883105830) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 1098993768940060710) (lf 1138823)) (node (lf 6510092321) (lf 837748699420622864) (lf 6510092321) (lf 6510092321)) (node (lf 1630405) (lf 138552290541646) (lf 1630405) (lf 1630405)) (node (lf 1639378441600868458) (lf 1098955284019249160) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11476787339) (lf 819744752043212816) (lf 990902974870536240) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 963849490866536464) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513271052884099088) (lf 105561170018368) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1693423836756623416) (lf 1098959682334261260) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14161191059) (lf 11274838056) (lf 1098993770148020280) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1080977167783411736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 76972189941772) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056383) (lf 134150351093780) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569869) (lf 963877535123947578) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187741) (lf 119858042454056) (lf 106115557187741) (lf 106115557187741)) (node (lf 876645) (lf 97862910869554) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 97861903990820) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3277149) (lf 7231952432688632627242) (lf 4630618117)) (node (lf 30239724216359) (lf 702640712344371216) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328519691862294538) (lf 15033368672) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 1062924286098178056) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940485) (lf 1134996725959720976) (lf 828760193340211250) (lf 9731940485)) (node (lf 62125695688721) (lf 783712100156669976) (lf 62125695688721) (lf 62125695688721)) (node (lf 8929206034056095482002) (lf 1080977167783460942) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846119099) (lf 1098976175008923660) (lf 16846119099) (lf 16846119099))) (node (node (lf 83418980732527781374738436) (lf 1597524) (lf 1098999267974676540) (lf 83418980732527781374738436)) (node (lf 4362543145) (lf 92369446043676) (lf 4362543145) (lf 4362543145)) (node (lf 53332555817045) (lf 1004421474092253204) (lf 53332555817045) (lf 53332555817045)) (node (lf 8657969217) (lf 7231970434992514236436) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914654638221) (lf 963883583041880142) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564847) (lf 1008898681950863400) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 122608700489796) (lf 1990851) (lf 1990851)) (node (lf 3244337) (lf 107757508788260) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 97861903990832) (lf 10134560903)) (node (lf 26940786663461) (lf 102264245534736) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832672909) (lf 9298122879135705120814) (lf 14832672909) (lf 14832672909)) (node (lf 16175194349) (lf 7231925392399170682888) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745222791) (lf 123156241842200) (lf 134152364621874) (lf 11745222791)) (node (lf 1089973376620322978) (lf 13825064984) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 103366625961301253300994070) (lf 981902372551442516) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141304224719085) (lf 990868890010124300) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642887) (lf 16913031292) (lf 1099008064604700740) (lf 14429642887)) (node (lf 12886417576) (lf 7600842270470639566876) (lf 12886417576) (lf 12886417576)) (node (lf 123709890977949) (lf 122610042732580) (lf 123709890977949) (lf 123709890977949)) (node (lf 3211529) (lf 972858889278717972) (lf 3211529) (lf 3211529))) (node (node (lf 221207) (lf 123158389325908) (lf 221207) (lf 221207)) (node (lf 565315) (lf 11677925422) (lf 565315) (lf 565315)) (node (lf 2023655) (lf 972888583004946506) (lf 2023655) (lf 2023655)) (node (lf 3408193) (lf 972892974139195428) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92918464454791) (lf 3441021) (lf 909830483788398640) (lf 92918464454791)) (node (lf 10994520702000933650442) (lf 819734305072136208) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 100949364644899552838074382) (lf 8855364999165921312826) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 138554908754148) (lf 1098986070345285640) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 88520417976457) (lf 927831143905607708) (lf 8117450199120411656248) (lf 88520417976457)) (node (lf 1387141674337337364) (lf 1008906378532012056) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 66526426882133) (lf 8855446081551400173658) (lf 66526426882133) (lf 66526426882133)) (node (lf 1056891) (lf 747678907372978196) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 963870386754863158) (lf 134155183292496) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 1008892084881096732) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 134153237774378) (lf 1827031) (lf 1827031)) (node (lf 3424537) (lf 93461709930532) (lf 3424537) (lf 3424537))) (node (node (lf 1237135) (lf 1080983770423492698) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 131953878499386) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 1004423677276291154) (lf 1925227) (lf 1925227)) (node (lf 3293511) (lf 7231925408891845099558) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 1098979475288686630) (lf 90117)) (node (lf 8191210140627507527822) (lf 123156242038880) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736546106338197510) (lf 117660629778496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846266603) (lf 1062968272133914712) (lf 16846266603) (lf 16846266603))) (node (node (lf 11342520453) (lf 3408255) (lf 1062952873400696880) (lf 11342520453)) (node (lf 837765199679471754) (lf 864770298930003984) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978770998051014) (lf 927847081992372288) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023543) (lf 134149546049544) (lf 2023543) (lf 2023543))) (node (node (lf 87970662170760) (lf 963877533110681628) (lf 8707755016679445807160) (lf 87970662170760)) (node (lf 93694038668630720082395158) (lf 105558753935384) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526963769429) (lf 105012487553032) (lf 66526963769429) (lf 66526963769429)) (node (lf 974959) (lf 6936741465019331723284) (lf 974959) (lf 974959))) (node (node (lf 14698127515) (lf 1080963977066709046) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 8265123215508996046876) (lf 1548349) (lf 1548349)) (node (lf 106389051217826615441096736) (lf 107764957872176) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3391773) (lf 97859890708516) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3408215) (lf 828755793683021866) (lf 1335435)) (node (lf 15100813457) (lf 981863889643962384) (lf 15100813457) (lf 15100813457)) (node (lf 1777861) (lf 983124) (lf 1777861) (lf 1777861)) (node (lf 16980484331) (lf 7231790284410349322248) (lf 16980484331) (lf 16980484331))) (node (node (lf 7453250302387237781643) (lf 927848735286345744) (lf 16375218224) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 1134986279256752144) (lf 131403384938639) (lf 131403384938639)) (node (lf 102157552558725185994768402) (lf 8265123235300205346880) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615707) (lf 747674509326467084) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 963877533915988008) (lf 1099008063799394360) (lf 14161436819)) (node (lf 1515577) (lf 8053751832) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 860280997248581652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958079) (lf 1098976175545794580) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663780156267462668) (lf 1080966176089964602) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138551351550138) (lf 783718699776720936) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925349) (lf 134153237839922) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 891813885987192868) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 7453367404769078444074) (lf 10000343173)) (node (lf 96218610196615) (lf 6715371526736136437776) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772377291) (lf 819750797746552878) (lf 15772377291) (lf 15772377291)) (node (lf 16040911055) (lf 6936723444023752441864) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 100066497314840) (lf 7969840214434912895026) (lf 3154255887)) (node (lf 11215908654132681310224) (lf 1008892084880637976) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51132995624981) (lf 963883578008715342) (lf 51132995624981) (lf 51132995624981)) (node (lf 14020102025499227553852) (lf 7969822179145682452492) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 85771907383428) (lf 15033172003) (lf 909834882237677636) (lf 85771907383428)) (node (lf 8120639513) (lf 102265050841116) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605853) (lf 134150351478804) (lf 68725718605853) (lf 68725718605853)) (node (lf 17248952545) (lf 7969840197942238478356) (lf 17248952545) (lf 17248952545))) (node (node (lf 121508719730829) (lf 1080977171206242382) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268288241696) (lf 1080956277599633448) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 134153572704324) (lf 7315693637) (lf 7315693637)) (node (lf 3522869) (lf 134153572483108) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355901063) (lf 3408249) (lf 882806686598234160) (lf 13355901063)) (node (lf 31338833174537) (lf 119856431841296) (lf 31338833174537) (lf 31338833174537)) (node (lf 129755929673868) (lf 1135002771931463726) (lf 129755929673868) (lf 129755929673868)) (node (lf 16577896691) (lf 828737103596027912) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854093) (lf 138551552344088) (lf 1099008063396741170) (lf 26939175854093)) (node (lf 3825623077) (lf 16107044888) (lf 3825623077) (lf 3825623077)) (node (lf 119311441748119) (lf 1080983764853276756) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224522429) (lf 828743699055018004) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 48932092846101) (lf 981891932828155950) (lf 8117540278809540624454) (lf 48932092846101)) (node (lf 67623924883483) (lf 7600923335263932383260) (lf 67623924883483) (lf 67623924883483)) (node (lf 15101304989) (lf 860285396503117862) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 1098993767732101140) (lf 3195149) (lf 3195149))) (node (node (lf 778263) (lf 981902377450422358) (lf 778263) (lf 778263)) (node (lf 1630403) (lf 12214501430) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 115455096930384) (lf 16577781959) (lf 16577781959)) (node (lf 3547567) (lf 134155183292452) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3490127) (lf 1098981674311974950) (lf 155659)) (node (lf 4362346525) (lf 131954482544752) (lf 4362346525) (lf 4362346525)) (node (lf 15503843527) (lf 12885884992) (lf 15503843527) (lf 15503843527)) (node (lf 16040943787) (lf 134155385667676) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 1597475) (lf 990899676335603760) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 8855301925681393827856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 8855365002464456196160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880279) (lf 1099008060578168840) (lf 16577880279) (lf 16577880279))) (node (node (lf 1812111379) (lf 1008913529384468508) (lf 1098989372101443640) (lf 1812111379)) (node (lf 101717107957911) (lf 1080969471201902616) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691792317210438565912) (lf 1004423672310235144) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2105591) (lf 846758097833033748) (lf 2105591) (lf 2105591))) (node (node (lf 14698111115) (lf 1135014320695902262) (lf 14698111115) (lf 14698111115)) (node (lf 4094124061) (lf 95668786282536) (lf 4094124061) (lf 4094124061)) (node (lf 141302345474265) (lf 16375341104) (lf 141302345474265) (lf 141302345474265)) (node (lf 3359007) (lf 111055640854564) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 990885382684278826) (lf 7158066364012550996100)) (node (lf 319523) (lf 1134986279256260624) (lf 319523) (lf 319523)) (node (lf 118760544960648) (lf 131955757547606) (lf 118760544960648) (lf 118760544960648)) (node (lf 16980484325) (lf 747672307484622856) (lf 16980484325) (lf 16980484325))) (node (node (lf 1206980094371930122) (lf 963877532305375248) (lf 990910671452045360) (lf 1206980094371930122)) (node (lf 1071961176664227982) (lf 9298140877041540218896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605361377491) (lf 9298167925027583557696) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599019) (lf 882782497342357516) (lf 16980599019) (lf 16980599019))) (node (node (lf 46730922074131) (lf 12483584058) (lf 972880879511273532) (lf 46730922074131)) (node (lf 8120639543) (lf 117655797940248) (lf 8120639543) (lf 8120639543)) (node (lf 120410684874907) (lf 828743701672427540) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067569) (lf 7453313349478921994260) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230805) (lf 1135014320964337722) (lf 121506572230805) (lf 121506572230805)) (node (lf 532543) (lf 864783493069537320) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 882810542942093372) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 972878680487821348) (lf 3195179) (lf 3195179)))) (node (node (node (lf 882786900221427845) (lf 3162467) (lf 8117540263416377835562) (lf 882786900221427845)) (node (lf 127005875364007) (lf 756683907872915472) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832722117) (lf 864786794020339758) (lf 14832722117) (lf 14832722117)) (node (lf 1974385) (lf 846751500763267080) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 105564055535640) (lf 7969876243231931924530) (lf 5301985295)) (node (lf 3959873587) (lf 92364614205464) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 981897976518230094) (lf 48933972254741) (lf 48933972254741)) (node (lf 14020102025498287898684) (lf 846753701128798220) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1677910023) (lf 16107044899) (lf 1062957271447371844) (lf 1677910023)) (node (lf 66524279021593) (lf 117658213859356) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718556701) (lf 105015306240036) (lf 68725718556701) (lf 68725718556701)) (node (lf 3162371) (lf 882786896194338836) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939724) (lf 1135020366734786638) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197728441) (lf 105564793733166) (lf 141300197728441) (lf 141300197728441)) (node (lf 2007269) (lf 990900776048754758) (lf 2007269) (lf 2007269)) (node (lf 3506487) (lf 111056043720740) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13745036271623) (lf 3506553) (lf 945857082320945200) (lf 13745036271623)) (node (lf 31339370061833) (lf 138548129792016) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695823) (lf 864791192066850870) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 1098979473275420680) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398541) (lf 10469531676) (lf 7969840217733447778360) (lf 44533509398541)) (node (lf 3422855189) (lf 864786790262095896) (lf 3422855189) (lf 3422855189)) (node (lf 9076798002144061571270) (lf 131949449314388) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104127525053) (lf 945837291111481364) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 84628054252200188107210772) (lf 1135014320159031342) (lf 1098993771355979850) (lf 84628054252200188107210772)) (node (lf 103916399648939) (lf 927827290783072284) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 134153237741606) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 1098999265290321940) (lf 3375377) (lf 3375377))) (node (node (lf 1319055) (lf 1080981571400237142) (lf 1319055) (lf 1319055)) (node (lf 1459221260487139394) (lf 131953610063926) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16175128745) (lf 120952655151184) (lf 16175128745) (lf 16175128745)) (node (lf 3260741) (lf 828753594659766310) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 972868784883367974) (lf 1204357)) (node (lf 6509830169) (lf 9663873040) (lf 6509830169) (lf 6509830169)) (node (lf 127008023109831) (lf 123159127523406) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 7231754255613330292744) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 10939924496) (lf 990900775847247920) (lf 10403029131)) (node (lf 25841409253391) (lf 8043708236831480463376) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192721) (lf 981890277923520576) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577650871) (lf 7231790286609372577804) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 1134996726765027356) (lf 7969939296925250109496) (lf 10134659219)) (node (lf 100617327796375) (lf 963883575726948376) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 860268902083624972) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 972858889278455828) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 102265520816186) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389140541) (lf 113260972589096) (lf 8389140541) (lf 8389140541)) (node (lf 1153045214564941984) (lf 882810542271004722) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490079) (lf 16374956068) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 801734197529428010) (lf 2483101701)) (node (lf 1466531) (lf 6715317483540607893520) (lf 1466531) (lf 1466531)) (node (lf 12175328519692063694914) (lf 14630715482) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584210991) (lf 882780298319003656) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940491) (lf 1008913528579162128) (lf 134156257165360) (lf 9731940491)) (node (lf 62125695688745) (lf 9298239956233342550032) (lf 62125695688745) (lf 62125695688745)) (node (lf 981902380672499858) (lf 963883575726997582) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315707) (lf 134149814222860) (lf 16846315707) (lf 16846315707))) (node (node (lf 46730922074117) (lf 13825761358) (lf 8117540273311982485564) (lf 46730922074117)) (node (lf 31339772715033) (lf 123153356161048) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029609626) (lf 945860935041040404) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034785) (lf 8117396136133673811988) (lf 8658034785) (lf 8658034785))) (node (node (lf 88521223348365) (lf 105564055994432) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581247) (lf 927833887852838952) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 1004421476776607804) (lf 1990891) (lf 1990891)) (node (lf 3522863) (lf 972880879511109668) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 828760191729549360) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 9297915697060171284496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832722061) (lf 1080959575597416494) (lf 14832722061) (lf 14832722061)) (node (lf 13577380161132323242032) (lf 990866690986606600) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 13892722831) (lf 117658683621400) (lf 7969903264829696196658) (lf 13892722831)) (node (lf 133602945163411) (lf 12214255640) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761367) (lf 9298167932724164952142) (lf 1761367) (lf 1761367)) (node (lf 139105067180253) (lf 1098987170125365260) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12282159251) (lf 1335416) (lf 8707836088069808390212) (lf 12282159251)) (node (lf 12886417590) (lf 10469965852) (lf 12886417590) (lf 12886417590)) (node (lf 12839492372788973043740) (lf 6375997476) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3285391) (lf 1098987170662236180) (lf 3285391) (lf 3285391))) (node (node (lf 270359) (lf 119857706909780) (lf 270359) (lf 270359)) (node (lf 1153027620231151776) (lf 119858445107246) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443547845) (lf 134155385487430) (lf 16443547845) (lf 16443547845)) (node (lf 3522875) (lf 118753162035236) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740061028098481635332) (lf 3375485) (lf 134152767078448) (lf 9740061028098481635332)) (node (lf 12416524425) (lf 9297942718657935556624) (lf 12416524425) (lf 12416524425)) (node (lf 61028197556295) (lf 8265123229802647207990) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 882780299124572168) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072140) (lf 878301993364799516) (lf 882806687403638840) (lf 82209907429036952849072140)) (node (lf 4093943829) (lf 95665565057048) (lf 4093943829) (lf 4093943829)) (node (lf 9076798001593970114710) (lf 8855446079352376918102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513899808129212) (lf 6272640663966070390804) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269787) (lf 927841589735833654) (lf 134154512121936) (lf 1269787)) (node (lf 138001394393259) (lf 8855364982673246896156) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 972882534281707562) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 91264834125860) (lf 3326229) (lf 3326229))) (node (node (lf 1269903) (lf 1008926174237950042) (lf 1269903) (lf 1269903)) (node (lf 11953940565910645915652) (lf 12482936890) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876137) (lf 16376389712) (lf 1876137) (lf 1876137)) (node (lf 3211591) (lf 990883183661023270) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 8117540261217354580006) (lf 1204359)) (node (lf 10805813393) (lf 864770297587499024) (lf 10805813393) (lf 10805813393)) (node (lf 13356277897) (lf 14362001492) (lf 13356277897) (lf 13356277897)) (node (lf 1639378441399517284) (lf 666607514057605128) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624270987) (lf 878301992559493136) (lf 134153975185456) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 981863889644453904) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1513271053890756624) (lf 8043744292016778559552) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 13872528070710259286072) (lf 828739301008506892) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12013723795) (lf 13087604776) (lf 8117540271112959230008) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 113257751363608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626072629275) (lf 972882532268441612) (lf 67626072629275) (lf 67626072629275)) (node (lf 2023663) (lf 6789203541226405904404) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 981886984287633466) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139101174472891) (lf 123156577386536) (lf 139101174472891) (lf 139101174472891)) (node (lf 876647) (lf 1004418177570586674) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 972875381952888868) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 828755795293700138) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 8264843985735028801552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 138553498501216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 134149545689096) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537279629) (lf 1135014318145765392) (lf 1098979476093993010) (lf 10537279629)) (node (lf 35737416572945) (lf 819740897712504856) (lf 35737416572945) (lf 35737416572945)) (node (lf 51133264076883) (lf 113257751412814) (lf 51133264076883) (lf 51133264076883)) (node (lf 9298289549712696230074) (lf 6936804511016068513804) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85771907383428) (lf 14362632278) (lf 891820483728162884) (lf 85771907383428)) (node (lf 4362543129) (lf 6862945485923151052828) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057755) (lf 990896931314827284) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657838145) (lf 7305757411287486660628) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506840682637) (lf 981897979403911246) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581121) (lf 1080956277062533160) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 1004418178778546244) (lf 1990819) (lf 1990819)) (node (lf 3309873) (lf 945863679390810148) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11208302727) (lf 3506545) (lf 945853783786012720) (lf 11208302727)) (node (lf 31338833174565) (lf 105562780467216) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906414733) (lf 8265123225404600696878) (lf 15906414733) (lf 15906414733)) (node (lf 17248952557) (lf 801715505831755784) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892706439) (lf 123158389325848) (lf 7969939293626715226162) (lf 13892706439)) (node (lf 1089971177395601554) (lf 688152) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103367511432038939215151126) (lf 1008923970718318676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224719069) (lf 134149814485004) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429905047) (lf 878301994572759086) (lf 1098989373040967750) (lf 14429905047)) (node (lf 1531963) (lf 7895990175650529263644) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 122610311200804) (lf 16980353243) (lf 16980353243)) (node (lf 3227913) (lf 990873288056635412) (lf 3227913) (lf 3227913))) (node (node (lf 221199) (lf 131952334995540) (lf 221199) (lf 221199)) (node (lf 581699) (lf 138550143057966) (lf 581699) (lf 581699)) (node (lf 1892551) (lf 1004421477716131914) (lf 1892551) (lf 1892551)) (node (lf 3440961) (lf 990907372917112868) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9731907719) (lf 3506557) (lf 103359462211632) (lf 9731907719)) (node (lf 10994736874783047434250) (lf 837748701165731856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532717255) (lf 981886979388637242) (lf 131405532717255) (lf 131405532717255)) (node (lf 16913441010) (lf 1098987169856929800) (lf 16913441010) (lf 16913441010))) (node (node (lf 720655664502898824) (lf 927848736091652124) (lf 8707746009480191049784) (lf 720655664502898824)) (node (lf 1499191) (lf 1080963973643681816) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 1008926171352268890) (lf 48934106603545) (lf 48934106603545)) (node (lf 1056887) (lf 7969741118750436147220) (lf 1056887) (lf 1056887))) (node (node (lf 85232590957988797898440714) (lf 963877534855512118) (lf 134156257165392) (lf 85232590957988797898440714)) (node (lf 9224227824150620029098) (lf 1080949679992766492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 105015306240048) (lf 1827023) (lf 1827023)) (node (lf 3490073) (lf 828755793682972708) (lf 3490073) (lf 3490073))) (node (node (lf 1564823) (lf 119859854639194) (lf 1564823) (lf 1564823)) (node (lf 56630687948871) (lf 12483231802) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742795) (lf 134154512121919) (lf 7315742795) (lf 7315742795)) (node (lf 3342663) (lf 1098976176753754150) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 7231970444888118886438) (lf 155653)) (node (lf 1318945) (lf 123158389522528) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 119859653066816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 134154915668056) (lf 15906726091) (lf 15906726091))) (node (node (lf 11342585993) (lf 3441023) (lf 134153035546672) (lf 11342585993)) (node (lf 1053944579064422562) (lf 7896071233846752313360) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 999912930287337614) (lf 7896134310629814681664) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147479) (lf 1098993766926794760) (lf 8121147479) (lf 8121147479))) (node (node (lf 87970662154376) (lf 981874339434151964) (lf 1098987173078155320) (lf 87970662154376)) (node (lf 93696104730989123407855638) (lf 963875879145439256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332377) (lf 105012487651336) (lf 53332287332377) (lf 53332287332377)) (node (lf 974943) (lf 1098971777499217940) (lf 974943) (lf 974943))) (node (node (lf 12550627475) (lf 1080971125167358006) (lf 12550627475) (lf 12550627475)) (node (lf 4362575931) (lf 9298140883638609985564) (lf 4362575931) (lf 4362575931)) (node (lf 106390194929471084095537184) (lf 118760074313776) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3440925) (lf 101158828245028) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3424599) (lf 846770192460939306) (lf 1597579)) (node (lf 15101075617) (lf 1008885487810838544) (lf 15101075617) (lf 15101075617)) (node (lf 14564237449) (lf 16912449620) (lf 14564237449) (lf 14564237449)) (node (lf 139104396091621) (lf 666607517010395144) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155085) (lf 89619862028304) (lf 972892974139195440) (lf 1155085)) (node (lf 855780147877691534) (lf 963849493148254224) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438002440724053245970) (lf 981890279936835648) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615675) (lf 765688905688498188) (lf 8389615675) (lf 8389615675))) (node (node (lf 7748434236364146507923) (lf 11678277678) (lf 882808886426894396) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 981902372551442456) (lf 4362543159) (lf 4362543159)) (node (lf 121510733439179) (lf 860285395295158292) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445859000902036996286) (lf 6936804515414115024916) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736230924) (lf 1080971125435793466) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1135012671898730652) (lf 7084369471799921393704) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990885) (lf 134152364744754) (lf 1990885) (lf 1990885)) (node (lf 3227943) (lf 909828284765110308) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 882798990822244394) (lf 10000375941)) (node (lf 127005338443943) (lf 6862945479326081286160) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698504331) (lf 837765193840148526) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 747672310303211528) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 107214597963800) (lf 8117414167024857743410) (lf 5301739535)) (node (lf 11216124835161333678120) (lf 1080949679992307736) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 46734814781461) (lf 9298122896727891165262) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020102025499227422780) (lf 8117396131735627300876) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10470203524) (lf 15033720928) (lf 7969903274725300846660) (lf 10470203524)) (node (lf 35737953443865) (lf 105563585773596) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057749) (lf 134155385077780) (lf 68725987057749) (lf 68725987057749)) (node (lf 17248952513) (lf 8117414150532183326740) (lf 17248952513) (lf 17248952513))) (node (node (lf 6936696433977169445004) (lf 1080977173353726030) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96718788228421268288176160) (lf 9298239969427482083368) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315693605) (lf 134155385471044) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 108857020432420) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 891813885987192880) (lf 13356032135)) (node (lf 31339370061861) (lf 123154966773776) (lf 31339370061861) (lf 31339370061861)) (node (lf 129757137682572) (lf 7600923349557583544374) (lf 129757137682572) (lf 129757137682572)) (node (lf 16846332147) (lf 7969822176946659196936) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175854089) (lf 878294296783290396) (lf 7231970454783723536440) (lf 26939175854089)) (node (lf 3825623061) (lf 983064) (lf 3825623061) (lf 3825623061)) (node (lf 135804250415303) (lf 1135026961187029076) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664527069) (lf 846758097832935444) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 48932092846089) (lf 1008913530592428078) (lf 1098999268645765190) (lf 48932092846089)) (node (lf 94905178124558541550665770) (lf 864776895999770652) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218653) (lf 860288695038050342) (lf 139103322218653) (lf 139103322218653)) (node (lf 3244301) (lf 8117540251321749930004) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614215221262) (lf 981902379597906006) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 117659958689846) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 122609640030288) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 134156257165348) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 882796791798988838) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 1135039060579942512) (lf 6509830173) (lf 6509830173)) (node (lf 13893165191) (lf 138551351017536) (lf 13893165191) (lf 13893165191)) (node (lf 16846250187) (lf 134156258107500) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033385995) (lf 107212047581200) (lf 134153572483120) (lf 5033385995)) (node (lf 1433647) (lf 864770301345923088) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 927847084408291392) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880247) (lf 666609713886167052) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 1080953531236483100) (lf 972878680488017976) (lf 3422724115)) (node (lf 135802102669491) (lf 105561169854488) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272279) (lf 134149545910280) (lf 15101272279) (lf 15101272279)) (node (lf 2105583) (lf 882786895388868628) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 864793393975787578) (lf 14698373275) (lf 14698373275)) (node (lf 8389107771) (lf 100066832859176) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214564942040) (lf 16376389680) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408159) (lf 5369102372) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3211609) (lf 134151827488810) (lf 1089541)) (node (lf 352291) (lf 6198808649475800924176) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 14362280022) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416036) (lf 74770012209160) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1206980094170578948) (lf 981874338628845584) (lf 1062968266563715120) (lf 1206980094170578948)) (node (lf 8781505959233624260750) (lf 1008885489422041104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953375891) (lf 1080969471739166784) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599003) (lf 76971183046668) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946361877) (lf 13087752250) (lf 134153035710524) (lf 1946361877)) (node (lf 35737953558569) (lf 1008926169741606936) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675210) (lf 860290892853379092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067553) (lf 828743700665794580) (lf 8658067553) (lf 8658067553))) (node (node (lf 103914386186381) (lf 927847087293972544) (lf 103914386186381) (lf 103914386186381)) (node (lf 516155) (lf 8265006128515753967656) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 891816086688284732) (lf 1990887) (lf 1990887)) (node (lf 3309867) (lf 1062950674377408548) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3178861) (lf 8707836073776157229098) (lf 1105927)) (node (lf 6715398561535624495238) (lf 8264898028930557345808) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15906463941) (lf 8265069182209072152622) (lf 15906463941) (lf 15906463941)) (node (lf 62129722499121) (lf 882780298319101960) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731956875) (lf 113260637044760) (lf 8707746006181656166450) (lf 9731956875)) (node (lf 3959840787) (lf 1008898681950502936) (lf 3959840787) (lf 3959840787)) (node (lf 51132995510293) (lf 9298140911126400680014) (lf 51132995510293) (lf 51132995510293)) (node (lf 139105067245805) (lf 882782498147827724) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3691192343) (lf 16107462768) (lf 134153572581444) (lf 3691192343)) (node (lf 106115288719529) (lf 119857237147676) (lf 106115288719529) (lf 106115288719529)) (node (lf 12839492374438441861204) (lf 122607492284452) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3187075) (lf 7969876226739257507860) (lf 3187075) (lf 3187075))) (node (node (lf 8117414155484147122316) (lf 1135020368882270286) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305118368) (lf 113261375242286) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876165) (lf 1004423676470984774) (lf 1876165) (lf 1876165)) (node (lf 3522871) (lf 972888576092618788) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541666230281) (lf 3539321) (lf 972878680487821360) (lf 22541666230281)) (node (lf 101716168335497) (lf 783705505637187600) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523139655) (lf 927841586850152502) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880243) (lf 7231970428395444469768) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398537) (lf 13087506460) (lf 8707709980683172020280) (lf 44533509398537)) (node (lf 4094107685) (lf 963865983540641816) (lf 4094107685) (lf 4094107685)) (node (lf 8191327264458147414166) (lf 8265123247394833252438) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513900345131228) (lf 972858889278357524) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84628054252196339615170568) (lf 837769597188259894) (lf 8117540281008563880010) (lf 84628054252196339615170568)) (node (lf 103916399648923) (lf 7896134290838605381660) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 882810541734133802) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 1099008061383475220) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 117660831383638) (lf 1564833) (lf 1564833)) (node (lf 1459212463387459588) (lf 12214796342) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1892521) (lf 122610311200848) (lf 1892521) (lf 1892521)) (node (lf 3293509) (lf 846767993437683750) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3227987) (lf 990883183661285414) (lf 1335429)) (node (lf 4362346513) (lf 783705503086870544) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 131955220676686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 7969624018563054534664) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 13087408144) (lf 134153706717232) (lf 11476770955)) (node (lf 61026049810471) (lf 927820696129224720) (lf 61026049810471) (lf 61026049810471)) (node (lf 1513271053890756686) (lf 1008911876090396736) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1112522164304265398) (lf 666609716033650700) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10403094675) (lf 1135014318951071772) (lf 8117513249515194957880) (lf 10403094675)) (node (lf 135801968418983) (lf 981897974504865816) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626206978131) (lf 105012755988492) (lf 67626206978131) (lf 67626206978131)) (node (lf 2056431) (lf 990873288056373268) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 107214866645050) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311901) (lf 11274977320) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564909216) (lf 1004410480989077554) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522847) (lf 828760191729549348) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3178845) (lf 1098976177022189610) (lf 4630585349)) (node (lf 10773348921001831055364) (lf 7084252365015470014480) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175256455500754599946) (lf 138553095848026) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 74772159692808) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246859) (lf 1080953530431176720) (lf 6936804531906789441586) (lf 10537246859)) (node (lf 35737416622097) (lf 756690501989793816) (lf 35737416622097) (lf 35737416622097)) (node (lf 1089988771729391762) (lf 981897974504915022) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846250203) (lf 7231925394598193938444) (lf 16846250203) (lf 16846250203))) (node (node (lf 5704458261) (lf 13826023502) (lf 8707836083671761879100) (lf 5704458261)) (node (lf 66524279136297) (lf 131949449314328) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 1004418175557320724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034753) (lf 8707691946493453205524) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914654638229) (lf 113260637093966) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564859) (lf 8265069178910537269288) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 134155385405500) (lf 1925315) (lf 1925315)) (node (lf 3178801) (lf 1062952873400696868) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4765048839) (lf 3375473) (lf 846774590507466800) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 95667175669776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906463885) (lf 8265105211006091182126) (lf 15906463885) (lf 15906463885)) (node (lf 111225898279995991998988336) (lf 134149545787400) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 11745222795) (lf 117660831105048) (lf 1098989371698790450) (lf 11745222795)) (node (lf 133603213598867) (lf 12482723864) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106587207) (lf 1080977168320561230) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067180221) (lf 1098989369148653580) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429642899) (lf 1597560) (lf 1098997069488259140) (lf 14429642899)) (node (lf 12416630952) (lf 138548935098396) (lf 12416630952) (lf 12416630952)) (node (lf 15101305051) (lf 14965932068) (lf 15101305051) (lf 15101305051)) (node (lf 3318163) (lf 7969903248337021779988) (lf 3318163) (lf 3318163))) (node (node (lf 270351) (lf 119859854393428) (lf 270351) (lf 270351)) (node (lf 1153027620231119008) (lf 123156980039726) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 111057050402890) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 120952453726244) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061028098951421958) (lf 3391869) (lf 882808885621522480) (lf 9740061028098951421958)) (node (lf 101166412513416) (lf 7084369458605781860368) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929465358) (lf 1008906380142968886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224480056519836713138) (lf 7969876220142187741192) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82209907429036952849072136) (lf 837759151358033948) (lf 7748515317645549535288) (lf 82209907429036952849072136)) (node (lf 1387141674337452052) (lf 864791188308672536) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 1777753) (lf 1008923972329013334) (lf 1777753) (lf 1777753)) (node (lf 9335178535360133824700) (lf 6936723450620822208532) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3959660571) (lf 927848737836482614) (lf 990910671452045392) (lf 3959660571)) (node (lf 138001260109995) (lf 963856087936303132) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 990896932791222314) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 972868784883023908) (lf 3375385) (lf 3375385))) (node (node (lf 1564827) (lf 1008926176385433690) (lf 1564827) (lf 1564827)) (node (lf 1876165) (lf 119859250413626) (lf 1876165) (lf 1876165)) (node (lf 1974441) (lf 1004421478253002834) (lf 1974441) (lf 1974441)) (node (lf 3227975) (lf 134151559053350) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 8707836071577133973542) (lf 1335431)) (node (lf 12953329821) (lf 927820693310210064) (lf 12953329821) (lf 12953329821)) (node (lf 1777863) (lf 14630469716) (lf 1777863) (lf 1777863)) (node (lf 1639378441600868452) (lf 666607514862911496) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11476885643) (lf 837759150552727568) (lf 118753162035248) (lf 11476885643)) (node (lf 96218744414351) (lf 1008885487811330064) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 8265105220901695832128) (lf 1728595) (lf 1728595)) (node (lf 1693419988264353848) (lf 76971182948364) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14161207443) (lf 819747502097350696) (lf 8707836081472738623544) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1135020364117164056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961290) (lf 1004423672578670604) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023647) (lf 7231925398996240449556) (lf 2023647) (lf 2023647))) (node (node (lf 85837127537679366701088780) (lf 981891933633462330) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139100906021021) (lf 131952670539816) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 972882534818578482) (lf 942187) (lf 942187)) (node (lf 3309861) (lf 134152364376100) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 7969822195638356869162) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 8855139796094808195088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698537163) (lf 16107110512) (lf 14698537163) (lf 14698537163)) (node (lf 16175194287) (lf 747672308155727880) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537246853) (lf 107212852920344) (lf 7231970451485188653106) (lf 10537246853)) (node (lf 62126769446953) (lf 864776894657298456) (lf 62126769446953) (lf 62126769446953)) (node (lf 48933972369477) (lf 1135020364117213262) (lf 48933972369477) (lf 48933972369477)) (node (lf 2072701) (lf 7231952416195958210572) (lf 2072701) (lf 2072701))) (node (node (lf 85771907383428) (lf 14362894422) (lf 7969885260326791331908) (lf 85771907383428)) (node (lf 8120705081) (lf 756690504942682140) (lf 8120705081) (lf 8120705081)) (node (lf 53332555816989) (lf 1062954525352886292) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050865) (lf 7453331363877431509012) (lf 17249050865) (lf 17249050865))) (node (node (lf 103914386137229) (lf 981897981551394894) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222010417) (lf 92367030485032) (lf 35738222010417) (lf 35738222010417)) (node (lf 1597603) (lf 1004421477313478724) (lf 1597603) (lf 1597603)) (node (lf 3375413) (lf 972885277557686308) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 972875381952888880) (lf 11208351879)) (node (lf 22542605918217) (lf 113259361976336) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906611341) (lf 981880384332185646) (lf 15906611341) (lf 15906611341)) (node (lf 140753663541484) (lf 1098976174740488200) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892968591) (lf 131952334995480) (lf 8117540267814424346674) (lf 13892968591)) (node (lf 1089973376418857106) (lf 14362001432) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038939215052822) (lf 1080981565829988436) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224719037) (lf 8117540246923703418892) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 963870385950048390) (lf 927848737299611694) (lf 972886377069412422) (lf 963870385950048390)) (node (lf 33539064487979) (lf 8855220867485170778140) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853149) (lf 16376127524) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 1062930883168305172) (lf 3293449) (lf 3293449))) (node (node (lf 516123) (lf 131954482479188) (lf 516123) (lf 516123)) (node (lf 614467) (lf 102266795671606) (lf 614467) (lf 614467)) (node (lf 1892519) (lf 1004423676739420234) (lf 1892519) (lf 1892519)) (node (lf 3473729) (lf 134154512121892) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11342520455) (lf 3539325) (lf 945859281344233520) (lf 11342520455)) (node (lf 10994736881380117200906) (lf 7896044212248988041232) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 113813078204559) (lf 1008908577555513402) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443654372) (lf 1098989368880218120) (lf 16443654372) (lf 16443654372))) (node (node (lf 720655664502898824) (lf 89620667334684) (lf 1098986073566511160) (lf 720655664502898824)) (node (lf 30239992635415) (lf 100063611633688) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769431) (lf 9298167939321234718810) (lf 66526963769431) (lf 66526963769431)) (node (lf 1056863) (lf 8117315071340380995604) (lf 1056863) (lf 1056863))) (node (node (lf 10537361555) (lf 981891933365026870) (lf 1098997070427783250) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 1134992876326518812) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 122607492284464) (lf 1843297) (lf 1843297)) (node (lf 3522841) (lf 846770192460890148) (lf 3522841) (lf 3522841))) (node (node (lf 1826967) (lf 1135026965952036954) (lf 1826967) (lf 1826967)) (node (lf 47834057990151) (lf 138550948364346) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 134154513014866) (lf 7315742763) (lf 7315742763)) (node (lf 3162443) (lf 6936804525309719674918) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3440975) (lf 846767994779959334) (lf 286725)) (node (lf 2214830105) (lf 1135030264486920288) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 123158187999296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 134155385634904) (lf 15906726059) (lf 15906726059))) (node (node (lf 756683911430455428) (lf 3506559) (lf 945863679390810160) (lf 756683911430455428)) (node (lf 1053937981793255562) (lf 8043645186436697161744) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998050958) (lf 8043708263219759530048) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147447) (lf 8117540244724680163336) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 981891931620196380) (lf 909828285167910968) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 981890277923356696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426865689) (lf 1004400582565707784) (lf 66526426865689) (lf 66526426865689)) (node (lf 115457138689183988937637950) (lf 801722100888240148) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111123) (lf 100066497855542) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026781) (lf 8855446047466539712540) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095471648) (lf 122610311200816) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490077) (lf 103358119936036) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3490135) (lf 93463857463338) (lf 1335443)) (node (lf 1008911880453062800) (lf 1080943082922508304) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1613961) (lf 119861129461846) (lf 1613961) (lf 1613961)) (node (lf 16175177957) (lf 7969660047360073564168) (lf 16175177957) (lf 16175177957))) (node (node (lf 15944059559947) (lf 107212048072720) (lf 990907372917112880) (lf 15944059559947)) (node (lf 1071961176664260774) (lf 8265123208911926280208) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020455122562727954) (lf 8855446067257749012544) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255135803) (lf 828739301008605196) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 12215148598) (lf 7969876248729490063420) (lf 1220629)) (node (lf 3825655849) (lf 1008923970718318616) (lf 3825655849) (lf 3825655849)) (node (lf 121510733439131) (lf 828743699524943892) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105473) (lf 7231952420594004721684) (lf 2105473) (lf 2105473))) (node (node (lf 86322065875085) (lf 102265521111098) (lf 86322065875085) (lf 86322065875085)) (node (lf 138551150198940) (lf 819747499211669544) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876163) (lf 134155385323570) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 101160438923300) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 7969876238833885413418) (lf 13221601413)) (node (lf 100616656707719) (lf 7084306408210998558736) (lf 100616656707719) (lf 100616656707719)) (node (lf 129207314800843) (lf 864786791604420654) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 7969741112153366380552) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723147) (lf 102265520603160) (lf 1098981675117281330) (lf 5301723147)) (node (lf 11216124835161333628944) (lf 11274616856) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 51133264076869) (lf 8265123242996786741326) (lf 51133264076869) (lf 51133264076869)) (node (lf 114852675792889672121417788) (lf 1098979473543856140) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237015) (lf 15033172035) (lf 1098989372906750020) (lf 1237015)) (node (lf 66524816023593) (lf 113260167282716) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555767837) (lf 105014500835364) (lf 53332555767837) (lf 53332555767837)) (node (lf 17248821441) (lf 8707709960891962720276) (lf 17248821441) (lf 17248821441))) (node (node (lf 8117288054694580748428) (lf 113260637388878) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268019740704) (lf 100067235512366) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6778560549) (lf 909835982755938374) (lf 6778560549) (lf 6778560549)) (node (lf 3408183) (lf 972886377069330468) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 909828284765110320) (lf 7305658333200028598407)) (node (lf 26940786647049) (lf 131951059927056) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970471896088716) (lf 864791189650931766) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16443662547) (lf 8117396129536604045320) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175837705) (lf 10469269532) (lf 7453331383668640809016) (lf 26939175837705)) (node (lf 4094058533) (lf 16912449560) (lf 4094058533) (lf 4094058533)) (node (lf 135804116164807) (lf 1080987063388209236) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664527037) (lf 882786895388770324) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 84626873552489231146975240) (lf 1080971124630487086) (lf 972888576092667978) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 8265006121918684200988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353181) (lf 91265841102886) (lf 16980353181) (lf 16980353181)) (node (lf 3293453) (lf 8707836061681529323540) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 1008923977362178134) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 119858981978166) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 118760074313808) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 765703201487142950) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 7969876236634862157862) (lf 1106053)) (node (lf 2214797329) (lf 138551552344184) (lf 2214797329) (lf 2214797329)) (node (lf 15503909063) (lf 13825114190) (lf 15503909063) (lf 15503909063)) (node (lf 16846250155) (lf 630578717038575624) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 734172510832263184) (lf 945864778902454320) (lf 5033517067)) (node (lf 26941189349415) (lf 9298023783451228373008) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750412305) (lf 9298086860234290741312) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577781975) (lf 6789068428839538032652) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 1080971123422527516) (lf 1062950674377605176) (lf 5570207763)) (node (lf 101717107859607) (lf 1135012667535654936) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034163414) (lf 134149546172424) (lf 15034163414) (lf 15034163414)) (node (lf 2105567) (lf 81369229557780) (lf 2105567) (lf 2105567))) (node (node (lf 8043618171440365453450) (lf 927843788759089210) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 102265856147496) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976714764448) (lf 860288695843356722) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440927) (lf 118753161773092) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3359067) (lf 6936777505910978658346) (lf 872488965)) (node (lf 1368227) (lf 85771570872336) (lf 1368227) (lf 1368227)) (node (lf 58829979639883) (lf 123159932829786) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 828737101985251336) (lf 1957999) (lf 1957999))) (node (node (lf 1206980094371930116) (lf 981891930814890000) (lf 134154914824240) (lf 1206980094371930116)) (node (lf 35737416622121) (lf 9298167898639304491024) (lf 35737416622121) (lf 35737416622121)) (node (lf 133605092909203) (lf 9298239982621621616704) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980598971) (lf 972854491231944716) (lf 16980598971) (lf 16980598971))) (node (node (lf 46731190542357) (lf 12886237248) (lf 7969939299124273365052) (lf 46731190542357)) (node (lf 35737953558553) (lf 1080983764853276696) (lf 35737953558553) (lf 35737953558553)) (node (lf 8191345281055680184474) (lf 882810540257738772) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067521) (lf 7748461254658811691028) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506572230797) (lf 963875879145439267) (lf 121506572230797) (lf 121506572230797)) (node (lf 516151) (lf 864783495485456424) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 103360469008444) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 134152767078436) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1098997067743428650) (lf 1006706695)) (node (lf 8486322024707362447522) (lf 8855193839290336739344) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13624713357) (lf 927837188803641390) (lf 13624713357) (lf 13624713357)) (node (lf 70926083956785) (lf 74772159791112) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 9731956871) (lf 113262784528408) (lf 1098986073163857970) (lf 9731956871)) (node (lf 102816619585683) (lf 92367030124568) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544200349672429731908) (lf 8855446074954330406990) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 139105067245789) (lf 7969876222341210996748) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838675991) (lf 16107044931) (lf 1098993770953326660) (lf 5838675991)) (node (lf 105565532897448) (lf 123155772080156) (lf 105565532897448) (lf 105565532897448)) (node (lf 12839366271999406669852) (lf 105015708942372) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3219847) (lf 1098986071150592020) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615890572) (lf 117658683621460) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1153027620231151800) (lf 11677630510) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 134153706717247) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 134153975185444) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 990893079265738800) (lf 79790579942186610048679940)) (node (lf 12416524455) (lf 8264925050528321617936) (lf 12416524455) (lf 12416524455)) (node (lf 61028331806795) (lf 100063611879478) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846315731) (lf 8707709954294892953608) (lf 16846315731) (lf 16846315731))) (node (node (lf 82208726765350394861289480) (lf 878297595318222876) (lf 1098981675519934520) (lf 82208726765350394861289480)) (node (lf 4094107669) (lf 1008901980485435416) (lf 4094107669) (lf 4094107669)) (node (lf 9076798002144061571222) (lf 981902374564741206) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345131196) (lf 990873288056274964) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84628054252200188107210760) (lf 878304194132918326) (lf 1098997069890912330) (lf 84628054252200188107210760)) (node (lf 138001394393267) (lf 8043708243428550230044) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 891806191083634730) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 91262686642212) (lf 3490065) (lf 3490065))) (node (node (lf 1826977) (lf 1135024764781297750) (lf 1826977) (lf 1826977)) (node (lf 1459221259480481796) (lf 138550679928886) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1974501) (lf 129749620613200) (lf 1974501) (lf 1974501)) (node (lf 3342661) (lf 91264834207782) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 134151559315494) (lf 1597573)) (node (lf 6509830161) (lf 819734300642705424) (lf 6509830161) (lf 6509830161)) (node (lf 14564253893) (lf 13825409102) (lf 14564253893) (lf 14564253893)) (node (lf 1639371844329750628) (lf 8117197971152999383048) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13624254603) (lf 878297594512916496) (lf 972888576092618800) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 9298086833846011674640) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513262256791076880) (lf 1080969471202066496) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1693423836756623448) (lf 7969660049559096819724) (lf 1693423836756623448) (lf 1693423836756623448))) (node (node (lf 12013707411) (lf 11275624488) (lf 8707809059874974351416) (lf 12013707411)) (node (lf 135801968320663) (lf 1008919572671741976) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626072694859) (lf 860285394758287372) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056415) (lf 1062930883168043028) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569877) (lf 963872585778118714) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107741) (lf 117659019165736) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 891810589130145842) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 846774590507466788) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3244381) (lf 6936804527508742930474) (lf 2483134469)) (node (lf 1368103) (lf 7600761199080276983824) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 131956428636256) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 972852292208590856) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720901) (lf 89619862323216) (lf 7231952437086679138354) (lf 86321394720901)) (node (lf 62126769446959) (lf 10469212184) (lf 62126769446959) (lf 62126769446959)) (node (lf 1089990970752647314) (lf 1008919572671791182) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250171) (lf 801717704855011340) (lf 16846250171) (lf 16846250171))) (node (node (lf 5704491029) (lf 1335380) (lf 1098997068951388220) (lf 5704491029)) (node (lf 66524279136281) (lf 1135039055815114776) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 972882532805312532) (lf 1810525) (lf 1810525)) (node (lf 8657969249) (lf 1098979474080727060) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506840682645) (lf 113262784577614) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564855) (lf 8855364989270316662824) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 107758515519556) (lf 1925283) (lf 1925283)) (node (lf 3211569) (lf 134153035546660) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 882803388063301680) (lf 9597689991)) (node (lf 1384489) (lf 100065222246416) (lf 1384489) (lf 1384489)) (node (lf 15906611397) (lf 963865985822670894) (lf 15906611397) (lf 15906611397)) (node (lf 13577380161132323012656) (lf 6936777487219280986120) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 13892706443) (lf 119859854393368) (lf 972875381953134642) (lf 13892706443)) (node (lf 837769598262853778) (lf 12885426200) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215151174) (lf 9298239990318203011150) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139105067049149) (lf 972854491232206860) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12282159239) (lf 16912769148) (lf 1098999268511547460) (lf 12282159239)) (node (lf 105565532897448) (lf 7084333436405832597532) (lf 105565532897448) (lf 105565532897448)) (node (lf 139103322218715) (lf 118760074313764) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178761) (lf 1098989369685524500) (lf 3178761) (lf 3178761))) (node (node (lf 778273) (lf 123156241842260) (lf 778273) (lf 778273)) (node (lf 1597507) (lf 131953073193006) (lf 1597507) (lf 1597507)) (node (lf 1958119) (lf 122609103142986) (lf 1958119) (lf 1958119)) (node (lf 3375425) (lf 16375218212) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740061028098951421956) (lf 3416479) (lf 891816085010481200) (lf 9740061028098951421956)) (node (lf 1400875) (lf 819734302656217104) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 1080963974181027894) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554908754148) (lf 8707745983091911983112) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 79724190736521) (lf 878304192388087836) (lf 7969876246530466807864) (lf 79724190736521)) (node (lf 1387139474911428628) (lf 927841584031383576) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 53332287348821) (lf 1080981566367072342) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445872510601273245884) (lf 7453232284685629177876) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6107144219) (lf 107214598209590) (lf 134154914824272) (lf 6107144219)) (node (lf 138001260109979) (lf 981870486714220572) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 1004423674591936554) (lf 1827035) (lf 1827035)) (node (lf 3408153) (lf 134151558971428) (lf 3408153) (lf 3408153))) (node (node (lf 1826971) (lf 1080983768276009050) (lf 1826971) (lf 1826971)) (node (lf 1613957) (lf 123157785346106) (lf 1613957) (lf 1613957)) (node (lf 131956832239784) (lf 990907373118521426) (lf 131956832239784) (lf 131956832239784)) (node (lf 3260743) (lf 6936777503711955402790) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 1098997067474993190) (lf 1597575)) (node (lf 15100813469) (lf 79170474541072) (lf 15100813469) (lf 15100813469)) (node (lf 14564253833) (lf 15033172052) (lf 14564253833) (lf 14564253833)) (node (lf 139104396091627) (lf 6789068426640514777096) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624369291) (lf 878304191582781456) (lf 120952453726256) (lf 13624369291)) (node (lf 131403384971431) (lf 1080943082922999824) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033618231379) (lf 963875881427320896) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259286072) (lf 972854491231846412) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12013756563) (lf 837761900606865448) (lf 1098997068682952760) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 123151745450008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104575551798932480008470554) (lf 134155385012236) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023615) (lf 801722102901522452) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280084) (lf 1008908582051905594) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472861) (lf 11275272232) (lf 139101174472861) (lf 139101174472861)) (node (lf 106994141370981130044981282) (lf 1004421476105519154) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 846777889042399268) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 7969840210036866383914) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 9297861653864642740240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772278987) (lf 138554572243056) (lf 15772278987) (lf 15772278987)) (node (lf 16040943823) (lf 6567788562548890320904) (lf 16040943823) (lf 16040943823))) (node (node (lf 702640716170477700) (lf 1335320) (lf 846774591849726002) (lf 702640716170477700)) (node (lf 62125695639569) (lf 927827290380009496) (lf 62125695639569) (lf 62125695639569)) (node (lf 48933972369429) (lf 8043744299713359953998) (lf 48933972369429) (lf 48933972369429)) (node (lf 68726792364093) (lf 7305739392490930634764) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10470203538) (lf 14631067738) (lf 8707755023276515573828) (lf 10470203538)) (node (lf 3825541145) (lf 95667980976156) (lf 3825541145) (lf 3825541145)) (node (lf 68725718605909) (lf 134150351216660) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050849) (lf 846758099175309332) (lf 17249050849) (lf 17249050849))) (node (node (lf 121506572181645) (lf 1008919577168183374) (lf 121506572181645) (lf 121506572181645)) (node (lf 96716463925156082222497824) (lf 8855446054063609479208) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8929278100447367282850) (lf 1004423676336767044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391797) (lf 990899676335603748) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 134152364376112) (lf 13355835527)) (node (lf 31339370061863) (lf 9664364560) (lf 31339370061863) (lf 31339370061863)) (node (lf 129757137682628) (lf 1008901982096457774) (lf 129757137682628) (lf 129757137682628)) (node (lf 1990771) (lf 6936804508817045258248) (lf 1990771) (lf 1990771))) (node (node (lf 7600842263877932630150) (lf 131954482479128) (lf 1098997068280299570) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 14630469656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748167) (lf 1135024762163740756) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224653533) (lf 81367081975828) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 31337759285257) (lf 107214061338670) (lf 134153706799174) (lf 31337759285257)) (node (lf 32439015923739) (lf 783712105122873372) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766813) (lf 16375341092) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326217) (lf 134150351355924) (lf 3326217) (lf 3326217))) (node (node (lf 778267) (lf 13087211604) (lf 778267) (lf 778267)) (node (lf 680003) (lf 105565330604086) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 134153975185471) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 990910671452045348) (lf 3506497) (lf 3506497)))) (node (node (node (lf 92918464454789) (lf 3359103) (lf 972880879511109680) (lf 92918464454789)) (node (lf 102816082649227) (lf 8043618164838932889616) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717199) (lf 1080966172667183162) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554908754148) (lf 972852292208951304) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 79724123619464) (lf 107212853379100) (lf 891813886658396216) (lf 79724123619464)) (node (lf 65424633258023) (lf 1135007169977434136) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348761) (lf 1080987063925211232) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007735) (lf 1098969578475929620) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 1008906383028650038) (lf 1098999269451071570) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 8043744272225569259548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555800657) (lf 105015708942384) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244315) (lf 972870983906312228) (lf 3244315) (lf 3244315))) (node (node (lf 1564815) (lf 1080987066810892384) (lf 1564815) (lf 1564815)) (node (lf 12027736550504854511682) (lf 113262583201856) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 134155385585746) (lf 7181262891) (lf 7181262891)) (node (lf 3195211) (lf 828753596270444582) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p40286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3efc24f882f1062220443b883d104649640e984daa5931ccc2818547257a4b1e10692c59092067c3c4c7e30f114a9e10c92a6a58729041608b9c9f7f05e4353849f0a413eee357837a9dd73bac7dd8ee709863efa2c4c56d0b114b0631c86370b7d4afe420886590ce219295ec56d041a151c2c252bb8bba17da95cc05b0086021a95bcf4f22aa12fc8a752b59ed6455c262917ea5671c2c38986ec896b19cc25a52b18af21a3c20784f0a55f15e4635928f0d1e13c280cceff2032131480852ad9e9244c42629128a557423478c84c5215112d609184b4a5531cf4901928b0b7d4a9e2b6873b0b0a483c1e252a582ee127c28f52a387ca18442df52a18b5e007c129437d876a0df294fc05b010d4a7608c84b6a537005c00f8086a5334a2c9475297808604f494ac01b010d4a4e94984c109763ef2949cfd9098e3eea948c5790aea143a947c05b04a54a362bb857909614a2e2f285e10e493f6e1f3811909693bbe357837c9dd73f6c77584c11ddd3f6e26684c51fb5480e39e9202a5131d041e8528787ce12d23aec83b0eb94a1684a909b08da428a76aced31daa11b476d5141a282451c236914ca50708bc2ee824ea503030c14c527f84360e742b3927a86ff0ed41bf527d876a1abc1bf527b8302072a93cc61101420a2293bc7290d890aae1dc82aaa4eb0ecc10e83cca4df49bc13e4279845a022413c5273854e49c632286410b7d0fb61ec83ec84fb08b4044827c8b2b1d0c2ca43d58e8e0f5291dc5fd045a022491d827d24df1ea43b0526da4da39240748ea6a4db03ac0768e10a4d73c24724816120d949a639586c48f570f742ff87ab24c5499e01c83f2a4cb0ed4332866906f5498e116808f04f90fce2e183f28fdb20ec3f652618b9e1b9c33c525f8dd219ea3b9c7d50ee531ae2f38c6aa4bb04dc0cf525b8b92177491052598a06161292bc3b30e8e08941e852558e8e164a929c7410de54946421924f90b2215c32b524d8e8e08941e9524b8c660ec415c80c3052d49260688100a48f0e7c922c74107a5490e39783c2a48315b439b84930b0d48fe11083d2a47b0f642e183eea47702248f0523987c615ec2bc8414a46f088c90e4e938e8e48da082c1611d2503fe08281eb01fd48de2ba82250b2948d67e185c522b148ce8bd85c3229912e609184b8860b0ebc18252318eb21f9a905c3ab241548be01a83eea45b0c24635522b8056054c169831ca45315e48d4802b02fa080a913c7d70f5f22043d7419d8ada161c0ce9225907e1e0e43b8782a44714248dc48178cae205c40252218d561aa42df521f844248760688102a4373e347f7825d1c9d0946117825098d708bc635521987660f5290bc5cb0bed4856356855f0de5484e1f182210206017c0698414a423088408244878af60374243520f8fbe21164238844a41b0884081520b84320f1a904c045234200aa903c6a702f20d9a902c3b50d6e480e31b8724a40315dc1da86b90e4947fe11283d4a3fb19cc09182da839f198c33e41cd839a079c0e751fb8baa015420251f984ba47de11a807123eb1e643acc8710eb147ce31e865ca3e3172c88f51ef822e47b602291eb837a04ea8f4c6af0e49479e39e86eca3cb213c3cd51e3904222043ba51e1805e03a405451df8e9a1f928eec5fb0c2d476e2fe8616a3b30dc410151d787de186c8eac7e9109f217c42751d3837203e405f51d1835a080a8e7c69302b60c723fec7fd10de1f928e6c65b0cb21c928e5c6710d720b728e4c69302b613ba8e3c20d03ca16143c58881107947160a78685238705bc34f91c18ef6211c43551bf8c7619728dec1eb03d20aac38d831ea37718f415551b9875e05343438307236f1a7c3e2888110c105163568530827f0514009813ea36b025405f51b38aea165230ec5dd04de0c3c03082528c3318742cc8618a363468409d51af8bf6186a8d0c1150226080a243c647090d0aa61dc82a88def15ec323848a8deb1bd438486f6a08708cc8d048558af6121a3fcc83b0ff1205e44088548fe321bc3fe474d8e9a1fc23d4c86f0f51200e3a787fe800f001c00185fd04f51fce2fe85fb20851d4e3a988168e9f1d3c3f947ab886e1d543d642a587720a923aac75510051e8e3d188710f551e8643787a0a35b04640a151ab90861db642c876ca35305540ac802a82a7055c0a9802a87a70ecc1e951a78d5a060c29851a581860ad407a51a38b921972635c06504a52ebe2bb843d090d1a061cc821d07a50f161d583c480ff045c16d407980f201fc015467b8d02169433d4ba5974a0cf41928339174d2e965d28c6b064e2eba5d2c32b06822e9287ad0f523460d0c1958af4a34743d46358329161943d619e832506762bf2595c5050a0613dc5954bf5a1ea0e145fa8bf70a722fca87acc01180a14e46034ec59d8a12ec26390f49d8b43dc26091129ccf3b140738e66a343045c33482daa33f07a40f881caa33b06040bf918ea33707ac0f981caa333130488c519786120d4a11ac2290469464611785ad05a209528c5d18d232e46427d8d18b1f620b841768f989f6342fc1718fb0a32f3edc17190c6a31b463417082ed1f39465683982ed1f25464e388870903020df28c8d18d21dd463e08b802b0b720b728c6cfaf05ce42ea8c5d0b91f4e0b9c874518980ba01841015187808a050a8c2c3d909960fb28c1c2190785) (ReplayFast.packedGroup 6 0x11748f9535980b609429abc63b01a646fc080845510a94d56317865ca6a7108408152efa5de161a9a8c5dd04a14d3e10f85650b254d362b08592a697060c29953498c6211d29a3c61508d14d160f980fca6871a8c2915341883e040a99fc7d510f54cf621e8532a62f083498b533b844a164a99cc0bb04364c7a99bc44101454cd6069933381760402998c21f25cd4cbe42d8656a65b063435c8532a65710242425329825e067a993c40909124c9638d84f0a64708342c353218e720f1298fc0d302014c763b787dea637034415453198e760f1298bd241244a068298ac629237d4c4e0bb81a0a623034497d530f8e760f149078586a61b1ab4299485d8fc22172985c5372613088c2c9530782ee05c40cf93058f061dda97ed2fd0b114c0e3bd87dea60305dc351849f0a414bfe3188656a5fb211442d52fb8c7a0aa297cc64705514bde31a82988ee303d43b88656a5eb1a8c29052f390a6212a978c58525df1b1c976c853107d4bae8d580f487ab0ecc1ea52e98176071a973c5630b254b2e3c8883ca55f087490c52a980ae016410152a58b9217da94cc1e50f291dc63b8885ca50318ec24452738032021a92dc5c92575496620c84f0a4ab10242785243818a03d2917c72d0a921612915c63d054d488e091867305b9480e3448306a3ff003c00d8142a3f3029407f51d7845e4aa2151c3b90545474e1db922aa38f15b48e351c587b2475a8dec685259546e61dc9272a34b08bc94c419d841a06728cec03323f1463e28091c4a30b08bc95751838ade4a927dfc73324b1222619b91b8910f0cdc911488584664672441c233231d22062b78fbe8d571aac90147ab811e1eaa43fc3b1250121de2ba925490eb08bc92d48718756490a1f9c3d907e521be1ec922e90cf1d1432e485f83da46f242cc74323fd211e02091d2878f0eac1e3429787620a5a13dc22d04f510ee1ee843a907708548d245878ada161a1ffc3db07fd10161ed8404860f0ebc183423f845608fa11ec22b047908ee115823a85330ec414c443787ba10da181c3af06050d961d6836485370ec414d48338756460a1e1c3ab07850f061d583c0877f0eac1df43ef87b20fba3f1c03d23090fae1ec83ea894b0f7c252440187b61002201c3db0805101e1ed840689430f7c25044a987be12a2251c3df0945147e2b7851e8a4715bc29144758ae611d228ec56f0a391e2e3f1878a8fc31f8c3f047d38fc61f4a3e6c7e30f991f0e3f187c28f671f8c3d9477d8fc61df23b8c7e30ee1079642381e48f0f211c3c3480b908e202a3eac84710651dbe423876e8ef7211c3bd479f8faa1e7a3b4c7d50ed11d7e3ea875e902320ec408476790761d9a42bc85910ad202642c8808903b219c40e47c190ce1f02412c8671049214e43b8874906321dc418481b90ee206a3e8c8770fa11efe43b87be8f2322043c8475191021d42417c881105d20864408820900b220440247cf91021f3a3e2c8810f8920e6429883882f7217c0bd483790be20da407c85f101d200642f88008f73217c3dc476590be1d92416c87110592036438880c8f6f21c43db459f90de167a3a5c86f0e95204e43788128e0f2224383484b91061c1a3cac8870e0d1e4e44287068f2321fc383459f9096167a0f2c79303c91e3e3c881e48f171e540f2477f8f1e07923a8c78b03c905ee3bf817a801b1d44006474b8e960032969c6a50d890d9e1d6836686d30eb41b445218ade148226bc57109ad136e2b884da89b315c426c44dd8ae2137223cc57308f111de2b98476886b0f7421a443987ba10e2219c3dd0865129e1ef84a68b0b15b42c245818ada16022c1c56d0b054b3e10c92ce9f770ed47dd41458aee05122cac5750b294a261d9928887ab08941ea528f845e4a3a951c23125453bbe1da8eeea4ff02ec93f529d87ce4a72916c5e72459490610b9240a4171cec90552638bfe498a924c221249112e633984b8a39708cc8e55207875a481a8fdc3db23f546ee1dc91baa34f157c8d342a787720a9a156c3b90559122e2bd848a850708c4141428784620a1a142c231050914b62bb852c88930f94224407f846601fa242c57b0909120e2bd8482891315ec244431b876e0c6a18fc3b7063d0c861db832089630f9c2584381876a0e021bdc3b506f50de61da837884a708bc129424f845e093a12ac22f04a90a26118828885af08cc16b42db84660b6a259c3e709650936117824c89e715e427944f18af213c2277c57909dd0c661db8318863b0edc18e4681876a1a0216fc23305bd0b6611982d885bb08cc16e428b84620a2a20ac3e3082912de1f384b689d715e427544ed8af213b21e7c3b3079d0f461d983d0879b0ecc1e645918aea164229ac5770a6914c62bb85308a5f15dc29745338aee14ca2c7c5750b1d16362ba858c8b2715d42c952a187c64b4a946c3e7251949e611892788b7b16f49505247843a491a8e4c579239147f611991fca39f0edc8e7461d845e1872972c5cb0cf14b8e081805d04a14b860b592df90821de64338778a5bb0a9406c80d1010d1e363c681e4a5b7172c2fb92d98b5a19e2413c847104d1f2643387c8a5af08741e952d58c3e18942df42a38e4a0a8c10152d380ca179c20a52d181b2035401543f187b20fc2967c56d0e761612840cf152102064c75844b587ce12d2966c3b901a246ea965c7330ae2)) (q (ReplayFast.packedGroup 6 0x530e37383a2a983199c94e54bf876e0ee402d824c9f6b14047da54bd872621c2a5dc3ad0d4a1e42a5cc7c50fad52de39c821505824c72a5ac03f27030fac9c08234a96708c411782a6a96312bc279466d8ce219b2a57c743261152b638584f0a9571c348d954a984461652a53c1eb10a9529695f86a0a94714ec351872d041a4e7c1cb9424a943026c0488462a847085c06294230b11527e05d821b0395527691883eca937063435c8530a84f1cb4a135499819a033c015534d8e7e4d32a4bc22510ed525610f8590a927088c8d953d5842e123c9ea54918d120544183548f85564e0c3868680a91b0e3c5fc548b8a9206827dac14f0d0a136a737cfb51cde099c8415489891a2b62a43c5c707e1521697686caa41302541189208a8db0cdca36548397d6520619b814d28ff1a1c183547d8a02141c66d547b8d0a51c44358845104e1624a3cc1d309b551dea3b8c350a7a2d52a3bc53b0a922d32a3ac15b09e54e261099388a8e7084c0b754718d0a1a6aa37c14d029e2f92a36c14d28d90476090811d040551b639982130a124e22a35c74523e549a6351853f24d151a610883930e5e0cec1e15467876e0d3442c5465876a060410154638ab2164aa30c18106fd517e0c184430a65517638486b30d6e468c2df545b84820ab266ac0bb01fd2ab65568cff1562123c66a4aad955a124c2488cd0955b2ab42468a94a8b3191c06e8488a8a3514461e533782fe035c99b5457836a4682a2ad4312315514e04a944ca8a330e42498a68a89f0214081544d8c0e0a1aa25c28701320254080527d873a49f298cc21926314d76353935ca893159c379544783023bbaa22c32514f1510e334867ca83b05dc2a0925ca6cf50740c6936706fd51060628209091e4e7c3c7d1ab01e51e1606c82490555059e3c780f281cb010405f40e382ea0eb410480e50336038c073877f0ef2059a072c7850f021de43a880e502cd50fe2e78678a807191ca01543d854a50ee0fc8320a873183c1445437825a081c0cf536b8ef61f2a554d36b03491c9e5548727181550d616e91cb0ce614c2a19c7130d1a1a4c7ed8530a85b0a9413f8152a8530b3c968542388ea2026404884299030b2419047278e4e29a23e1c545042650a2393cc8107320f34191868123260b24393924d2846308c61c8ae5042e124c2a281350f86161aa11ccff166a33ac10b8545026a14142c287c385ea1f0c42452e782a2508a640cc810e8e4b9a640cc810e5650b2a18c11705ad50be0ad84f0990333fc3968c80a85b30e46118bfb0a8a1a9436292ed248150ae15f8b9e990333fc6408b3519d6085c352854528531414a13c585284b4bb436254238ae20eb434482cb28430c14a0fc7cd0e0d4bbe39692eea8234b44155540b87ce0f94297540381ba0aaa652c48724f24be2554cb5328161af46528aad156219ec550854b026e500ca0f8aa8a80750441038a28994b502c35e8209187a500c654867b1932152c09b9411194a507e2aa813f283550460bb86a328215076222818b0a65506621e9418a83704dc7b554198e121c34299941583e62152a01d415187249343a3859324be500aa0bc34d24321c2c38693fca82b124461c87470b265054a0b8c16a82b1af433d94151845505e35e867b057203ac5ec8c23090e04dc09f84531d31505609b9413827e3c62a08c19f10fa49a2982d3050349503e3bc877ea8172d4c534940b1879503615c8bd8a817124c35e867b2807500c6115409808a46d2a03c87d0d89501602280bea6d34da40d052eb80da4baaa01c137280304fc7af53ff83e614ca9fdc241054e0a9438d93faa7fb090415593fb83f20c7a97cc0dd25f14fe605493f78ed21fba9fac7ef07dd4e6610f9398a7e7102424453b5876a4ed29f8c40909054aa69548086a7df4bb42c253ed887a11829f5c1f302054fa63bc87db078d4f9e2e5867ca67b1ab499e53e5881a12129dec20d0a0a04bc9de92bca7c71e0c0d053e1830615640e5530f84324c3a9efc5a30b6619f29b3c287050618449b353dd82a60d529edc831107d4f6624f851ca7af1e1c3ef53d5818a03ca9e9c56324f54f460f583d2a79f208441e8588a79b0924167802aa7971d1491f5229816e48a21b4c17506d14f260be817f00554f1e0c28202a78b13d42784369871e0da29e1c22124894f060c181ca8f1f1db43c7527d830249f29dfc589277b4b7c0b853bb8e161c4c37953b98ed221429dbc68b0e494ed6359837d0cdb19b439253b3843a4ec63a283d2a75f087493d53ad8e1a0aaa9d5c7df275321142c453a7807202b29d2c6b706fd4e8e35685570de54e860ba838703414e7e2a4872d0b0d4e760a291fd1ddd4e6e38a837e86d31a941b453998e86164a9cbc60705094e563a19330a727214c3ec53918e7a4c529c7c0bb26c14d3e39f934ea71b158c10f8876a7174bf432a53898b124b7c0b75387885a11d29c2c73f0ac24c229c1c2a505561904144533b8ac21cfc99d53818f3e1fba9bfd1ab0b114df61e1930302dd4dee0a9831ea6f3032c23b53778d7214d29bac085243d4dce24982c1261d4dc615a80c3263b0f1498e80f2a6db1acc9b6536f819e040a9b6c18505aa0e029b5c7850ef205aa9b4c82f0f014d9e0c68532a6cb1e0c3c653638892118a43ec78910f94d8604280fea6bf034c081535d82f2148a9adc7452492) (q (ReplayFast.packedGroup 6 0x19b416e55df8af6034c10155dd842205aa46ac53d0b09234e46988d50b7d576e105821504222842addc4fd2b7533d62b6857119e92d965b28137025a2c0a5b2cabd026a2d92aecc2cb05e9575e31f85beabab155421e94190b26079c0f585330e2a21523c7c2b90186124c3c79240aba70314248863108ed574611287470b21573e04a8288ab9b1c3438a86ecab971ccc106853d294a1612ae4c2230201571e10e83d0ab8b05dcae053db89ee22049ed8582ab8708340cf55c1841a06829d0c20b274156fe1608a64819303140648761015156f6198832f166556ee3999470ab7321243f0920aa79f1ccc10993cf1f6956de0de9408ab6b010c0a055b39b3e0bac6ac55b18cd219e2ad7cbb3177212345dd55ad84ae0d52ad5c82110c156a62e792610dce16cc31655a79972339c2478a9eab4b06fc09f413989fe04e2ad1c00107e156866b082eb1b4d567e0108448ab3b0e74378559b837a5012accc01b05b5565e08b9595808a05023fdc095050d1d7e3af87faab2732d42a28cccab2315fc24d558f82d6563698183c298f7144c63d558b8a86152467055898042050aac3c021002205028cec0512339561608b813aab0711b49465581893e30c2abfc043252a0502abec607051155ee10c873b078e483c96755798eea05baabbd4f11f694dfe24780c5042e4dfc07a55759ad24a846e653f5807202b43b493f4aae7181c3165571822e0b72ab7c30920854fde6b593f707e555b634b956b90ca1e4aa3ec50928f94a3602a85d5080548e62bc857709664a3400d85ad247155a600688011ab9559e1098733290e1612ab2c1c1027d558e0c8813eaac3053c10984ff0e5a557e9708584aabb0d2c8c7555b83861bba672c48d19c52df62ba857716fa339429e8ce8a38b170c8e255598aee15ecaabc0a10c221122aaac1170cd20b72aa9c7eb07d9554600c80be8193031c064874aaa9f219434f554d8ace04faa9cc2c12a71552e9c986c2aa930dac1d1554780321122aa2c32106a5550e0248140aa83045c0a0553f87a60d4a416c50b105a1f9aa9ec6a1257e1602a9dc7650eb554e639c8631042a1244927d24f078d54de39b849324a249021e0c7390781493e92787dcaa6b4e4c3625533a3ea01daa98c5790aee54b2a97c667251954b608c84b289730f9c25c552b8c0a1182a94c72d0d95549e39f856529292dde29d8b76aa4b1ae40c6837ea9c715b42a28fbf290f4afc34d51e98e7a47a29a2c1e726894646184919105b551d602a823ca84317746a74da38d0e50823e8c7d106cd3686356852c9b1f16b41294d7981d202ba6bac08b0151357604585fb086d09f62fe827c9a9f0c241294d418d5e1bba69ec30905b534ce04f80a106fd34be34994748f7300dc0198e128f4b1ee43d24d2d84b208d2694c03f290d349639a83c31a474e0434d4d17876a0ecca614d139a2a35746898d9305d634ba689cd2d1a2a35746918d1705d6344a691cd291a4634942668da129c6368a691cd291a66348a69dc6670cf934ce1758d331a76538c6a04d338982350469986670b8e00fc33d92610d7a353c69e4d23a9be348c2668d7529c635e2694c5c7007e363c69283f10fde1e7c6944d9182223642694c5c7007e0edc1d9823505c6095c1a88d289b1f0bac2e3803f076e0ecc1f887ef0f3e08d4178825706a2363aa71c3b50766070c37483a49b2319842534d2d9a2a3574a718d9105d634b2a76d4ed0f29538e68a8d5d29c554860b08072a9ef171c01f83eea9c70b9c1798d24a9b71cd434d83c727031f844364d4f8bfa471268acd5d1a2a535c6a74da9837a04fa30dc5fd0c35354608c91869a970114690c1bd235934566a58d151b5234841da83b305c2536c6a84da985ca352a6aecda9076a0edc16c86691ab937f63d0823c9b530b246d485c729ed36a6a8f95212a4a538c6d484c52a4637f26d4d381076a0edc17882d90cd236a29c0c3b707660d4401f8257270154966a09523876a0edca6c5521876a0edca18551f859253da8f2d1e50c2d54763c588291f69546e3b1875900e1545e3b087f1086d54564018436aa031eb43b38d6aa9fb0ae41608aea9a8f351c1db83b9250609bca8094fd1a9e545469054fdaa02351c1db83b9250609bca7e95171a520bac6c7551785e2545aa8cc667250d54061db8d4707721774a80551785c653f4692551585ca53f46a554d1a9a208d2a89c33706922f7aa88c7c90efd543e5c582b5172154361da83b7022e0b7aa85c14f28e254268e0816aaa0f0b0415c8c46a99b173ca6655058a4a12c2a81c5b30cf1540612a94ff801e006c0a054fd876a0edc1dc94fb85b20b5c2d694f980360952a7bc3b5076e3704a6c8d92a9eb022405454f38c22028414554f1904e1e529d4c5ff086d1f2e9d487caa9df1d4c3fb51f5a3ea08d2a76c57301960792a75ca170662286aa74c08f0bfe10e2a73c08b015953963338676a9c70ed41db81230ce60b7aa70cd6501511ece3d98706a9bf0ed41dc94caa9bb302c1978bec9ac70ed41dc93969a8f358c6a354db837a0e82a6cc66905b135ae04480ac9acb1d943cd4d639ad6358c1718d6529af0edc1d98352a9ab1b9c33d54d38cce4f9aa68c79d0fda0fbaa67c1bf230d5336372867ea997025414154c989be3f6a252c66102221292a63c043298b04640a04d6b876a0edc16c86691ad5) (ReplayFast.packedGroup 6 0x21ac430877b10160794a5d879102d605bc23a810b011a1a8c096813100d600360bd800cadaf06340c183a6a85b0db416e5429a85207e4a1654298e461c8438d820328520c82b61c2130a121a1c3999660ad6b1d5c038569382ee4b22b22c13505f15236a4696452d8617cc3868b9d2d260f54b428c3714ce2b8c1588bd70c8e3054247833f1f4d5a4e5ce96b50e1a302415d8a67187a5a4c571842923e2524cb7156b58be61c345ce96b518125a145338ae300da38bcb498c3cad6b2e741c182bb055e299c5eb80d1187a5a4c2e596b515c55b0eb6182732dad4b9e9738c2aadcf1a1c3ba877b0f8a21ac18282cb17f20e6c61f96e58e521a6ab6bd6c32c8a5b5c61e85cb08523a4c61b96e11fc15b8e2848c36adc3140c61056df9842140c61b56dd8a0e3082b6dd25f08d15b66343814d25315b5e0348323181230f439a842108522b8c1ab8211231e50bc61556c3ac8a5234b6185f307922e7457185cb2cea299c0368e3aadab1ccc10985090b1155460079550ad6b1cd410883c30fbe2114b398103186e086c284858516a214dc2a496b4ada759e41a196c0ada30d0c19e8ad6ad9f2b84b29c4fd15b95916b299644ad9b2b9461c84ff18595b2e15f8a5ead8b06b405f5671ad8a0acc15f8a548ff30114b3847a395a20acc563423d8f4608f23d3c7a70ff247ea3d2c23d0f4a0b0ab64c28f17155b1e1878252ad8b290415c8b8aad8717cc1ac53ab84324eaab60ca132d7f0ae456856bd978e0ae452b56bb95ae0adc56856b9ad72302aa5cd48129720f0ab5cc2b717b110163a68404ace7088c2d185a1246e59ca719c0311c655ade430886d0f8a1f8418381d307850dc61b8809d27055ad6ae68c3ead2f0844b4b56b394260afc56356b1856e2f3ab57cac7057a2b5ab56cbdf057a2e32b55c09505495aa609696a7a5c21622b52cad70582284ab51c13502d55a862c4813525c15a7e1cd82dca85750ac534569dad3a0adc15e8b8aad3b2e441598bcaac9b59345a85483846e0904a41569b825a4efab4ccb5107322fe2b4bc50927555a561a18ae2ad270d2c57156918e461c840de91b0acc759e43239662ad1f297c1608c00ad1b07e407d568b81a61922aa2c0d12c86040cae7836b03d25512b44d2cf2d0f483c41953ab8e764eac419568584424862b41cc0b057a2e7ab40c0532c9159fe605967d858229a2b3dc6a7259559e6a068a68acc70eec1c18a6915ca2fb460b8727029a15cc1cf839b16a6598c5fd567797b60ae453547278e4e3102b3ac5a30b42487cb39d35f0c9159c60de813b2cdf008405f566d826a297a554c207155159aeb3582b9056e296ab35cbcb05822952b34c0bb0751599e6069665858229aab31c12d01c55236a469644acc3521c2c4565f82b65976120831eaca7172cb29548d8b965232b2dc135169159663b38d74acaf0afc517565597362b1c27f8b96a91b1c5438686ef291a3edaaa7c6870d3d02be343954e815702bc00180aaa91b1c34a4696538c9a3f5ab24c0352c9159468ef886ea47f2e84b2382bd247e3032b27c48f182959369de8c20ac97592c52d82bd1481592e15f82c117215926038923110dd591e5d082bf14d559162e58fe4ac870344152564187262e82328c84310ae1942b1fc393187d58f615a8bd697fb58f41c9838517f958f65f8838d181958ee5c88ba107122e3ab1cc0d10436040ab1bcb3f056e2d12b1ac21b038958ae2d185a12c5558ce10d80faab332e8459c83951721353e18495991a9d58c615d8c08a91b30fca468393072e30243408b50ac5f218434d548d987e2fe4a46838925ae3022b16c7151a660dec1be8287031a191caf8562b853e094400c8286ac5302741435627945e29641c78a6aa91b2d44a468c3eac4b16942d083091a9e006c16f52c381764b0c96b8b90ac471404a8553bf84264efaa3dc4fd28f5517638a945ca79b08cc9e6531d842a4c728e9c5b923a5582e345960aa7b714e49ed54e380720fbaa5fc72929c535e60178d78a96b171ca5a5423891e508aa45c20d29151f0e39687c2a6cf1ae49b35371842a4dc2a0dc54b283546f627e91bca34b52fc8d25621ac2e224aaf7c5d72bdd235610688d48f1f085c3c755c58a7a57129e7c4fd279d587e01b8234a3d30ed48f451af8b8646ba9b9c21726e54c062a09300a30715048c14fbf8ada3efa443c733110d58763a29218abdb055caf647b9807e1ee2a58c68b2961518e10f9462a8bf1574a2f53e1843e4f829cfc20d273d4cf62ad933ca4cf0f649334877844221da42cc3b310b120ce39d8832ac37034c94051a78aee469ab0cc1e703e60402b0bc2b1122d585649782af122d584e1d183a903020e02b08c0890bfa09eab07c4cb07e158360e08142ac1716ec2dc91a90056104427856098882035c242542f8d2650bab03c5d70bb21c92a71c50329c558163438304a73315649cc5603812a024415456018b0e202423b55ff88b603faafec1830a6157ee10f858eabf30bc471d55f78e361c5433a92c0abe71ac4af955f583e207a40e355f3830612ac2ae8530abe3182422455ef8c0217242df55ed848e0c7aaf5d5eb1c2b385407480ed1d5d385670a80eb1ca157ae84e95e99cfe039c76b4f21abd23c841738eecabd30bcc1748f9aabcf05040e355e58436033c10155e39ebe0bac86c4d059a8e097412c8d04abc3)))) (q (q (ReplayFast.packedGroup 6 0x2fe40ba95c10f0620fc1068c211f7e30f22e0c64f291a170412c90070e1a029c61b822107a6099461f872d20422d442a492c3074e0d6c2d185a10c92034c23587fb0e1a08841e980b92cea4d645719691025a3bf477984530f563bda961c64f186e029ca4685c104ca401c61f872d27ba4086386822107a6169c2d185a10e4618bc34080b1016e06b45fc92c30d4a1924aef815323524b9c5f550179c520bac72e464fa00e1c34053822107a6405c1cf85c10566523413382650c9e2cfc5ea8bcf0e6e4ef43d1464fa02e1c3405380b90166401c11083d307360e7cb42948d0b82099c13287230e42191c06893832362589481093130b9610a4af1864f2852307c57096e9187150a62468ad9277a303a810c70d014e401cb42822107a6405c1cd80b301a24e0cb12872101720e7c39191b10c8e52345a78b47091a172caf150178b42523405390070b820acc05d822104b2168ca148649167e2f6c5ea80d30a9259d49ac90170c9a408421084530909405e2e59016a853029c80380bb27bb1c3411083d3074e4c4c9e3c0d1017202cc38682212d0a169c391872100f600ac9ee93c6a6270884b3a5305adae14ca961c2210e1a5a140689705291d48fe9c28c3ea00f029c982948d0b8209940539007181230dc15782190e762f5c91f942907064b0c4198b510fbe522c42292cf26175b8461e523f9812099c12c82652cd248fa803c26704ca0af4b4e8c07200e59a498992c381a2169c2d087230e42086c05880b7035a0e7410193c52585401e15e969d0c8e2ffc246825904ca4c2c60680bb200e2d12a45c547184150a638a870d0de614dc6108c3d0a0652947df5313968a1cdc60093bd2d5d4c2eb4e864717fe123439b87150e1a1bcc29b8c012d06140ca9e523f855e2f5c39d8219187e02942d3871501762d441ca854907861f6c3ef87c90f0e4e84a458bf903b205cc1be837f01720b24b1583031c862fac07c9428a00f0e5c9cf883f0f060294a4595c502ea30145f895252c56401a2e0c0a7173a1c342e09685247e4c16111870d2b3148feb4e864717262e4439c80a517360864246923f16725804b23883f0f062e441c88b95026e068a91fd69d01a2169c10d80b1016e4f1491f52c3adf24e0a91fd6ad064a5a0cb6196ae8b830294053923f01762ce42e08b9b0e1a08841e9838306464c2cb3980691d2613d45638207025a4c140b641a3834607440d245c1814e029491f948d01762ce4386822107a60e0c10685c107362e3c0ba8b9f2c0257043c1883f1f7e2e522e0c0a516721c3411083d307060eec5ce80e10b4e168c2e085a10e461c6c1d38ba12586192406980b30172040c9ee93592bbe0db41908354a5870834146864705862e4c3db848d0f325c0401d8234a47f0c8c5ce80a5014e1c345c8969d0e72191c5c9923f07064b0c59c820b07861f7c42287872626591e24685872c03151c5ca52c381a2169c10d80b1016e4f141a7523f973a2e4439c8323014a029c38692c31672082c1c883c30fbe21143c3931317222ce4105969d0c8e2e4c39c87150e1a123491f85870a6e1bca989cb9b2612155429b931317315666b39842923654b0e38692c2a78b1c8c390815328ca080c9c1817d049200aa91fcb39172248fcacc9687273d029ea4693c5014e099c132960116a22b8c0968c3d2c8e1becb6e816d23821a72b23d6dd02e1580613382652c62491c61f8ae3187a1ca46108507280304d40b853c5814e500415f965704ce0994b59812d28561cc49e25401814e58c492396470e560afc13382652d6650acb3693c582e2141c52f41718d4221ac3bd816d82e2074c0b640a78b96029a98bc175244b04dc96447278a1a574221cc1d9033d029eb2586472c62170438a870d0e4e0f3c1ea92190706081410e8a41173a2ce45cd9317006e08d43cb879d0fda029cb23839b0dda2e3c29b8b9502ea4904912925c814f1fc45209317014e2b1c0968b9b17260314b3883830b8218bc2a4939f107a20fc402878308ea067c0bb843907de17ec1fa914a8e4f2e7439396572c96191cb388ac7025a5002393cb9d278a58c41cc839f07920e0c191964b077616942d0871b14822b1cb23820f0e56580409381a92ae25c1439383552c460c840ad8b96ac03592c32396711ebe2b1c09a8b94a78b0c8cb2586472c621c54386862f0e3649341e992d70dde08140f48a4117262e74b388b9b158e2ce4b2380c50e6e04b41cb85492ac25c04b008b9701ce0fe49e293bea62f0e0c38a870d148259c45cd8ac7025a5c04b23839b0dda2e3c29b9316ae0b1c54390870d0e365b1c151531782ea4c5ab81c7c92c095c062a4939f244a0692b38ca4109222e4ab2bd6571671592eb388b9d14ce0ac45eb5631ac962e74b188a66adff00041f7537d89fe33da527c73526f9285e52783430656285a527ca79065228a2524ca4f14925bf62468a4c95d70d0c57556fb86962c2ab7cc06104a55bde135825f1c555a2e2d185a124925a2c080537d84224df2b62c0932d895bd69118320ade7156c37656f1961a32a42828c98addf019412856c780c25b1ab76ce3704c23dd2b75c24106a55aae0289648a9730354b554ca78e6a0844a5c4c8b9916123c65356e9826a141c7b456e38a062a7a1b8d6df19fe2cd42828cea82f71a1ca5f413183e60dc4152406b8e5203142b9820f0d36) (q (ReplayFast.packedGroup 6 0x54f456d56938e621c6cbba97910e1a5e741e79219070608140f4821d0b1213cc41f84ab0f065a4c56d8ab7283a2b7ab49c7cb17c62d045f3812f2d255e7639883232f3a2b4c56d8687290e1a82bcec2132e7b5e1cb9e57938e365e4426982570c821914323828d2f2a5e5c39b97992f361234bc982132e1e5cf441e88052ba64dd4bb8579b917e23042df579992a625542df5797926624d42df5795928a25242df5793af2649c449387cb117d5e4e46087cb12515e461a6965eaf1f24dc49c85beaf1b0cc4aa7578b85a20df2bc4d73d108221942849470a5c31414109812f25c24af2031c41500c60c82bc3c8412f0b219434e57838a0a51c2bc0c231045e590abbfc2130e6e123460b918f18215df609a87310a0e05c2bbdd65b15b604dc55b5779a35213c2b23c5070a062b8237dc7310d3a21ac43188450ef61efc3508ae1026a5914133816c8d4359b4b2392bd0426151455b924715cd1a7635086fb0d395dde2868e92aeeb18f432280a70bed5dce61f924716a15dc644a88930b7d50aea158c3caedf0abc5e7576dae9e2e6abb5ca69056a2f62969c183096d401e1c492d283ab1ccc343869b10d62184422880b0f8a16240ea81d308ee401c1835769815e2102ba0c6872e8154a6a948b9aae575cac59c5767908220fc43288530d361bfc93b576594be0ac45ca5729ae522e82bb1c49d0a69579e27895e709d55d8604c8286aebf2f6c5d082af18194dae9b58304aebb14d40f884f2aeb7084c0a69734aeb31a8c0bb97578d8a5d5643e819eae871ca4ba186a0ae2b21944299714ad2f0d24b4b4b3d825a2cf2983c537272a15545a98c231866081c0979306aea70e4cb445751973e302c1578bd8ae9f2f541578c06ae9b0e545a7574b840e463a971d35925c55d265cd9747972a4d2e10994bf0dfe1f0a2afc55f26955d1656882b515ad59c6b38869aae8759c43655741a97658baa84d5090d355cfe1b58284ae7b1424b9dc7330b110c0e3e28302ae73308c5fd854702ea4b142c14da38042006c06f43658e52304c5fb8be90ae61a94165814d1b450c0e3e78303051e0d92b9bc50d0b295cd69708582ae67039c9de550faa1e5ccc52d82af14a95cce520950faa1e0aec1588bcaae63056c1904169825a0e5c9cf8549108220fc3bc878302d20764ae140a78bde029aa94ca6505622f529f7d3ef2a515cbe50982b115a15cb65cf8a6905622f62b95ca2f05622cfab94ca6b05622f6aa42c73329095c9e0a884daa90b15249cf839729095c963759496a97352e49c15723825a04d45bd5721a02e039c74c565b825a596ab8fcc39066e2fa2a0fd41f2c094b1e9638586ae37124cb8d571dac9e299ab8dc48d14b92f0e3998bc2ae33578c7eb5017a02e38eab8bc7290eee1dec429886b2e2b1b0c37f869aadcf30f45f58b51029a5b9c103971290132024ae95713825a05aab88ca6505722f52b87c7a7200d5c360a6873128e65c2e3bd886b2a9d4cce10d9332ae131cb42a28584ae0f15542c65705893e136ab6ed6dd18795c062a483952d115ace283968ead5f1434a17569d827e5ba2af3c155096d05fe010817f2bcd06760ec819cad2307c4190568b829a5812b43c5330a5a061c94356758e661f2ab39c68509b959c642988628f97084c3e5566d8e6e1622b26c14d02d5591e39b8580ac7b155c2994bdd870a2f72b15c391168158961c893aaac032d041ca8bee8f97520428487caab8b59ac5338efdac7a30225ebcefd2d3a30241578bd6814f172405355c195ae2b4415b8ae299bb13fc66e55998172054aac6c687066e1a7a053c5a9014d54f62828509184546de2c48841107a1f244028477236e305aa99c34d15ad52960199532a91f1024324540fa81e05aaa46c211025a0e44ac6816ca8fb047c1015475a38205baa14cc0727bb0adc5ea44078baa101a9e3c18d030a12da989c2cf074d4b9ea4b925f24994b0e2848733238547460ad831ea36f52045f04dfd9bfa1e5a8d5cbff05822972053c5f3014d449639187210e1a003c00c805d00c202fc96b821d23a1408638a870d10a30e74379484d807e5342003c5fd0c2e213442887a90f3e001c11a40f1a35603c2803c5d528e92cae8db9490923307a427847b783d246ca2e0c2c907860e0c1be40c797be0b0452b40a7814e170406382212d15076ea3e96cc82531edc3cc82348193082c1ca8870818f5234063826704ca170405380c918120abc5eb80d12b9230dc39d810115c6086cb2640c984ce099415e969d01a25724603873702022b5c10d8b45277a3002063c5c1014e5234114862f1dfa191c06895c9173624645ce8b9117261cdc10c848d16560e0c1fa810108c611a4563821b085a14dc59c8587107a20fc402878308ea076c06395c12b8600dc09480c89657029c2e08efd01a22e7407f80692b922e6c39b8b9116560ef4080821b158e2ce49de8b949657029c2e08efd01a252345ce8647172603fcae48b9b091a1c6c1fa8101224a07a42108429296a44ac2788b2a9dfb5a745ce4ef7891a2e6a779c0370c9e53d26b2c0370156193e6b282348b83029c2d185a1200e1704779864f0c913bce386822101a659cc2c98e9308a6107c242464fa70a193c386822107a60e9c9e396728c9f1c3411083d30386525a2e0d007014e193c61b85c10e1a08841e9839f16a20e0c052948b0736) (ReplayFast.packedGroup 6 0x21491b40c7a3565a948d5967f2d66031a8d5c04f018e2b7627a8e928f771c343178681248e2b54a5d8ae6818f013cbba80c72d4a191c42f83d5249a2b645728a1315a60c8c3988491018a5ddc56e8adb02a21a1c3238ad90e2a18bc34d886b10c2209c40587c509b611d4a48849d093e10b411b8adf026214d2063d1ab07760b04b3f80c714c21eecb4743fb84220fea3ddc14f06921ce410894dc818f46ac1dd967f2d1e0eec38d9775014e191432087bb009e14349e280c7029a0d24386821105820eec998858d145e158409796672bba0e549818870a35746ac8db967f18061a140a78a5b041e1cc4b6894172d1d46de02797750c7a191c05387150e1a1c6c42f83d5044a4934a3783232cc61cc48db93cf0b26497caa2954f10d6218441387c52c0a0b2433a849d1f6a29842488c10a79f089438693ceab7f1a1ca0b8135040e1a6c51788630d021efcaec8a58ab1f2194a3853cfa79e4d3433d5545a8de295c5f28be3041e53763429416a36f1cc4a3786410c8a5dc410791b70d0e5e3ca0bc1352a114f3e998813f2cb63d7a8dbc927125249c28d5c04f0c8e14348db8e932356124452d51b7809e1434bba86410c8a191c053871b236e46ac3dd967f14b64f145ee80c70d0e45dc39886670d3613ac43583f91016574a9e2c24102b647249d5c673064146debbb804e8b83053410983292d510fee09683912b1d013e1fd8ae1014e5dd402783fb180e56fc8db81db1872021406886450c825e5438a871b020603fc0f493ab17d2034408181e701fe1ce405985c0a7570904190964305a2573a9c4c2d1064146de1fd8c392eea013c60395bf010a034439c80a70c8a1904bca87150e362f845f4810301fe079c05991b70b831a1c0a6834904222224bc6823710c221b49c187c50fc2170418251b78a0e307a5f0c0850482056cb21832105a2573c07f494795b620262a28ae687f70fec027880917c2251cb298ae497c3191ca44494795ae0864b36884110ca1cdc5728add0d0a5b4434f8ae490130fec404979d15c920261fd86472912013c1fd96a52eea1c6c39b8ad715ca0864b36884110ca202419183312cbe2b4a404cae527562024aa78ad290131c6c12091d110120e4455b47bbaee20b0449789310b7d1e961f383e309d50fee1098737009e191c1fd8bdd0f4a51bc0ed87bb091a5dfc5ff91ab182e2f8403480d12a9e040c435886d043621143bd87e1168e4b3c0b5819710651eee3d281db07f651bc0278bdd04261cdcb5389470f4a076c109966d108221941fd8737009e2f74aa782132f122f923d2d53d0c8e5dd402783fb0f4a03445ee8737010a1eec246810317c2086c0a68b4725c2303a5eed51329b91eee10983fb0e6e1eec5f6814d2d4e251e09a8c228f77084cb36884110ca191cbba804f07f61e9404287370f765a5cbc683832f02034438a8721125258ac5ee821b28ca518413f80fb016e46a23d2d67f018e0cdc3d2494388ba03fa3ddc7372a9e2f7a3d2c2130e6e59fc8d580c70a121234bb4966c87f75dd4120804f0e360fec8e881db0f4a021413a47a5acfe5b443dd43fbaeea090402786410c8a191c05387150e360c8c3d281db0f760344042964307f6123408180ff2f2e079cae795452f150fee19182130e6e59b4420886507f620261209643010a5e040688323043603ec04a80b7278a1a744aa43fb842620240a783fa9013300cb128b4a8f77084c39b86472cfe46ac24687bb05825e2453047bb842659b442088650e6e300cbc1968e8f4b5dd412086410c8a029c38d815b06421464350d1c90a371074697451984660f9c33985be87f7596cb53404f8d42191cbba880910be013c5708c1317d230e40ed971f28de5a4c570862f041e1cc434383af1286251c0358c3b248e2d3c161c12d03ab5c2c0b5404f8d42191cbba880910be1c341dd8257051a18bc2b68737009e30b45728c172d9a2fb40a78213075e1a242c48841107a20943e4879109b6137424e83fd07f6075453487a52d0a0c8ca4841d58ada1c5431780c528461d44216851b02e614d4619404f8e6e1a8432397751012217c38683bb04ae0a34317851901c25a1416183230f6a1eec3d0875d009e2b645698add09fa0752027c1db042651bc9c496a7006201c4027805300a246da28cc7370d42191cbba880910be14642b687150c5e2b645698a1315ba0ebc0a88687042e031427e85892846210441e842d104a1e443a884db0a3605cc24e853515bd146639b86a10c8e5dd4404885f0e1a076c109858910822194a0b83cf2432079c10e958d0706084c2c4883f0f061c543178be117ca295c5a093cf28461274216853517ce144c28c812d033d505ebba885f06465b0c39b82130b122104432947117c9217e1a694170482217a350c6a10e365dd4bc8864710122b9461c8bed0e6e0534194953d1846084cb5046a18c8e5dd435088099012304c248969290131234249937514b91a86bba871b2f22191cb1786a115c2304c5f4971f10125a4e9ba8a6490131a1c39895d3100e219434c46a1ac5e5dd438d97910c8e4dd4398979d2d262b6456d8a1310121a82b49c73104261624420883d10ca2014ac68a572ba62f82b17c7312eea1c6cbc884d304ae0a34b87969315c22fa4b8f86872902307c3e296472c5d5a4e269828d2eea095cb8780a72f260fe4b49979dac8e))) (q (ReplayFast.packedGroup 6 0x19241109335009e17049c2870d009e0034398822107a60e0cb4283230df646dc284967f12960b0c5f145c1809e08842e0870d0b260f4c92f96928b831c34027822107a60e0cb42800d0df617046d285092c8e307a2e0c3230442170461d4da58e620c8c6d254dd842652fa6d2d663236d1bee5f086fb29b91f2e027800d0e1a1f2c6d296b917ba5a54a419429292200346d296b90f962f74b4a9637001a520ca148687029a013c38682070e625a5c962812f2a11520e006864b17ae520c161c5090426053439882c2ad2b2f1c15b8bde9b4b3694386804f29225a52b4bc4f529255a566d2804f270a029c33c9693814e192cb3b965b027e5a3e7b6864d1ebd59de300862c8b8359fc28487312cee2fbcb8685c100d2123408180d3183159fe2848b412e1a5b0c034848d0206034c5a356778a12084c398962e9b4b1c34027822107a60e0cb4283230f960034053862f2cee491c340867705b23694a0fcc39184631045fd86a50f853696398967917aa2fdc5f48c3b07620b2c352814d0d0e3694a0f5679aa7a084cb3c8c2508ea2fbab3cc56d26962f8cba08bf2acef1c34027822107a60e0cb4283232cee30e46118b530e6e54f44a556778e621c34027822107a60e0cb4283230f96029c33e965b236e54f410996672cee2d2423a8b40acef1c34027822107a61cc41c1968506461c54b21894b0a6e24e449b95ef0dd946de60f8b4f17d2591c8db4475829a11d2b33d53d2cc630944a58b54acc7084c9a5962f1691597e11782330635594e30587faac5f0e5cb175643840e1614420883f0ef21e0c21cc43902d558be2a49625aece1612adfc5071f6a134440d88228f970034adf92c50e2a5ae43e595e52bad212e2b893010d4620c442555e58a0e1cc4b68813528e2588c43582110426081c4138c072c6e3ed424e849f180a1564afe55d797a20adc60155bf809e192c053870d17c2563e2eb85f6a8eb2fc415b8bc88f97013c00694750f9650a496280a70e1a19f4ac79491027d563e006958f2d711f2ea3a815b009e003405387230e2a1c84386871b04422f841e987cb149e19f4a6e958f027e06a434095e52ae20c849458250ab1f1434b7454dd97360acc5ea5475809e003438686fb17c251d4a41d637271e013aa40c2b7167d51d6006870d009e1bec5f092c5014e064409794752d725b4433e813f1e6d51d6a9e8737001a1c3402786fb17c24b1495e884110ca5ae49e2c3230d394b165e782b718012f861a696848df754f439b864b17ae5a14110832307a60e0c3e5894b149e1bec246869d2802218c03487bf0206591406982671725293e5ec82b3173d1bee2be934b0df62e849238b389297084c09692e10a8e4af40ec92c48f972f3c1598b948c87190caeb404f801a013c386864b2c9659acb6096790e62141c3e583d5249a0c8c1a683832d7a053434395bf041e505a3e5c00d2cf2013c386864b2c9659acb60871b2e221f2c2d685b30c92252cb5e834d149e486428781e9043a0c74334969c92975b0410985070e62252a527c15b069a0c74339894f881234ba3e5c00d2d825c44109804f2cf2141c3988a4f129e51bc3e596bc929f0034386864b2c9659acb6080a70e360d3490c83cf03d208744a7831c949f0034b3c804f2c8e5c443988213149e252cb5e4a4f801a1c34325964b2cd6029c38d815b069a0c7490c83cf043a253eb6983832cf2013cb35934b2cee5a7c08b867d100f596c79b404f979e0ae452f400d8c7a013cbba800d129e2b8c31e8c3d184230ac527814f09f21a1431e82130e66201c5f58337282d201e31e885f2da2201a4a7c63d009e2b8c31e804f18425dd400680a7129a254493886410e36253c527d1ab186d253e61e87330426141c5f08beb129705343e5c33708eb1a1ca0b400d8c7a013c5338c210f9618f40278ae30c7a013c61e84750c8e305406285732eea1c34283820f011a253c615814f0d0a00344038c3f17d6549c4a583af16a2302439a958f0efe05dc2c685551861253e31e804f011a083c28384750c8e305406280a7129a2544938977504ae0a34386862f0e36134c9e28beb029a253c0768e9323661634604821f0ac2293c5a88395187d253e0a686870a0e51d4b728c3f2a4e2d44097816b0eea1f14402894ea8eb21ac430880b0f8a253e23b970f060d11d631e804f15c618f40278c3d09ea5dd4107850d1856053c342808d001a30fc4038475129730f4046924d248e5b9a403c85f08eb302439a9416801b053c107804f2eea1ca4006947101da51d2046c32306920f54604400d8e521a140a7820f0c8e18f460a80c50ae6253c4a5862f29022fac1d783372b1e588c403877f0f26042c097813308ee11d404686a30d4a0ff400654818c8e18f460a894f129618bc42f8c092da20eac03547cb814e5dd4027863d186e30844a6895124e2520457186470c7a3054b8e8a67018a18bc61e8503042e1ccc2c4883d100a11dc42088650e361f2c61596952f051f2e61e87332e3a095c14684d3278a2facb8787caa903191c31e8c15186e5c7453380c50c5e308461e8503042e1ccc2c4883d100a11dc42087c9129a2544938871b15c60fe461e8257051a520c28784d32e1e52045f593ab82b64eac69754918ac64c229e7c33b07f54c0e1c980c7872e2d12027d775009e46ac06351b7829a1a1c1039416a357) (q (ReplayFast.packedGroup 6 0x13c3dd894b02d236949c781690436413a6d2c67b2da204fcb2d8c819e6e2f862fa83589297302461f8c2106920e4c9a547bb82d21c3411083d30706252c5728ae10f76491c1cd8ab715aa05d49128ada8f77252c572870d02d25a141918ae717c22b4c3438ae515c21ccc2b6912515b652fcb72820d10c21eec55b4be192962b94573870d02d25a141dd953315c2013c5718323044244942e0904f156d252e386816904420f4cb428323009e00348db8bd9187a30e41d8863b0ada084c60b80cb12962fb40a68be11882491c1cd8b5317f604b40ba87510eea44940b54be1a36e1c340b49685064630e44a58bed029a308c3968da4929700348db8bd9009e30f431d8c17019618e4386816904420f4c1c1968506461c6c5f09317248e0e6c5a98bfb02ea30e4109856d17b20ec48928c231296151c37c92df25c61e043e7875106ce051c640562f8e5a04b42a49642a62f46dc61c8c410e5a1c340b4968517c2013c61e822107a60e0c19191251846252c8278b52a36f1c340b4822107a65a14191804f001a4c5c61b8bd50c760ec46098573019658bc5f4814d236e491c1cd8b4f17ee081c0ba82cb0eff5c0c3bf51b78e1a5a14191863b182615cc8db8c3aacc707e408151b78e522fa4343870d0c5e4494b72886129762fdc34091b6ac5f4c5cb179247169e081c09680a71292013c61b8945258205a4110800d0c6e512c31c870d17c24b8c9a08bf7248e2d3c0ba968517362f5431d8c13019615cc1d883230e36449409f964728860c840a3875110c21a72b23cef104b23bfab17d317014e25240278c37128a4b040b48221001a18dca2586390e1a2f84971934107a60e9c827c00d02d218e497186372896029c892904ea62f1c340b4822107a65a1402793172c5e1c34b4285f506a958de4948927258150060fc8100a6831c5438d82d10f971f2c190531782d20884006870d17c2029c02796370c724b8c31b944b2d0a14241e98383262e491c827c67b2682143c8278fe1203e0964b6453418c7218dc38d815b064208cc28c8d2f09de0f8c9a092c10822107c06682d3005602dc07f53178e361c3438a80a70c6e18e498b85090e66084c191965b027e2d2459c96231696056c19094432802098477f53178a121ccc1918191025a252cb3396432f1e14dc29e8c1d0c521bb4a218667262e0c82b1bc70d2d0a08841e9962f87060c8c284873318424d2c4a59772ac5b255c4ac85bea9074d2c6104169809e00340b4950f290617d45334d238692348ca345617ae8a284aaf2d76b1815575e1c8894aa90705a4a415475980251d45ef555f97920e145e55483801a013ca418efcaa532d1415a8b3ea90717d4a87541f8716038a23ac7332a9d0d960f383d28347585c49241698e1a05a492392d70d020e0c0d1941f15c9068e3868169043a486419192d707061a049239125009e003431781a3186e2f545709529187618ec1d8834d06c9068e0d18a1315b62b9c56a82170a8a1a94a1341a38e660c8cb3c834d266a4d2cb944169a24a013c386847524320f3c1028383290630f45348ae5184630e45a9863b0a8e04bc60b848f0b065ce441f839b0f0631040d180e702d1520e027800d290630dc2fa9528aa7b152cbab54838e1a11d41e783832432079c3999125009e003405387150c5e520ca9e8ae314262b6c55b863b026e151c95e92c915b221040bb9423103a2b7c216976309a154f609f8733224a596c1a18f312cce143ca9e85f516a154f6b21894b0a6e14f46108939126e307496084ab0289520e399972b28524cd41a1894a88eb11d4892d12515ca54f461c5125ac8e5e7460f4475a24a0d34191804f08ea30f45348ae5184630e45a98bed0c76085c0968547029a305c247973488eb44941a68323001a1c5423a8a6517aa2b845a78be9041e030c1d8812d236e053437e872902d630ec3ba87c50ea258140b9817505922fdc1cd837c88eb0c8c3999483156e2d245a0821308e9520e399832329062b6c56997692579520e1918733009e17d46108beb28eb0534970512586460034b96972b2a521ccca149335277a01a48925335aeca2f3a892c00d28525cb4a94979d2c965cac19180a7027e0d542e09729025a4cd48928eed1c4e099c0768a40a24b18e4314863b0c6e1c8c38a87210e36143c20e842302b634bc1f38519064209448eb8019224a12acaf88462a8535cbc5635335841a5cf22e0c7292669013e006804f0b825aea98bc1f10289013e027870d262e524498b804f270a170432580a72cee2b6c55b813f0cf604dcb475317809e17043869685064618bc98b92470d0251d45f08ae115a62b9c5728ad50ada1cdcbce9740a62f013c2e0870d2d0a08841e9838328520e6c5708adb156e2b9498b8ad4a8eb00342e087a2a8530c8c5708ab715ce2b9439b979d266b0834b1752df82ea0e2c92e4da58426141409a85452abd293e96f85848f9707c41c045c1809e192c00687cb0b5a16cc32480d30b822f5c5278223289d293e00685c10c961f2c2d685b30c92013ca149339001a1704b5c96d1001a1704b5c94832d2a58dc2848731009e1f2c2d6864b0b6619240698715258a252caf283830716575ca3a840905a258b424245c18b821c340279685001a293c11087cb0b5a192c2d9864901a609cc08146fb881213aa2e0c04f001a1f2c2d6864b0b66) (ReplayFast.packedGroup 6 0x52bc29b8ae515b61c5456b820b0e6a5b4409b839107861f6c3ef87c10f0e0bd496f925d05922b540b98380811b020c0278ae302d24e540b48083011a013c571924d295e497c55b8adb001a2b4409f8137014d0236041804f15c600342fa942881070034041804f187a05a404695e504461eec13b939516a509de605827718450a6e0bb875084ef0cec1639385188102360418c23009e30f40068bd902d21c341ea924d06460e0c04692470d02310433d8bfb0d4a04d413b8bed28ce5cb4a5781c1014d09de0a695d905960c0c3de408d8106308c5a9812f02d2013c61e82250f76493431d8c170ae600345ec813f011a52bc92f80a7844a003431b944b07aa18e4782828f103609bc77f408d984604bc1ea8323249a5cb4534946717da0534a0f8bfb0736310433d854b2836519c5f6814d249a0e0c1ea83231552039c9834083810605a402780a7272a0232053c16901064e54027800d0e1a029c77e949114cd068e2d685b30c91029e610850707aa491c61f8729026a5244b258a67069a083c0ea8bea81071ed40b481a3001a020ca949385145d020e3da8169270a068c13b8353040e596c09f96d102d20034053881f0a0e020c39a829b07220be440381d51e4a14dc2a086670742526c5f3429b8cfa201a041c00d103e141ca87965b027e5b446938d2b040e10e431d80a70e2a2f2c497893117fe2f7c52d80cb25820534403816b283e3cb4334877517e203b407587511c3e3a3c0b98083236a0e0213bc2072cb604fc0d196d10f6a05a421c800d014e1c8c38a87210e364e14a87881f04ee141c14d87350f963c941e183a10fb61de40b58147029e0c7418f893d05a2475a14dc71b02d2068c3da96d1027e029c0068439270a543c13b965f103e141cb2d870d1262296c9608807129219a492f831d03d2164a13bc2072cb610e431c8637001a029c38a870d103e141c13b87350f960f0c3ed87df0ef21e1c0b5816d03b2053c0cf819b0a6e15040738a632ee22984255862929360e8437942778a0e081c31d8637001a029c5e5892f12622ffc52d80cb258225241d0934d05a21c540068369179618bc38d81e703d20e0419082770ff60a1c050823704da0a6cb9087b10cce1e1c29a941d1809252638a800d0c6e029c497893125820da431d8bff0ae64c5c7a18bf1283e053c2868c028f6b05a40d184390c7218dc00680a70e2a1ed243ec5550a61207e6008bcf056a297a3dad6d1075204fcb2d867b1e923cdc5fe8353262e4c0cb164439809e00346048efd16a202346108a670a0e0b1c91f42f984220e441fd83c303b21f7c3c3925c858f04bc10883950a9621c43ed87df0ef21e1c21c4279833e21f493b41a382d24cec0b4822505f21eec31c8637249a0f541dd804f001a04fcb2d867b074e068c1ad80e1295e512c782881b04ae0b1c3da87a924c63d5c2298e9901fe09e4136828f1dfd206e97196472d923bfa3ddc4f50b29068e0b4924d074e19ecb2d813f05f20f541918225001a029c0d1834d0f7628bc5aa8b41041e1e223ddcd3f1a8618dc38a871b040e1eec40f8a6b17b630945f780c3029a05ac3ba87770f8a1d4440d960502e605dc1648381186a19d414380a10a66127429b84d0903f081c39481d52e6e55123ddc6390c6e58b4b1b87898e5207520d1c169249a0e9c33d965b05f20e0c1ea8323001a1c5438d83552e564cd4b9482070e52152cb11893d03460b4433a849d09a2207c3c4877d0871068e31c8637001a029cbb881a325810be60b4924d07aa013c0068c210a0e0be4b259385009e05a41ea924d1842141c17c8225009e30845a88b9d001a592c09787230e2a1c84386813f0cf6591c94592e285f30c8c1a696e682d3013c0b487bb05f22b8c5708ae5224a2b6c4a48c8128ea2b9a640cad7043215147df88490fc25b44a5e494995b62b843998ab7257a21243f08ad72da20e4441942f98f7605a400682f92ea225249c78b529293302c61c912518461b0e39d833b2bad0be63dd8169009e029c17c86c3186e301c4a49475169d25264a2894925820d2439a821107220f0c3ef8787025a449460f83fb291a50740ec814f00d230bc92e819b185212ac29b80a5268a0512361c1690f760be43618c8128eb02ec2b3862908d2109c07f493d87ce0f8c697893c990300349c78bd69297159c31495cc8d871eecb6886c312961ccc28482132cb654ccb1581d5829a07524a5c73328ea2d123e5d629070618dc38a93170f960e4447647cb8e461c54390871b2582475c11882330f951b0e006804f0e6614243dd96d1014e1b0c4a586370e2a04fcb2d9533070658a498b867d190158a61c88385168554ce284883329175e143ed494b96a20e44a4596888d871c54604892f12622d1431b92c1025a0da4b21854718010da61c1838b262e2fc217cc7bb02d20384027800d129630dcba7976d0c6e4e3c38a8c070e6a0d241088c3b169e0e541e187d910a61f5c3e787df0f0e1f6c3e083a9025a0bd417c82c906d236945fb4369872a1a940ba83690d86066c2e28ef2a6970c7418d815704a14c5e1688da586f658a41be494b8f7636945ee804f129618dc0b4800d0e2a0d4c33d88070436512c9c7975f262e4d2c1c19460900f04fc40353178a12084cbaf934b2c7646dc98b534bae924d2c98bd76f180146de2a297871f7d413e0c482869b4b))))) (q (q (q (ReplayFast.packedGroup 6 0x5dd62d085ab0c595dce24894b6aee314fc95a576fa116429c2628f14aa6b0e4c397953528d10d9e301862c860b1f6c3eb87c90f9e0d9c182576d8bd217bc91056f582b650bc8e4966d2de95dae38a87090cb917c61ac831c8bd717ac2f89220aecf17242d585f6addf099cb6656cf832a0664785560f8062583aa71c5c329c546f629c91bc9aa306fc6a84b678c2a2d9a655c733195558b6107962cac7b1ab4b1e568b866e5a2a9d5c69327554de631a9378ad9b1714b0f455f8d5a157a8e8c69323a159b62f396eea9630554a58545f8d6a517aa23c39d288d46d68da966c83b75b340ed96ceae971cc4ba557658e661612bb1d1d507d55d7684684cb1e315d5e5f18239179d5d562df979b2f2a13fc49d575393d627e424f89dca47f48fc8e45751891a32ec2848b10ae9f1024a175749a56e132c25e8f6299bb33746735745a4f21182ba0c05b2de115362a6973d906e1fa277bcef717395b26b648ef0ae733c64266908c98a70abc15e8c5296670d1c59957358bc2093a66eccdd16425cb627b8b2899bb141466e569dad3a5a82328c7370ca2161ab95cd2f0a1d5ca65c88ac706922e7a723c20d025e391a77bcef717255c86990969d90ba5a729d4c08f27515c7625f84c922fd5c366008b49070e2fca4edc48d168d26d64ed89b5091a275ab85cc21183e1234607570397462eac15b8bba9c7b09a471e56f18bc20942b74cf930b8e4232b73c4e90a695b4e87e84c52231471601f91c49d0b38a473c84c51d095b262628fdc8ffb1ff421b56c19fd6392412e8f84ad7b39447f8825d1f1d5aee7328fab04ba400257bc33115ed5ace25e8e84abaf19ccaeb4e238076388a5b3c5c324692b0e5618b66a36b1cdc928504d866e31920eac33703a91ef6b7891b50f792d9e8268b66a9171cd4a4583c6ad531c8c39095bd823a12ca63ac2190422236257cd5bd18ea0d2457c55c382ee14f4ae156a18e720f1ab4fd08928fa3e3a3dec7bd16115a7639c8654a7171cdc9c5569784321cec2c4920f26315a5639c8652ad2710f4242568f8e72194c42e9320ad1b1f4c287559981665662827cfbb209e3bbab40c3e307c210aa561d04d0422082c56146c78d4a05d4363567f8d4605dc2a185208d8f5d54363548f823219d263ad5bd18e91f4e2ef948e8f9b39ac0738ec68e0f0eb4343832b05961c1c3e687d32c0b58141b3c1d906cd59ee2818545284d59e6a459468accf15842345663a7025b92b30cec101ce398aa0fc397151d01ae1a185010d0a053c03553d3a44634ba11fc055047d4ca610f93d29607152c99443fb8a020fea3e8c34316051f1e096814d066e0b2c0ba941f2d161c043e887c6acaf4ac42df5647881213ca655c735195509e61cb8278834b04b40d256438e52085419e94bd2c774e04a38563785e63d7ab12c50d0b19541ea839625192d58b610882071469589615a8c52a16b3c9485a82eb1f3d585e10c8588abd3214c36055e5826a1342078c0f10b0d5766399868509fa5982aebc123096d53f6a7e8a8d0686286aa7ec33b067a28a248cc919236553ae34383311a4951f62e3884c880f01542035445a88a53ac1a4833714e95116a228a8c947f0e4c1c88a3ea8eb079c2c951f5843e46ca578ca6d15060adc54f4073a3ea01ca50acaf129fa286c15b8a1495e32c2c51382b515e150b61858380a7af39fca3a910c9c2b3854af4537d8e2a1c6cbae4cab8e5232aa98fc7230e421c6c1908203285a1c8c390811b28f933fe111931e98af1ce41e14b358e6a0f0a577d0d905ce3f5a576caed166a4f5c57784fd16512cd65768cff26fa2cd2576cc5727ae2bbc27e8b05056e2bb29ebc5090a024f5a62bccff166a13fc62b55458cd20b6aa99c0d309091eae1ae87aa80cf033c03351f7806647daa94c5c32d0152467bf828f1ee931c6342868718e1413610c820d04262af280ed01d051e4132a3ac15f1eb1519e39b9642a87b07a4b464b35a87a2cd2a25c01d0032003c123815300cd50f658682b715e52bbe5988b09056e2bba8e9d5ed23a550a63d29778a83b07a4b314b679612081c5b343fb829e0feaa0bc5c52949315e62b82b7193d4f5ea0b8c54834b0e4405393d70349506e2e196488337082c1c880a727ae066a98bc7230e2a1c84386931699ff33fc65482b718bd505e67982b719395006049809104054fae02380bea66b003c00880de86db047c1b682d6a62f4a2c12a5307a72a0e9a981c1f30a614bce09b8ac2a4bb079c9f5523f82b6146419051d783e60e028dac5090a0e325277ec12d04f1201e19b88068acb1594a574e9983d250023bac3491d310a6e14d87749d33141c1634e478a0a151cb9a4789825a081c3c44e45828e0c826a1c56d2cf6235269fc0d3289d09e6351854302ee09e2695c7332c49349e29e8177238d32061f3949b13f92c0e284962e9553182c1424949829e1a1440fc5070686505a403c729100d206e2839416900f081c283812f03a91f2e35192f28f831c5438686ef08ba1bc23dec50316051eee97081d9025e4b223dac3372d851ec6287842a88734e044194369846208bc119943c8607595c5a842f98722507217acfd304b2404a13bc80b0fbd05a672282671ee5029e10583910785023611782748107099c723404f8a8a5d4a006c083009e2b8c0b4800d011a585c0539395156d029e11186372896) (q (ReplayFast.packedGroup 6 0x1d1c23e8c732e7a5f7a651d5d723912cb611083cc888f104c639847d0ade15b42b88ced06461c343858409088e2cb4aeb97c088fb31cc23e84130e1a125c382856f03ae078c37e85710ada33ec67684092e7a122427a8b2d01a61a6c8e18aa70b9621b407686770fc20f1c3a08ca299f7125c2e584130e7e11f4678c677092d33be38281d70dfa19349c04c7398e615bc2b88cee98e733ec209850d2e791ad6111858e88fb104c35a87470e7e11f46398cf0966b1b149c98b3499e315c42b78cef193633c438286fd164a5f7c34c886d0fc251a2639c413092e199c386870b0ad51ad623e84970cce104c386870b0ade15c42b68ced0ad71024223447d892e199c209870d0e1210f423e4481a7260f1223ec48308fa2152223d7cd0911104e24b93f30826199c22384092f9d111e63984810ade15b421e8ce088274fcc63984810ada5b9c223841313ae4954321843d26f9104e24b85cb27e65b9c2238c73090215ac2b689d70825111e1f383e507c61ad2209c64308265f5435885bf088e21540ff93f10e495b9e63984810ade15b46705415887a10249ff440b88164ffa9f9cc730ae215b42408cda98e731cc28691b303d207ac9934c7389025754bdd448189024fccb73934f282a5b9c9f98561090231cc9f996e72fb65f72befc56f0ae2326c1a48b24afbb525c2b781e30dfa15c4aea8c9b279e2c92bedc56f0ae213d4283858d0aae2c92b73c67b092d50562b785712baa2dfaa03c6650cce57f29f9c4970cf615bc2b68571090233b424b855b0ade15b42b88ced0d5a10f4b438667282933d60c686b906f931ce2408c7319e949562e5849698e7120463941a586760692639c56f0ae257546774b03872a2c0a240d25503d6120463993f319f715bc2b68cfa98e7125c24094070812172c24b87050ade075c0f186fd0ada2cb46398d3b1a5d501e92a81eb27e714348d95381878e4e0434c53f18e26139c23e4481890210f49f844818e3649540fc848109e6125c33381f3267a4b9292ad25508125a4a581c54b280e2c0a92ad32b27e6495424b856f0ada0f94286840913e612242e58642a7e7495424b87050ade075c0f186fd0ada199c2868409165a33ec6978c7398e60cdc40d5255892e49549f996e70cce5f6620497d2adcf1c6c20495e6a4ab2ebc38a925503e210f4b738484a4ab1c6c92a573d8e1a1c2cb9e44138b5a16c420997d4afaf061c01557d58c86120c244844703f23b542df447d83e611f429a57d389da13ac0fc871b09115f4639f85610b195f3e24184850e365f360fc84f2af9707cc29a53ff8906121438a93fea82b14b4297871528294dde0c69376af93156c29654758e7e155ca3a963ca6fb120c42a84df082607cc35885348d6b4df424146b18d621ad42df57c78c762152be2c0d3091153bea778400af871c6c23d84f2af830cdc8e78c72af7f0054013813cab130044ac457bd8bb21a2c2df57bb8ade15c466c40038ae615bc00157b99072153abdbc80f0fe95ed62b9856f0ae215b46768409198d5ece39f9492af6320343ff57af8812586a001c7f50e9a20043f2843500060fba6e1c5730ade5eba6c5c1bf280934b63a68400897f15c42b68161097e142c08788131055343e13580008eff15cc2b785fb0865125ebd88d0f0ae615b469687f5101e1dfc24b4d2daf62343c6968dc30ae615c46c557b19a5a109c6e157af811610d2bd5c1950a9d043e2b78571021e128a6c5c4191b155d0e08c802aacaf0f841fa9656997f143465f4dd18e8616326c5cdd11abf014c2004d2d9b16357c2e385730ada53dc69687e7101a125c15f884cadd3203c3cd4d2d8ae615b4ba1477f81da362a086c741079d042e2e38d2c8213042c084810d0efd557655494f310a934fe1108d3ea873083c036955ca3131c342444fcfa312095276ac68f09e13b4e1b99438858b18f48dd82c5054d2a5633682d882532a54094466f8cde19ac3924ea18d161c9433784f2952b18f42ba874507665ea49f342c581aa0a22094d6e9249a0e0c1ea83230c7a0a342be87450c960eec99d94971d26197429b845d26b613d430a845708a2121c20e8ed3085204a454a8fcf1d4211b407582c4825345347eb8e830b8e04a254aca951daa3b44ba1d4f72f561252769d15f1da62a560758a6b2e8629a2162ca972e862a52094c03304ce04a416257ad8bba094ab74c74523e64934112857d0c961654a4b845d24be10a42118eb32146395484696e901d221bc24d97ab901e1fa2bd4c6650cc61c92bd3c21529b55e963578380af471adc308837e8d831a8c29f86c0a84b1cb42a286a5284a160297bc0cb25ed58ee39d82192c760f1a8f1c12f09f605ac8f184da8cab18c42488654af431a14280869eae7b102492a81f9091159ce16096a0a9b71a14a6d520b829e1404b3940778e6e01da381c40928b1195e398849300ee2104421886510ae1a5c381865680ef085c249858880eb0d24905400180ee000403a4553ae7a154aa46c33b2919541e85790b1098e4232578d50715e15e7e3028448af3b178c3925797a96600ac968805b05550ab611782acaf2708541e257918a7e127c8bf47b38ae60ec431a87b30531540e2e795030c595e3e1f283e10b6a169c316845eaf13297c60082c118415e16600838517e55dfe2b195faaebb5d748575739ae7242c2bbcc4cd210d) (ReplayFast.packedGroup 6 0x2e842849700ac0b06fcafd559794ce593c61b55759da60f2c3924bb7976e123c5df555f825a05b2578c13515e155767028123239155660f5870d0551552e3748468aa473ef47ec84c51dd933ce2828cf2809f13dc027551fac060392621c3291885325e605967d18792eee54f8c971775546e89b8f49099644a264bc2bb192d544615f82c117555406386931aa9e71a4c1aa4d418e823502629c6bd0cf5311e6298c470566325aa77d4ef05620abc54154ef988e0aec53654e78e160c82142c6070509537e1f1840f02aa13bc25785bea987291c1988a42850b55f4142809905555276b019796a89f29947498a5a9633123c58c53f9a446473a9f9c0d105554fc606997c6a7df18a432e4587841a14f42c353e9a3e217da9dbc56708d14e1e30395cea18f085cb9d4e058d265cc2701d05f05d63c62665cccb1f85379e29295d684fb540413e4dd988125f126d8c6b7070131ae63592a09b3b094c941805d0551361602984d529de128a6b9c5d30cfd355e6ab82eb05e6431a6abcf4905ce3c8a69bc24105552ec60a695112d150a0e14180d72ab9294e69b8a5305822ec269bc2bd057e2a3a68dcd371c06355c6ce8d1b29be35cc6a38de71b0a001e2e28259051e19340034d9d9b0a34dc7018d57006e4e1c6a383b507720964b6687970f3a1ea43b38d9d1ae653cca738dd89a6f34dc6d883b50766530c70253879a6e36c41da83b303220e826cec28f2c2134de70293871a6e0ba4a918d9ca70f355c1da83b728620b9c6ce47dd8b6612da32ac7df1016124431880c5270e031424887df0fba1dbc42b80f30caa029430a8464a73315e49db53818e7a4d5e31491f2a53f0344999525581a25724929c743295e117432e5251827e5ce2889c2c109225c82779c15b0d26473c190824106b13aa68d081409d1b0e9c1e94e3da046414c1ae90609c17034c9938409287a10ac22795329c13010cba14e01875e05343c54dfd89923c62681cd471a0609846a44df9818a5dca6f6c68d1bbb0d6418f4dcd8e8a0f3a6e0c6af24a536febba92a49b5708849ab4d938e8a5a126c3c39b07a5360e1c687049aef096c12e8e489adb38f47f54d698e2a1c843869607242d356e15c86331a3b1cdc03b849324a1345eb698f369a17575c6974cf1893e3ed2677c16d04224fa2667c71b2e820c7a666c4612f3e11a2665d0cf05d63d3a664d0f7222613147984cc5868e5bea661c5ab0b4617da660c46d0ff932fe2d785a70bed32e62d885a90bed0ab611882ac98d747246354c5787721d0c31e87249823039c0544b6dacb21e7258acb6d076a2c5493c94df08c52c566c18b15076e0ee45e383b51792547c1658d9296db360c1da83b907662db46b18b152abd2db66d58d171b812c566a3828f1ad92c0e8d095b49527084410a8a24832f5b3c74681971d5121f6a4e807090e308b4044874a909b356c4268dbf083237344268dbf10e237b42278ddd0af215ec2368c1110e221346df844f1bba37b4236887d0aea15ec5498ccf0846380427b8cb8952737b45498b031c112a4e4268dbf08b621c243ec84d1b7e21c422d87210e1e1972426ca931a16171c43e884c952710846e685c7007e37b454980e11b0e2c546ee846d07de21343f3825704b220346b484990bba192c90b8e0a962b171c01f88712ab211546bb8e0907de1934589cb6d0fd12a4e6f685c7007e21c45498ddd2ab211546bb8e0907de1fa44278b0323b52a4e6f684211b9a21c402085c7007e11b41f7884d0fca095c3a6928d253e35a2438cd1d006e21c46858ded162a36fc2e38a9307e21fbc3b48b13015253d40458d772ab237725b6c84f23b52c5643884271a152c4e0758d86960719346c34a939c1654bc6fc84bd08523802440d3f910dd21f61338d8690e3347401b8d8704ce039c43e8ddd011602a4438951a90fb55646bb8ef30b8e17146df844d1c1121c62bc857b00a2014caba486d88da29723fec7fd29ed2066397833d10e21f6cb8a87d884f71cb49f7423d811220642cc8597047a09ea40cc23510321e5c2cd87a904f520666fe82348e0b0cac16586870d4a1ca438288610d311c163e287cf2c091c062a4820d284d1bf603b920f2ce5191629f88808ad7511c0c0927b2b2e0722223c49f0a7e1344440882f1031104e418882285370a6c0b541e38772191439241df8442513a0ebc57303ae104c2b781df088e15c465f41d783be13d422384130e0a15cc0eb81e30dfa15c42aa94970a1a32cc6428cc316260d242b595090d362db4093886d043e4e640c181c90fc233041c18c56892f4df42e9858f03ce539492a41df888e3a4c20987010ae615bc0ef81d70dfa125c643887d1526333465a856316de2c0c58a4a938ac2111a43ec573082615bc2238e93190e1c040eb86fd0b1e57ec2c68223162a2dbc3a1873f1526332c6648ccd05820d241ca8cc5078d125e24b85cb10f93316677954a90fb111c9c0937d1d26104c380857303be075c37e857119e221f46428cc516d94e062ac95fa998b33146598b03162521f624b86630cce199422384ef03e221f2678c44719e24df639f85570b19495629887090b1933ee2ab814498e7156c33d418b83165f5a2b5c12f0a0e5422223c4130ae615b46094413888e104c24b94190db619ea23ec56b0a1d111e20984470e8e11f46398cfb0a1a5f7a67dc413088e))) (q (ReplayFast.packedGroup 6 0x7c2898940803f5a0400f83e1002e4544a3e825705ce0bcc86e8f65110a527c94d422d804a16d41f283e71f9a3f641168f7f07ae3ecc143828900d64ddc1c983911282256447685130ace3f7a1ebc3e11f7a00a400b8e8d094a08b47bf83e31f8e0f9c7ec83e51f9a0f847de80250b6a0f5c445828705125fbc9bb836b126a25047cd8431085e0ff2252c02907c2005c1f392932a46050c0e08fde845b0f8c7e383e71fb20f947e683e11f7a16e401483d7045a023c2ff87550f5a498c1ad82dd1f360d747d98e9f07fa4a4c7ef95230052005cb0643fd82220fb43f287f110261d2c21b83fd09493a7e1f08fbd0052005c746c039007a3a7c8f58eec8eab0f947e685ff011e0f8c7e38755086e11b47e9423d806e08f273ec0330b8a479411a4083adda096404149698c6618c44e497ef12d139ee28994e8847f175411f4e3b87c20f9c8aa8e019ed213148be4d0d8e261bba49ec98b1a5e27c2496c56708bd248e3a093ee92435f2401283e10ace02ec666490f87c60f94a9948e589ea5d2244ac5632fd10dce1f183e52fd503c631e925480d703c4035889506e624c246bc8f7122a360c4794373a6ea23941f3931b07ca235c9bb890f12420dccbfa97ff12290dce46b88e52636007c06882ab0b5e094c11083b9197e1d14b0e93b126b647cc1888373109a4732490c22101a20ee42ba91d92499246e1cb8958921f08842d780d111ca0aacb63961d197d23960688221002e1c841dc91b1001a169c2dc83e107ce19e4955893891af088401285b5074e0a24a8083d2912b03c403589312f924f0c1cd80250b6a0a2498d872101a24e0c3a0968504420ee401485af031e080cb63826d020503c694f806b926203c403588ed0b720bec01482db248e25644aa8d83125a1dc61cc97e28b7b1cc42de406b81e224c403597f08b7b03142488631057e1dc2035c06b118108a6188825280d701ac1149247122108a60358895041e14dc1f183e7045234bc42f9247120623941a1814f0a0201b40b7877910825d944858129121e5df447f4229a48e23ca035c8952fde16e42d389550cf22564035885f125101ae94d89290e52083c1f183e71a5e01ac036892312922482035c3e307ca343473e8e7b1c7608a41eb8935127a11cc236806a81e324c4bf885bd01e103d60a683af26ca50da078c89504125fbc2dc85a70b6a16bc49a89590ae60314078885f125203d4bca848f273e212446b8e011181235e1f283e702ee05d44a09377125903d64ac81910b72169c2da85af07ca0f9c1128747249a3a34bcd979907064ddc77e894081e322544ac8191004a005c05f85370b72169c2da83e10b5e0f9407892c711ae246cbf78935018a0824247939f10861db497580f4a58f225448d85b90b4e16d42d780e7057e03ac4a881292f2a1cb494d979b1c6a09949de893881e3246cbf78935018a256410485b90b4e16d42d792c7057e25440949795091e1cb407892eb80da2302963d7ef126a25642dc85a70b6a0f842d783e52882235ebca81290c5a118a464c8d726ee23222dec9312fe222542b081910b7a4b1c19197ef0b72169c2da85af126a2544bca849125d6217c49497992d865e6a975c5af0b6a169c2dc979512a2082429b891b057e4baa963c1910b7a158444a97ef258d4baec0185b90b4e16d42d7893512a25e6c48d80c525d64902963c7410b72169c2da85af07ca0f9c90c83cf03ce0e0c36b8535126a25444a097952f36124439b8177025a4b1a2dec0250b6a16f4b0e8dcd03d60e6c14492fa8b7b16e401485b50b7a217c16d8365300916f63a080250b6a0f941f385bd07a60e6c36b82892ff25f2c97d45bd8c7a0ee40f581ef2ff646ec39283110b79603e1f183e7029a053cc06c9811a5e279a44dc89b1a5e22aac03cfe305d64382446d6d511195fc649898072fe1602ec058a050e6e282ac05c7310e662802c04cd8313014a2610e839f2511601e2dc85a7248e19dca058029002e05041f083e712724ad44ac853f1281601613782c4afff5ffc5035803891e124c4e2580191e634bc48157ff8a7a27f2bfec73128715fee01285b50e2a1abc14482a8aff300a400f80250b6a16bc1628289031e094c97d81eb040207e490c831105454e2e318938aafef0b2c5d843658e820e6c1b28eeeafeb5fd42a1854913e95fd6485853b120d5fcebf9854b0a922762bf9c8ff0a8a242abf8c02507c2005c1f280bf08c154f609b953caf930f941f386ad2f915fbe32383e307ca037424557ed83e207a40e457eb8c76120aa05c18328155fa69ca978eafcf14244ef57e587c60f9c0a6814f2fc11bde06e86f6afc7464c96b57e192ee34bc4e857df82820732beed7292c9d5f6e5a282bb145d5f5e1c4967aafab44447eb82ed22595f367e190fd05e23d3abe3cd571de20ba47ce57c18dbe1b4c39257bb8cde12dabb9cbf71b062fa2963c20d0a7a4b1ababd75717294bbe2a4820d25dd5d0e2e7862c8c0318043018724ae775cec5eb54738a12053419b94728fa30e5c3e84d8785560a9c0f58d8705095ceeb189731801a4fcab90c40f247f1a4c91f57158b9e5392b7dc2ed226d5b9e55982bb195d5b4e15e8a82ad9f49c42df860705512b2e2818aca9eb35c8c09b8ac49d2f3d640758e96acfb14942b456598c02181c98d4acb959614245de564f958e2e6c5c88b39173e) (q (ReplayFast.packedGroup 6 0x223439a89690f024d543c8488d87ca0f84314845f0ace118c4ec8025002e0f9c49880bf12464f2c09f800d0dd24aaa245c9390c520f841f2892d0a7225548de873306e61a9c2b783ad034a0f8c1f3888d0f5a23ec4818d2f11e6235403588ef0c6a1e4441e848b1f7d23563998920911b14e44aa81a5041a223446a478b92a21e2c4a04961841a151c95e888d907e1e0c96f478b8f16223244bc49f2e4d22362dc85a70b6a16bcbca478bb01625540d2878b111a243c44b86310c6626dc4ae91bd0a7201ac4ad892186625da49674897912e24e2470c6850d0e5f8244bd80b0f16223444b848d121e1a9c2b783ad12aa069429c8581107a20fc3c8878312421eb410692de912f243c1d68955034a26dc8de895b0d0e350c49088fa911b1a9c2b783ad12aa0f8c1f283e7114e46f4455889b0d0e225c3c8883d111a1234be788a2912f18c431988a32fde225a3c5c1790d4e15bc1d68955034a085c2498077107a1e2c34293db11c11e2e0d28077107a15bc4aa83e307ce1e2c4e88d2f12ee1a1c470c7910c6218cc7aa89b68f17069403b883d0ade14e43c58f6111c21a1c3c886310c6626e4bf7896091c33e6ca9b478b834a01dc424883d042e0f8c1f38f4d1f361e4434184f3028e1e2c06180c511c13e6e318863311c3256cbf788e09e9b069403b883d042e1a1c3c886310c663d3403583310df93d361f183e507ce5f3c4ae49678c6218d44b34efd804a005c9a79385017d3a7e09695c29d1b56e4b0b4cbf84265a9a56ed2891261235639988d4941f0c8c0864a0b8e825a12448c207041e2242488c3e307ce1a144884a05873210ba500c393067a20ca442c3e507ce1e44a5d86a3110910e621c947093f7053caee49ed81a234da4f5c2af254d277e1a3970093930f8c1f386850d0e60324c4c5710ade27923dbc0c501861eda464c3e507ce23224bac7430cb9256e1f183e712ea34bc4dc489b87c60f9c44d493d87c60f9c0a7814d127924d639981a507c60f9c34d95bb12231a1c49e48e187c60f9c4ad8d2f12c11eb61f183e70d0a1a1cc0047a58c6a53b2380d5e9107d19460d28701284e122e10988bc834b069477e88e1034b13d41f183e7091613b40f481a50f4a1c2c2c888db0ca228122c3c6312225122e2dc85a70b6a16bc3d688d313da141c4e841a58916161c74f81a48917161c0d2848b014a14dc27a893512221554749856113f624c450789df02ee082c980839526d124d62c38f9b0349161e49a85630b0d25a648593a1134124d627a83e30f4a1c6c385848b004a0f8400b845d0856197465f8085017d237e7c2947d20c5069674681a515ba24c20d2cfd9034a27c446f856113cd069648185b50b5e169c2dc88d30422122c05285370e5e069248dd0fd097a4462470c50521b5237e2be85b90b4e16d42d78e9f13d62742445c3ab076201ac4b2488593ea4ddc4d047b793825fbc4b2448b89161eb67cd8f4c8917434c2458587123624422c3c5870ca224d446d46518a0e43722c3ca0513122382245c3e309ea1e9438d83e507ce13b40fc848b03e21c4c29a8885075e1a0c29b87ad0f6e194446f980b111628144fd89c9141e282c4b4856d0d4612343ca88450b0d222e10383e307ca122c1d78509066e27d44e08a01140e15bc0bb86310d465b643c880cb0fae222c4b248df87c60f9c27683e1225e10aa328c3e107c60f9446d88cf041a10ac23186150ca2237c897c5f51d324a6a328c48d0c6219423d6c5610f5a236c49a88e08f5b1eb486ed7e713b1436e28188e0a1a727442dc85a70b6a16bc469850713d93d8616082b91ec1432e89884bd22513f664e885b90b4e16d42d788d30a0a158c4f349118ac624427cdc50109f223427b0c06b12c13d56bf7895e9e9b238427d89de9d3f3a7c4ec8efdafce234274fc4f709f6236a746c5b90b4e16d42d789d113ce27ae28288d2938b27ac9e588aa93131414bf349358a06234248dc4f50f4a1c2c48d85631179246e283933111fd1ede27a87a50e160f8c1f387b709d923b631989c4911701ac0648958910b0f8c1f38d2f118a262428389768f5b141c282856114091d5613382591c7d19fe351872f0d8912a60fb8724894b1294132825f1ee912967c7825b1fe110c6035895e885f06041bc43d78ae215bc254422d85e63da200fc01f070608b42dc80290b4e16d42d783e5086210bca93839d073e157c2b382dd2f2a250449883d705c65a2429c8938885f16e42d3867f0052005c0a0842e886316e401485a7002e050c218867f1c7623fc46885b90b4e19fc0968f6888630f8400f83e508621b9c374845e8863005c0148143085f38ec49c43fda1ee0b8c865401f803e44dc1fe83e7225e0f848938029002e050c7a184c512710ff61f3912f07c2449c2dc85a70cfe159c89984c11271007e116801f085e0b9c17983fd29ee1fa4427843105e616e401485a7002e050c33f8f68886300a400b83e50d7a050c7b48f550dca46bc7b3442f803e08b42dc85a7004a16d42d783e505ce0bcc1fe94f70fca1ea4476891b07160e44be4806b1262250414395d12f2a14f48b6926320950ff61f08017219656147a643d787ca0f9c86e90db0a26434a00fc22d0052005c1f283d7003e0bcc0a08f5487af00a400b83e705e605047b0401f845a007c17985b90052169c00b85670cfe05047b4401fa816) (ReplayFast.packedGroup 6 0xf8c1f2849f13e226e448188d32a6622441cb97588f2b1314014801707c61e523e5c65106e6131428b846f08e216e42d38677051600a400b83e307ca0f9c2b493771342225c4c8846d0f2b04f47a943738a2e11bc23885b90b4e19dc14583e307ca0f9c8b0846d0f2a15a49bb89a113220dcca9987ca8f2b25543ca865107c616e42d3867707ce4584238846d08de145c32283e70052005c09e8f63007a15f44aa872907c645842368dfb0a6e0a2c2aa889b0d4621ec290882f10e61b0491e87e7101a125432690a89137241c09788c890f71ca40eb83e307ca05dc35188fb117a1eb448184831f6a18bca78479587c616e42d3867707ce4584238846d08de0a2c4aa83e5135624549bb89fd02ee24540eb83e307ca19144e689f12fde54cc242896b117603041d8820911c624f4a8e451788de19442dc85a70cee00a41f0801707ce145c260813d2569145e014801707ce45fc266813d1ec511be28b97e90a2e21eca0584710b72169c33b895507c20f8c1f283e71136222c4fa846108be14fcbb89791037a18548bf89e708de5f3c3ca489b8a2e21eca0584710b72169c33b895507c60f9c2a2916522fe11b444f87958f2a127c4de487b87c20f9423080bb2fd222ecbc78a07091e0dcc4e645178ac611c42dc85a70cee25540d283e307ca0f9c28b917d22c211b428784d32f9e1e5228bc55d0ac6194423885b90b4e19dc4aa84c50a2e22bc24f88aa8a2f158c29b83e107c60f942368dcf1ea606fc0e084630c2a2504237c46f03ae145c24f887b1222281c39992cb124521ee0eb81a507c60f9c39486c110f621cc42287910d0e2724247848d259e226c49893cb138a34bc4c246518ca2228c2ae85b90b4e19dc1f083e7229e194445183e507c64504457849f12aa158c455c8ab06e61e52455c95511561e564e6895b13821e5446748ab87c60f941f3890f2f9e22ac46289e6915f0f8c1f283e7137a158c48783732f9e27d445788c589265d4a451c65108e216e42d3867707c20f8c1f283e72816455c8a0914f0a2626f444fc3732f1d194623885b90b4e19dc328889f11460f841f39157229e144c483854b1901228e2dc85a70cee0a2c1f089ab133a14fc8ab489f8b72169c33b828b07c20f8c1f283e726ee4ffc8a089908ca316e42d3867707c20f9c8a785b90b4e19dc14583e107c60f941f391410ca215a49bb89911342225e48783730f97227c24989a48ca30f842dc85a70cee0f941f191410516255401480170aaa19143e5849f120e04f432888c88f970f842dc80290b4e16d42d78017120604f44698651825e3d3a322c3e307ca0f9c26997cf12b6273447d8807119d11c62dc85a70cee0f841f291470b72169c33b83e507ce19448b584c10c8a15742dc85a70cee0f9c1f2916b0982191432885630b72169c33b83e50ca20f9c8b584c10c8a13147ab81bf07c6456c6ef81a522de0f84231861503ae25541f183e507ce143c69797cf112e1ca43e589c913ea11c44e047cb92aa1ca43e588c512fa084c36092ed1f7d1f2e4aa872903ae0a2c3438795119e2324238c4710f961b023cac6870f29225e0d28a0711c6262c399887984260752328c5b90b4e19dc014801707ca0f9c8b584c5027a3d5a322c3e522e11376399858089170a1c93e444787c60f9c4cc8d2f12dd0e9638986f085bf083c0ea428b89160a2c44a828b12a2255446a88ff0b72169c245867706b6069401483e1002e0f8c1f38143071a235c9568d2f074a240c45e8135088e525c2aa89068517254435288d50516242cbf9838d0ca10a2e32284dd12a225541458a0d1b0625da145c95512a216e42d3848b0cee0d6c01480250b6a0f841f283e70a8a24b495a8a0d00d60b7c14590e120a20d7489c81bd08c11e5619b94dc89bb14dc4aa89510e521a941d681a5141a13743c589d912ee15b444b88a700d626dc4af86350f2a21142c2821315b5137629b855d09ba28344aa89510c8a21e4343892890f324b4035855d114621e44b186350c6626f41b989f8914715b439486a5075a0694ab64879925a01ac1f183e507ce21e4be7896711da257243cc179125a24c410e85370d4a0dcc43c8383276121e63a28729034a59ec362821710f221ec43288450faa5b942c09343064611bcb4288a2925b1a9410c97d6912f0e2419896888c8b25444aa8a0d30111376506895112aa069426e892d13ce27244fa89810827225c2098644925b25444aa8a0d09ba25a46c1897a89bb26244aa89510e521a941d681a50f1627644ea89d112ee229c0bc89b709ba1f7c3ca863512be01ac1c4892c89bb211441387d50b0a16049a181d308da1372453c1a52fde243c1b9895f114e277403b8633259528361f183e71a5e0694287801e92d326244a88955071a46f434287290d4a59ec3628217043221cc457806b2976243c4b186351379256639983492f0525462458958925b0cc441949239f7e084c4714921939a0dcc50648d5891623544ac48ef834a0f8c1f283e7238e2764aea97cf09062624317929891ab235449c48e1936e243c45348d587c20e3c2dc85a7091619dc1f380290322005c09e92ad06b60e9a245d7c9091522361a482112ce51e2e4aa83e307ce2382245c48b0f030f841f285611dfa1182245c9410f16255424589c90c521a9c2b7873d06b60eb41f083e508be118c29b8567014a)))) (q (q (ReplayFast.packedGroup 6 0x48ac4e142ad8e76085c3c0823305820ab498793190826263c1d589bb0a7a14ec47c94471395104e29b82c10ca90ab61c182ad12550d8e20989250f0226fc42e89ff0c6215cc119822f04625e04a5982a511621e9438d870d0e2a03040f981eb06d20e044bf899f075e21ec4d883d307062364501820f0e621c1c165903306c62ec243dc3af046608bc11882c10e72085482c90271fde0d7c17fc36105fa0bfc94c485d845e08c49154755924a08bc118922b0ea9212e281970890375e941d047cb8d060c823aac9250f025e0440d87550f4a22d424789c28eab08cc49294b30e2a08c411782a503e60e0438d83692f02095c00a92dd24361f2c15f889d11320b2c3aa8f988f9708cc45a89a313061f2c46e481b924a5e0412b8413045e08c400a89ff11620afc3d292dd24351f2e165806d1cb51e9620989250f021f2c3d288b08f97104c4928781092612444df47b79f323e9c1728ee88f5b4dcc98787a5891a22821e0d69510ba0f023cac79513e624242a089d68f2b1e54482853911f91e5629e854713a50e261c4892a8f1723a41c3892a855b08cc118837906f607cc38a82ac8b0f08542c3478181ba191c1564413924a52cc3869331124a52cc1178231054a07ac3868593124a5e04a59822f046248ac15281eb0e360da411981f30e2a0e04386862f236613d49a685550a1a1e0445c8899113a22b4452841311511e063c0878b11e223d448288fd0826244a3c5c78b133625b44c989a313520ebc344872b10951e2e49f8957124e24dc209c68908251e064e789ef132e24044f489e30d460e3c3958175041254f23b8c34929b51be6036816c8d971e0c3ec83be8d931ab437846b9846619de6ab8fb6875706341d54651842614142c446458d961be436445b98a1234aa2dac20d0a925d922d3c2cf0701145e2ee8271251d13761be83790c1e1fea245c181140a0dfc338870905b60d34ae3447384321234145c631051511bebd095ab2415111e27f89fa87cf18f466743e5a56e239470043e3898e12ec8a743e18a82152c2a38cfc832f065c84043ab846608c435c838086e72eeca8896d314950a6e0af81631ca10a2e39c924e834b1cec746406b8a8e4b7a014cd771ad9009638a86f0803f1cb42c2401792aa2304145801706920a6a00bc3e707ca0a2c9bb806b1182009410989550e660dcc0d2801711fe1eb41f094871f7d005e49c828b003e511c1b981a50b7200a42d3801707c60f9c33e814105b65cac71d428b80d62304012821312aa007c14581a5132a23dc1d597c9133a14e47df88410ef25a8c460801f12aa0c8c1a48adc80d7255401287331182007c14581a500d6265495e97c91082267441283ab25c20cdc678844687572304145814d029e111a035c955118201ac1a4846f127101ae1f383e526ee2554012873311820694035829b08de0eac4ea97e512be349c06180cb11c111be4aa80250e6623041b981a507c60f9c95e884110ca4b849de814700d25a0428784f30d061a7a14dc01f12620e6c507402591820dcc00f8955034a2764445980f2f9227d423788b3041e1edc012834305350096239806b05160dcc4d0801f004a16d4245890a88e70dcc23788b31182083cc0789551392276439a834910350a6e2b7829a88df0dcc00f88c1301e0a2c4d08955034a49fc485846f0e6a4f3a237c373003e5f244fa828b134249fc4858177118227640978207121e27042b7980f11160694035893112ca1d041cd822101960f44191940e88630cf4bd343e187c214e42a3890687c3242c2a089f4853704bc14d43738f02007e00f83e1122a10c41b985b90b4e19dc014801711c604f40978f5e87c3137400f8895140d007e4aa872909ba0f842b983730b72169c33b81a507c60f9400f851708de222c4e4898111b60cdcb72886122d2457c23988848a2f11bc1f183e72e5513760d2895506e610c428b854509ba21243f0884110ca0a2c2dc802907ca0f9c50089310c8a0b6c328896f26ee25f4a51877111e51946343832b2dc919162be83e307ce34bc21885b90b4e19dc0d28029002e143c0a08e3a8a2f10c41b9828b12aa06941f283e713564ddc4fe853909ba210443289350686238a00fc1a5003d11c626d81d925e90f86237843106e616e42d38677051625540d283e107ca0f9c8a6917322ee130426291791ebe11c43948517132227049bb84dd137a15a441f81bf10a6118c2d7c6150d81145e1f183e507ce5f3c287447187c60f941f389ab139a4ddcbe789fd093e27c2237c43106e616e42d3867700520f8400b83e7229a45cc26284c11ebe45e42b1813c88630a2c4aa83e507ce1e2c4ca89e126ee1ca44ea856f0d460eac21889b7114e11bc4ec443193c20f9c1f2828b132a4ddc4ea856f08de0eac4f083e707ca0a2c4ca937713aa1a8c2b789550e521e2c1b981a513b214ec26e883d10921f843c8863512be280403543ab87560ec4218437386e624e2237c89511fe0f9c1f2828b132a4ddc4ea81770a861a8c4aa87290f16069446897e5040e11bc4db847112be01ac1ca83491a4911c61d887a488df081cbf283e307ca5fbc242895f01820ec447743738b72169c33b895508e2194423785170a6e0dcc26287cb0aaa1e5423686450b5e1cc439489208b5f0a2c4aa83e307ca16bc4de89e5119254cc44889488b5f16e42d385b50b5e) (q (ReplayFast.packedGroup 6 0x542b397de85ff03d400e924705fd0d7e83e84c120e90bfe0a28705052a0ab41d88233045e08c4449894d125e030c31982b9042a1ce499090251fda36043eb835f06c21d4417f8791028e1f2c493438781a621521c2c01d0e7a03d43149215127d0c0607a8293a72a25120f2c2b5078d051607a801d248e08cc118801d1f7624ac1c2892e81eb23a40a2889301ea4e1400e414581ea49340a2892f052605dc2b782ad056a08240f28233045e051c180892706320c8c1df87df0f0e0be449b4301829a22fa0a2c14501ea007449f862906350a5600e823304623eec49541e5855a0ad406183b10ea21f5cbc9873512a505164978293003a03d439f830103ca05144fb86ad0aae1bc4102c5bb0b5219f20a2c233045e381415682b50412030c00e82311f760ec42dd80270e724c843eb82950f5e492c102875102e605d44cd8557250e0512102c2ad0c6608cc1178e050762051c19086830f2208141198231003a3eec1c341e5846608bc1808e05055a24bc15a82930412030c00e82311f760ec42b78177129a18cc39c93210fbe1f5c0f2814706421a0c3c886a7070f265c0a788c686030ab449782b50526082406180f5046608c400e8fbb076208bc209856f02ee0c044d1898314121a9c39a83310d0e5e4c3ef830503ca0bf47f6430182ee15bc28882ad056a08240618233046200747dd83b10b76009c319873926421f7c3eb81e50f5e21fc1c3865512da0c0417e8791218a145425b90c08cab0ab415a863326421f5c3d7887f24961f3c39c856f0186007439f83b10d4e481c3c882ff130e1a14b128978882703d400e8561127e007407a873f0b76009c9be859303ce05142869286870f158400e431b8e7e4e8a14ac2ad056a3602149c293052a0e1c4974295846608c400e8fbb05261e2c4c64293a49a03d2148d319244e0a62102c3610e0903d61028233046200747dd82ad045e0a4449588e9128a05d410684130e0a3fb41b0829505260b2c49380f5125e4f0c18d8655122d104e1198231003a3eec20940f58ada0ab41d88233045e1cec98c87df0fae079407a879085230ab41028291046608c400e8fbb125623a44a2800d02ea08342b6870711264f0c49782b7129a1e0639e93ee8e0f08cc118801d1f7624ac15683b101c20ad4b10892f0636249c43d88be840b08cc118801d1f760ab41d88023002a1c1c3a093c307a6224c05f8205117e24ac4748945018605d42b687812c420c6c493887bafee254a3c0c8e9004e08c400a90251d4a064c09e8f008e0f08cc118801d1f7624bc3c5902f1efa009c00a82eb027621ea1b4c543286d0c063eb87af0fbe0ec4061821510fe0c040f2401d803a08cc118878112ae1c1c1b4839506f2060447447078b7616a433c82ad045e08c4383487b855a08bc1188f0b1e060a3c77a4781803a24ba383d08520160a3c8204705855a08cc1178231205e41541478ff68d73075c6d7438998ea26c410988ca86f702ec4744369871224ba07ac6831c8900761568233004e08bc118801501ea007448b895704720da450288e90f020e5c096813b1de90da6156801d01ea245c11c8233045e24ac1b482cb1fed007600e837b124d007649382ad003a18cc07a83b1046608bc702891712ae22fc495893b0e561a942b889530d0a1e4c432834b2f41007600e93cb12990dee119822f04620dec1bc87132d2103d600e8221046608c418d83d30e120dec493895712a6360c495401d81ea007418d892681eb16a42dd86790466009c118801501ea5f1c09d8a0506d103d64ab85a90b7619e407a82ad0d720ae484246b98466009c11880150e0e22dc382889d0d72281409d40f590f622d415680c3046608c443d88dd1412083c6c189a3075628141bc89f7121a05cc2b78543072e03d243dc233004e00549d9813b2f8e1ae218dc233045e0d3418d83190e1607a41e847ad8472221a3d2c21d278100769268945055a08cc00e822f002a1e9448b895711261e043968217010e1eb443d8927047238ac1738e3e90f716ec11985a90b6e08bc2d88e0512765e640a7834b0d0a4b0a3d6c2ad046608bc7218239124e254c702943912751e96449891700da1e062dd85a90b6e16c4bcd47558aaa525a383c23304620e341cb889d140a223a32ac01d045e00547c38fed010e0974725441392560e2c474436992ae0e3449543638e1a4f42156c92506c60ab4bc087a50caa123c42e88b4855b2494156978111250ab63aa8925046608bc11894b3054a1c6c38a81f306d20e04156891f0e0e2472156c92506c60ab420994b30e360da4118822f054a07ac386922b0f02260c4b892190646230c4c396d5107a2014ae987ad0eaa16ec11980270b5208bc00a970f1ee619f40a095e28f5b5b5442088652b751e064928363055a52cc38d83690f020d4c117827500d2232ca3689b28f0308cca598715046208bc15281f3070207ac3869219064608cc3c08707134d1e0611996c3118e1c1e165800d20b1104ea59871b06d208c411782a503d61c343c089ad12e6486419188cd2d86271a156c363042e03842b689250f0208bc118873b055a1c1c16088850f5a4c6420994b3054a1c6c31780c106d221ec4b94885924a0ab438382c1046608c482c835d204d1c1e42e894c855b24941b182ad046608bc11894b324560a9438a91d7134519563c0822f0462) (ReplayFast.packedGroup 6 0x29405d8a5f091e0314a5b9371263a30845e782bb112a2e520fec3c307060e7c6008579183615d460f873b073a2fcc3538219060a2f8c29b87210e2e07f4387871d024e256c18e82c92aaa481c37687cf0c521f5c6108833078a0adc19c8bcf27fa2e524adc57918360c8c41987db0ef2111c56d49378aea14ec60f43c38aee0f0c49b895112ab309429d8c1c92a3151429c8c34926f24dc49fc5750af215dc6148c2f093e307a49bc9370a6e07bc0fb81c92a62379249bc3c30a6e07dca4f8575126e250449f8c1e928315d42bb8c2e927f15d429f8c3a927b15d460f49378af624dc29c853b197a123c55149378aee15ec1f8848f2b250fc654d854515550f0e29b81ef03ee0724a9881cb293e064438b870f0d7a1bcc22a862908b60f0c1f892911b790fc629b81ef03ee072438b870f03961bcc22d8191293e54c435e84550c520f0c1f8893f126e13044a09291127925062bb857b19ca32d249fc5771bae36e46f28513098230721f8c1f70a6e07bc0e587170e1e1bcc22d8455039254c42ba857707e2375c6dc8de50a26130467043f1832207dc29b949f03de0724a9886bd03961c5c38786f308aa18a422d83c3126e4a446de84c107e124dea9885538aea15e42878df4878714dc27a83c30afe0fc425d84c71b750fc638785750af6339c49b8491196d0f0e6eb8db91bca35542e3803f098e144c2a983f0860b1a2419282cb060a0f0a49ecddb0a2637d249cd5a11a8924de54e9495147124d628192bc9267034c9a984888d5312dc33386a90de124c61a196789257188431385be925300449394927891e1244673492580824aa2491c92315962ef42828ace92472b345e08507177124861d987450cdd247e1918d931749247691f8915acda50ba489c5070a0a3342476c8ed02aa13b2486c5cb2b61224e8fe9376911703a40b64205840a08cc0138015121a222c2fa889292231ab4b79490b892657621b4c17706d1224e4858892921f38141a9490b855a242c1028233004e0054486cf930282380a485c2b91299241e280868506865b9247dc55d030623ea482c5c90c59240e39b9322920306349ce48ff919e071a47ec0a10c220a1a47dc21b25d109de13b888c91f3036c01548f7842e59ea47ac0bb2c6923ce3748667278e3bba478c4912df923be073803316da5bba476c4eb285e1a2c16d43318e6a051419886872d6d2396a4d845326ed238e05980fc91c30124a6247a78f4e08fa018c0312a41177e2ef979c91bb13e43428539093e51e47df48db867a598ca5e4017802e5b3a46cc0172821235e00b8e088d63005c35848d5802e5ef20c5c0170315234e00b979691a3005c91448cf802e4f222f5c0170bd5233600b937a9197005cbb648c9802e5662463c0172895190e00b8642918b005cafb48c3802e57ba460c017293122fe00b9208917b005c93848bb802e517245cc017279922de00b92d4916b005c96048b3802e46e243ac01710e922c600b922082a7005c0a948af802e46a203cc01700f100ae00b802a8b7f005c2df48ad872a03249c9864491571414b5148a9802e0204a4e8100914f08cc1178f7705d63fea452c22f1dfd228e2aa887681eb03d423148a18a623332254c1f50951079610a81e480d70834035489f87065f1a44ec2591aed226e3918d688dfb086437e410b807e042a1c2c73507090d862dd83608b4f06142d348998e76585a44bcd051a05225631e8d3691230864549488f8aea315a445d62105592216b0a82ac83af075c698487b83ae36da41dc1d71a111f2e0eb8dea8f8f075c6b347bb83ae36623d9c1d71ae11e2e0eb8d528f13075c68c476b83ae37ba383c1d71ba91c160eb8de28d8f075c6f8465583ae37222d8c1d71bd10cce00b828d055a4b42057c333015d15961c786c688270e2c3e342c386860b0a1fdc32b015d0e161a483fa86c31a348e943018e661eea17fc32b0f110bf63978d2285f30e5cb17429586965df2149c72f200d0a461a1964484c71ccca3d41798c52599a0b3c20b05f105461978ca6828b1cd4bc640f588d2157422440c380523dbc7c282631c59008e149801d07060ab4119822f00463814493823901864c640a280f481870ab4119822f1c0a249c11c87d70f5e4bdcbd789328047008c06182ad046608bc4938239028b0b2c7f440c3804600741c182ad01ea4c643ed87c91276249c11c8151065a480a011c023003a0e0c06180f504324c643ef88450afa255c4958145003e0eac29d893e81eb08cc118892b140a24ba061c023055a16ec2d480c301ea255c49d892f0e5a1a943a28d931b560c8c45f89530cf224cc109814f0d0a032c8e187b304ba3e4a07ac57d0289030e1ad802307760e8c00e4023803a0e0c15685bb0466009c01185b7045e0e7c07a8565267224bc4a289330c6a032c1488239124e38140a289eb0a6e030a0a2c017046608bc70285bb0b5216dc2d89754818718a405d80c308c903d600e839f07060ab4117892f1126085419c83bf0fbe1dbc07a883b00d2486a07ac73d269e251424793151265030e2249287234d007617f8295028a03d400e82ad076208cc11785670c520e1418093bb0ade05e420988930186085c3838361014a19544998635091e4f540b3876b028e1ebc3e7832110fe481c17e89268cab0bfc9c8801c85ff0bfc209c0f501760d8607a801d004e))) (q (ReplayFast.packedGroup 6 0x7ac9d64c2980a203b4a0d4c27a68a58d2608c093017d301600e873d11961bba114c5e504512ef611b8d470cda0c5430085be9777006c4694bb583e607ac0e44bb1837606bc1014b89895a15a25c2c26f25752df60b087e324620002472c0950c2249e4472844896ef5edc24c4b6d8b92196c95d4b2b8bd216fa581c6d912dd2bc6a8785f52b891afe2e4801d0bd21d1432c86be820308840804add8e7a19ea555d58928091afe4b185be8a43045c01544d98d7e421226bc841107a209441784d709b21bfc0ec8520952b380c7c94a938ba6539250aca15026a04dc5084a15943e04b451c4a0fa4de53d2506c2f11f25282635889ce8c6b18d4a114a07915e13ca502c18b0a61280e36a896a93ff07b40ff810093fb1ac429649fb85e23f824fcc70b0e3619724fbc11b02b927d61788fd693e732341978c6c93e31afc8bd49ef8e3214ca4f5d00304b241ca4f4c00d055625d4ae249e783e646ea4f2c64d01d65b34b74849a93c3193c2cc89e093c717147b644a78b3a17e425385110891193e07580370c9e275a4f0c0eb0116545c4eb49dd915e13b24ecc6072e7d275e01b8d7487bf02cc01543db87b60f7c84749ad8d0e26b22bac6370ae927568368fab04b240024e9cfa720d209647ff42f585ea4272462c8c50cb921c6a7a88710ec1097e12f82651ee5274633682da939f183422449cd8d6214ca4e5cf8f1e260bac82e44b9a4464cb425c49c985e63c624e3cf6905d6437a4e2c9c505e20b8c78f49c59e5a0bac85c49c39faa065474e49c185e63c224dec9bd20fd26fe0809619024a23024ded03f22563ecc8048007226926ee0c2802a9373099ca3e49b7805e30424d9c58f0b1a07a4a5649b18a0615148c049ad84720cd459549abadaa483c03a49a9843625924d3c8d528511b0e28286c2934b4a8c3038462934709fc0c4939b055126862e880168b231cfc2b08590933f152c322499d80c20174101499b891a28924ccc1230ce634f20aac4ef02aa05024cbcf6b1ec613047a749958d5e0e6c37849938c762154243976093230374940498f8a121cccac691c128e526361d98311061e25fc04ec09d0405262e1a5869c931308740c083990389248644a820290eb172443a836683df07bc490498783de4aa2492c1ef1249177e0f785de930b07bc54a460183de18024c1c1ef2f7526060f797c092ff07bcaba497d83de3aa20f1c1ef03c525ee0f78b0292f307bcade497783de3a824b9c1ef2bc125c60f794008cdf07bc337496f83de5ea24b6c1ef1f9d25ae0f7960692d307bc8f4466d83de19b24b3c1ef28ad25960f79464917f07bc45f411d83de04724b1c1ef27690a8e0f782a28d5707bc355495f83de4a2a4aec1ef2349256e0f791cc928307bc902493d83de4682392c1ef0e49080e0f7820283ab04bc28381d48d97082c1c886cb02cd13de58484f7160922560f781a7236115ee326857a800b002c00280a88b3707bc11786cd0db2188c94585be8a9b15fc2a683ea886f166c21b484d869258ea3afc05b04e24d4238ec493176915e62d285f68aeb188432e443995c61ed45f541efa52207ba1e1c75f0a7907be1e181ef1c0d0f862e7843883df0f840f7925f10990f8644a85cb07c210a438e85750af2510c0ed8d9e87c3225438e83e10e1e341a1f0c8950e3a172c1f094431a990f8644a83e104ce172c38e94431af90f864a088950b960f8438e893d288624fc6cd4941912a172c38e94432522367a49ec8950b961c741e194431b2a108c6cf48958e3a07bc42688951ac2369c6da82f31a8a045c9488e07299e347cada8d11127a25040a18191127e371422b8e0d1be617140748d64928301246e2893f897a52d249ecd6104ce363249cc05b126f09bca104927822e550a44acdff07c31274a97953107c120ce1b583a68e3b1c74173929107863562390caf114291c7616481ef109a1c74390925f12711c860f7956510991c762ba85792522076c6d94717822e56d2387c5cb28851a9e2ed84148b5702ecae2457b84ce39f209dc043027515de18483548aa716ac9ac453d89aa47ea21cc6070dce18b21f0c5770af224e425c8dfe83df4a440f741fd8bda16fa0f7c1fd0b96510c0f785750af204fc0ed95b31a710f0e2ba857903b50e7e0968b78860b249c65b41fd83fa14dc38b870f0af215dc2bd86ed073e5e7c226802109660c146ff84c11b8907f60f783c303fa2df21e1c5750aee0f841e185390a7e2e221e1c5770aea0f845c2854517050e7e0f783051be637841e1839f0a8215d42bb857b16de151c66343c388da0f0c25d84c11ba6381c20b8dc4878737fc91c8dd2873f15d42bb857b16e214e45b7430583de2d242bb893d0a7a30720fec1ef0aea15dc0fe8b7716f107f62ba85772b1507de2368cb683df154c0fe84390a7e0c141e183830a6e1c5c387857503de07dc2bd81c7014a02ec5328c13187624fc1cf8c071bf230dc31486ed2a5e34d426484cd1bea108c6dd4553860a07f4a98893f0aea15e46148c3909f2154a21cc941060b07f41e185770a8a14e421c8305186a0e7c60244398af215dc613430583fa13dc39d853907860e0c2bb8c33067a10e20fec57703fa3072100c21909fa1a1446d41fd926e30942ba83c3183e0e0c29b82010af207bc0fb857b073a0e7c5f98c0f1836300435382190e760c145f181fd038e) (q (ReplayFast.packedGroup 6 0x24b460394a9044603c421492e32d8124b64c7825d110d08e60ac88d082a3054411c82af8e7a00349f742398472054412b83bb06ae24b4836873d04ae10a4b609357250508e627a94a92249054612b8151125a08e41dd835701e24a0ca5484f501e20eec12b84291f765b04157975f167e0cc656883018eea2f3a0a8d12502a208e41dd8ac3125a2f24966823707763eec1808fcf110e5802180c3bb1f765a241988f77128e0c045f14cef9cca099c7d54bc9a24a054411c83bb04ae2f24157975f17b2277c59f4bc9a24a08e41dd8ac31fb2095c1ab892d20da0f1c3ed87d710ca1ebc20e961b1d4209361d4906082a308e47f4815084734e5412b8239125a093412b92cd077644947fb83932ebd093610d89bb253e093211cd395125a095c1dd834f02a24494b44821b04720ed40c0929f017635f407f842913a924b61a2832d15a508e629b8fd9128e4a7c99980bb03e603fc11c8d7500d233ba11cc3bb04ae0abcbaf8bd9179e24b45e4415195c230e45f48151046e08e49668bd4a00f1cccbc38934a00725bc9f34ff787060e4c61d8c252af62ff429b936712a13fce35687249f773eec6114fef8e2a1bca7bed46f02d53a867be8fef17b630647508bee9fdf0e54bc68b409efb2f645f682391ef93fa6ba68c3a99df049c6774fd98e6a1cbc6204fcf95ce0e5455b4fcd87260e445aa4fc79cbe439401a85c3247a1fa442791db23ba40dc47e90e69f77302c5728b53058e31027cdc4f50a1252a45cd481b90360ea27ccc5c32ec6185a7becbd925ee305a13dc21304f53dde5a994eb1681257e6a3895e9eeb3814b368d2e9edb30ec5708c39183e1dd45a74915922a38127b1c4f52952076a7b0c53f185d3d66812907b1fda41dc2ff90789eab0b441a74f4d86fa09fc45c4d05881e1044682418b831614ba4f7c1f513dd3c069ca850e9dff02c405b8ed49dfb12d41f24ed5876e054c0158203023e0c82754cff3213e40ac84c85ff21253a9639692f09d4308e497b4e8d919250f273ec74506aa5a1272dc9771daa16fa19cc33f06720d045864e45915e50a476a868b1255096e7c68fef04b641a2721c3b504052dde5bb909c92e7408c8348feb20ce17fc83246bb92e619b408b86ba9c7f168496c4529889214a42344e3b8b8e0974b554e2b88da1264bd893a89c333dd47e385ff1f992dde7f8909116ee425a706c5092acd2ddeac1846d16ed382611092e28bff17fc047846d2a2a560a703c05104ba506a701c3b70b7e1a44336934a9abb11b46ae97b109312cce5998b089c03176434a4dff8c3e18944588d58998317fc6604dfba43e0d4a6fcc31d1bd21c2c38d91a29beb1714859407981f201e26f9c42308c127d64fa8f5e999f09c40989403084e1724102800d054e339c2f695730c0609fc1ce86eb199e547c4504df192e2566a6f7c39b2ae52df60768b7c9bd755cc9cb839b2b8937a6348831c9bcb23f42304847808249cc4234de383f218741554da7884250bc28b497f877225fc008801900425eb446c4847908e369a6f0c55526c5377e2aa95569bb70a041b58dd78d220c82621c21d2c392ba6574834318852ba65748af29bab184c2df4db59b6a09d2501c5c91b7e4aec370973b0766280a6e9d42f03b5280e5018dbe9b9f582ca6f94b09b9317246d54a0394064a926e2c96b242d26ee03d936e923b0d5411083b30cb2196ca2985c908ba116c3148575074e19e42f492e3123a10a4a0e925d1ae2256c1868380923b21dc05c8355123a076c09f8dc500f626ec11989c69b8b484c2154dbd90ce0d626ddd1f30e7a0ea2698c7310d3d01e607b893d00f12d9e2e38b671fc91ace1c086b31a6119e62e5896f0cf136e66838f6a9b6f0cac55d4db58bba25b263ac29f04e90b5616a802a92830ed4392894118e936ce38f81fb09e1344eacd8d129b5f169c4604dab8c0218b2468c0b111a12ba61958ae89b4f0104b6289249b3f173cab94d9b8c56188c3484d9992de50fa4ddc221076603dc46480b3017626ec10145a98b6e16a43164279825a09e26cac44110a916e610985b89b1b08cc01548fba7f2472235dc8fb0d7526ee4dd83a69b0325bc33e85a10d2935f64ce824c9aef49744ce4d758436071a6b8c71306de0c826b6c95f12d935a6a7c82da9a331b5c68c4d67ad0e12c26b0c61f0e7a189436a8d598d221c926abc71306de0c726aac05d04a52eee00c8bba9aa715a422f4d4d879226322f2c28d055a0ee439282ab0d22179412945b581da51ca057c5b5015e2102476d1fd11d9327626689968c07180c63ac6b30b7d2eee0078bba8d1f4e6434785be938f271c7f048f795b6324427f8c9489ef13dc28284fb19391bfe10b88f70dfe52fa634cc6918ea32a26a2c4af0a1d350e05e804a94ef2a8c5508a771b0629ea69ecca525410fc61f885390a762a8a69cc213143534d69b683811a631adc2df4d279522123454e400181ce0002691c5252aad347e08e92869a331b8c3924d11acfa118a684d121099a43f2683c4cb0992455a348c6910d1a16fa682c6b10a67062c299460d8c1a1c92681c5072dc933f6101939902b933c605c802a99cf0a141534ce58c0e16fa670c507026a05b2668c0eb01da3862667c28d055a0ee437086230c5619bc2df4ca7ae463d6456d4c818daa1b843924c75866e2c22636c09901bd315e47e8462986b) (ReplayFast.packedGroup 6 0x411a5d1cf851e120bac8294b89a1123e3c5bbc94328f92cd60ed906c9667096480f4af9a9de2be24eac9d511912be657c8baa964727d488849eb93d63eba57cca4b056a2e8a294c52908c517c633485f084f3081c13c49d3863a597c0a949a993a626a218ccde9045e0c62566c4c3193a453a561c2651ca127f673182671f4d277e20e8c6a93a72ccc1a2834b195126a65d68bc106922b324c7cfa7296a43ca4c6c72916692336b2f88cc92ff0d0c64c4975867a0cec591495d8cde13ba4abc68b09d5254e7d594b521ed251657c8c6892773e7c83082671cbd247608f8202922f0444438481985c6435a322cf211e863ecc17590c2828b19bc4fe40f1915e13ba065c8b51ba9008e0658d93117217d40118145171a2b1c5cf88190196364c5c88211122e03c42f48645001a522a3e2d4b520c505160118ac7173e20640658d93172208440a6814529d621ac430877b0f8a05ac174968a91735b44572833b181522de312873d116e22c49cc40f18196364c01188b901e24b3494f891d04825f7248ec8b9253e03c40658d93004643d42fa964e919343dca3e8faa9173032c6c980230bea2e445638ba1173e22e49ca8b390eea2e5245cc5f500462b1c5cf88190196364c5c8834904223f645d085e91736593c10d80bb25c603fc5ca8069085210840bd918f20021e9c88048a995c230e41a48c068d1f1a3c392489d846e351c02d8d768197032c44e8221137609bc11093cb019608bc9a88229262218f4068898d12fd2276065826f06b119161db873d1bfe1972065c5f5259a0c8c0118b8b158e0ec41aa86450e7a0d643148b9f2796491c8df881907362ce45c98b8f040e04b40ba85730196503c0a78b970d263814b7a92230a3519160118ac706462e841ac8b9f0e8a4f2c40c869d0706218c429889d173652bc29b867b24ee19143518615173225d4a31800d115120660118f9a818f3f340638c0c872708441c9881891535594b2d8f18913b008cba3478180523e1471782611ee118e61db865b0c4224ac348866d064117c6333812487cf18f4b9a40298052227413382651c810dee11787130d22257212fc36f05b1096e4e9825f04b509264ce825082a333bc836402380464e142f7802304ae0544124941d0f02003431e86390c6e1c6c1bd8e092cda0ce41ac9125063a41b428c972a86f717bc0a88023049203fca0e87810c7218dc38d83b706f60c841108233137625c42df82d319e1092601183e7049218f4b29800d0d7a054432c8427084210a4a178f63205242b48448f8f0bfa47121f3c78100450926011825702a2020474c8249249204043c0871b0c6e18e4ba08321046617c446042498f020d641f34023849218f431c815104ae008ca0e88b906f622a411192e2917318f407f9653283a18e438d82572796088470489bb064208cc2f788b526820b4c05b83a69153092431e802301fe594ca0e925d001a1c540a882570c96038419c837b017659b41d4912506fe1964454835917fa2472454c423089e221684b9091205238ac84e437b8e36095c6ee4023804610a4a54402380f6092431e82572e82003438a870d0e3605441bd93cb2d0a088444280f72ca6008c1d39341263e07c4a16402380463bfa442c37b04920544040807b0c7a095cba086390c6e1c6c74c810106420334119802b0be30b4c1c4c5ef0b7d0dee0a883891d32056c7b1837b11910e26124863d04ae5d0438d81511bda0c8411985ef1169092612b838901fe494c12480ff0e8a4f2cb42921f110a219a124c5e90bde0e2407f80bb24ba44941bd82490846113c22c89cd0be251dc35dce871fbe099c85545f19eda301a124c8a92ed605441c4825701fe02cc05c912506f61aec2f485ef0176497449d9311049200ac6dd88b90be2117c4a2842b0a1e15a42568d2e928b10749508b8918d524ee45489f902a20e2412b80ff224a0dec35d83390bde02eca0e864b26a2006c1ac83a9230e0c74ad8892d2ebe24747e680c6923b3f1c73748a982a20e2412b80ff224a0dec35d85e90bde507432d8621177a263a35dc5e9283a095c6f6892b13f237721bdc92f12ae254c4a289df06f502de05880b7005517c693c978b2545129604196bc87130e2412b8151094a1d7c94f88672ed627e40689311045e109c1db80810d7603e446488a90406047c2f846bbac32118c93c83a91e9912961c4875f01a24c442ee822f04ae05442e4865b2cb22ef43488941270e3a64080898e8713095c0a88429084252a4a1781db094a27546de842929520544210942f03b612944ea92cd04ae0e249e586bb110b02ec48e46bb82a20edc32d842929521084a1781db094a0e249e585e90bde01a474c8575110a1c941908d710d760e9a442c68d0d225e64bcd979512ae24ec109872d231d0e2632d842929520544210942f03b6020403d85ef04ae192c070838901f203dc22a857501662ddc44286911da90e2632d842929520544210942f03b612942f485ef00d2095c74c8ded0aea24acbcc979b071224ec655918e931f0d646fc49479f9e2b5a45cd3f1194a34cc45c837c928712944ea492da32a41845068f0a923f0ea44d483a282a3247c0068151295e52a44ba8429128505460a8891f125a1d14ad69684925b2b5c5ef8c0b180e221c130898e923f095c73e8257123e054456b8bdf06ae302c12b85e91f0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10a4a178b892afe3a4c38e8579250e4f9c1f296cb2b4d379ea2c964a8fbb1f742244de1884210a41aa942f06b200b42148e930af237760ed93e7215d374e90b87410d9a25aa50ec0d30201154e08080cd24923a6434984f30aa632a41178a1c8aa712b409184490aa638126dec00d26362f5a6ddc52509652cf609a8b3c9b734534a3e8fd69b27366c6ba4303ac960034181898919cd28365068f189afb559423046d388521b4a6bbc1172315293e0b68213149d35d6006898094db16cc53641e383c65b1c151423dacaa3bdc8098fd31dae45748248055051e08f209dc11902753566a1791849a6751f48a44a1d846638124cdca2713362872369c42708c61b4c0168d23afa236fa369c421005a1b4c2304cab9956297a369c5791b7e4a94369855b0dbe17644b595e703b6346a689c6e52a05341e9928e5a99e70edc6ac4ce1abce076a47bc50f239e379c69748d3801a234cb2544f789ee23da664d1f125762752660c4692b9203346f044f789ee595415e8cc12e5a2cc2660c4fb19e523de66e88f7057a5952623cc472e0532ae60f8493184132a646081008ceb1c6c38a86750c8532768ef928c98af295c2498be89793118c69184689777378423445798b5a15e25dbc4f51ba52e1e260917c96e737f48584a6d8b4a18b2524c2b3057e29b2478cb73147a123c5c3471d94922edc52488f10e392eb632184888acb081c097854b0ac924568e495d712292e26009929496ef17ec7cc4b6d983e297c2478c0e934326444d041d5840e07522cdc62b0b3510c627c84309157084c45540179322005a4adc21112b5255e103895696270d0c67048e3819a238a46cd4b311b1217642e85ea95f300e49fb48b3932222ca12fc67104bd2706106922e934709bc5b6499581aa268a49ac741132924ae3998934914f26f449548a5914e22924dec02304092646bc0820492bf08dc4af4881806a22022b5c39d0ad5256e27c94da82130ebc0844957829e478a426c73125fd122e1cc848a8bcb5c84a17437b8a022132143c38d284909f634996f4834b0a041ac907280b70aec0d2402d80b6008c21384210bd210a401686590cb624a4102892b0aea0d641d98e9312de09f41bd82870ebe44945e4888f175a2ccca3e437b876619b44b78421085217241028de31776396c043804306f509f613e8023040a17a4016892b0cb2196c2e4842900b615d41ac83b30cda25bc0f78e9312521144bcf8a092bfa1a3c94b837b83b6271a13ec023040a17a401686590b92108402d9281132207e43af863906a902266008b950576297a02dc023084e1084214802d0cb2196c49482050112010413e80e508aa021c7228dcd23ea15d402d8bbb0ff62bc40ed888e8113008c21384210bd210a401686590b92196c494820501120ecc749921903ce07a40f59281125615d40f789770cda37e428b91bb050e0dec0ed8bc916ee2eb21bdc45114122282044c023084e17a4214802d0cb2196c10280890b2a47d40f481eb03da05e449585750cda4a5c6fc8517174a0ea48dd8af1067102260118427084217a4214802d0cb2172432d8929040a24ac2ba837b0bca0a1c5788e03174a02222f2c3b9177619bc4b7866d010e010c4e3895703b50dee32d85c90cb2008c10285e9125626f449484512f3e28241bd85e515e2380c5d281db1afe4e622f2c3b917761794337930286f7008c21384290cb2172432d8d1b0cde256cafe949b0d1a0dec94b8ce7174a2be24dec023084210a41029281132207e40ff8af11cb625bc0ddc1db215d06be0dd81af124926968259163203645d42ff916c911f4244814909d212e17fc7f840899f0a3a9c831906520d2408c83380891981211e1798f36867341844e08f84805b00b439e84272ed6008c494833901ca09f4a2443398e7a19748df846308d2156caf8405781be080a016c427084210a44fc976b004608140168041010e006402c805700b650a407291bb272a09f49d9833928c2076c5fe89bc8673532c47e89650376117a13ec041010e00640528d13108d00b62138421085227e4325802d04fa0ce444787451d264ec432e81e9001a13c4654488f8046192ca87828106b23e1483890631626408a19cc27d005a108421489f92ed6223ca35922b25f6145c0f9942f06fe076c140835917fa43aa140c3392e5109f62138c57005a109c21084290bde17a44fc976b0046223c31e946b23e626445dd8087002209f42d9828905023d54294837c850322e41408517237627540fc8c9c850322e4a1782d103b6464c06390ea84fb08144d2402d884e108421489f90046192c140802d0ebe09f43a28e930cba00345c48355285e32a60ed8f8f211242b48148b138b8e2c4ca7b4b89a4322e240f48c9d89e2076a13ed50f06b20e8c1d488b920463e14753907120c60d6c0c8803f04f900b61408427084210a42f789f92ed6008c447863d28d648ac5dd835907460ea4b0988b92572145c04385a7032256c4168942f005a076c943903d21ee447476183e527ed0a062138c57084e1084a35899107460ea4140827f01e931ae2638db898d345546838f4e9793411c8a2900f227a17fc8a44af9a0da332457c49a5934a16fa5d6cf7f1c323f4a5d5cf891f163dbc7c685ff1ef12ba65d591528197008c10280ca9287250c4ea8ae9203a2eaca3e949097573ef48079149000e) (q (ReplayFast.packedGroup 6 0x1b410785bc96f70fdc05c804a966b4acc2784b339a7a59b2567c631196d2b2610896a08f4f04e489281510272449473287a70046290488680ed20d91e9e09c87a7159e2b1a3d3c1390f4e0dc45648b9c8f4f04e43d38acfa24a2b223d3cb9f1736084c28491f127d2563c95d85db2002440456787b52bb21e9a567cb9b1dee124cbe28a40959347c495d96ba827704ec567832b159104ee1a1813a963314145ca4afd9ca209a47c74af9933a4d42561cac31c6d04e609c833f06822b92566c0d12ec12aceb7d8fe0952f046c16e4a49a32a418250ed49b23fa33d211ec33f068208f24f5c6430905261e7828f8105d640d2494cc6b18d12496a2c8ccc92475f44972491da17e0bac79f48d39532287c2808aa08cef5b247e1451f923a147c557849119a5147e2468493152d06be02181b70356261a0d2c1a5035e13e42808ada835f2c3427d8c98834b327c5828507192105de246938a823b227c33b40f9984a30041ca8b4881ef1b643668cf281cb05dc28f407b891e2ffa02cc99b09262c62016c01d037a5efa002c005005a01042bc805901f224a45c480e511a608749f381a480b300b42bc93e7000a00b449180f7197210842148427008201a402c807b016602ec015893d023a0f944ee8adb184630845a48b9518360d2cba54059800a00b44918579084210a402089291712021c07288d3130e06bc02c95fb030612dc27681ba81ef07cc07b892492470ecc1dc83b717ae0d5c49149c380465cc45eb4185830a34d20dcc1b9035a080a4dfd57319023bba4cbc2e920a5250e685850e923b2acc680848f19ad046e08d891c92470edc5d28d7e8fc758c48dd950e8f534ad456689968ee71cfc33d46d38d5e25aa288d11f13f63da21f6cd9b0d9a003439243279e1a130478842f5a65a488a12dd5450cd2047e08f811b1c860b6211ec32715f904ee19f8329174d040617980cc81eb2be481140cd85d64152055cf87296a41d2002c427015600b412d80f524921ea43698101019a11a447e84291d261d7c50e8e990842001466184490a4a13b489282f5047904e65cf8343158d03d612d87a908523a4c00280f50272248c886914909ee3f4a09cc02d0f5202ac49480f5084255fc6f38005198604e479682651dd103d6016800504b61ea405589290842379cabf84290276330c28880f514822b1c1f6965b1d2d144609c8ee904b23be21f6c25b08520c0e7499124827755fc74984210a2e177449c8bb7242e271a09cc0f5142a0afc65340ab8272096c3698101019a2874bcf88a308a2096c924875f085203843d48421000a1b4c055913b1f72452480682590a220c0a055c7731d3a3f147ea8fd31ee600e426383ed0fca1fbc3a687690a7a02ac7e88191138604ec7744773807e53dca3e87ef04b21da475194f511fa3f9a09cc139005a096c2e492bb08523a4c3d48421000a1b4c8a4913b1f72403412c8303051a144614788fd20890c0eb8784d32ca904e6016825b0b924aec2148e930f52108400286d3027255fc1818fc51dd23dcc7e984cb0fc61f943a691fb09a626fa181c451060504e6016825b0b924aec2148b8912521ea421080050da65164bcf84510a2256d41818e9d1f8a3ba47b98fd31faa00e426589c30fc61f943f787eb0e9a1dcc3b4883923f602b42a7800b02710c0ea3e8259202a3a8c77c819506051ea6002802d0a9a428a12dc28104b51c766998fd289ef0994a3e425b8852250c38e8421000a1b4c01683591d8243cc8878fa7221a538ca3e87e504b611a43d4875f1b4e0a34a2c96112076377c27b4943805a00142e48359257643cc7d3825b28f91c76140800506b241a2002c427085200122a9c6e7021902063739714800b29242108005005a020450e8de68103292421080051d26154c369802d0e3a3a6492496851416040403d80810ebe23f465c870b25b6033446684f113d611440ed894293d73a6421085532d0a1c2c2788101019a1c24b0c8e93005a228446b81db16651c7601680051d261c742a98aad068233240ed854d1b4e27aa524c0051d26154c0168a491d325a1438584210af213c46ee4a498aa600b4abf8a0d0a9b15e49f34005800a00b42a6842128b22f5a2a6ca49000a034c74c932719fe154c59a4005850215345248553005a330c6648cc1000a292474c802d03b610846ac973a8a9b00140168a490aa61b4c2e48e99254a4aecac792b127e6275457684510d69001652480e10aa61b4c140906d20c63a9c01c854d20e248f43f287ef10261da48318ea700720384a7a800520461844aab8bc91982144483581db097a134c251454d9d4e00e47c285c729ee1fbc3f5876910721534a7a90228a9b555c228851120de15fc263854d0a9e1af40c8819904992de664e94f6966b0a0459a4a49805a58c42a9802d050215e49f39072941b28348394a398e823fca306c3832d1d1826304860c937f59545248cdc8b6f2dec51c849316f1154e1ac83b30da60d546f084211bd2586474c808104420404aef80cd0aa632a4a4b924d0e8e559445189cf089257c439285b30b6e0c34a8289be99531b4c210808107663a64b0c82212bbe154c08080cd249200b465c8429084e15e4661875f195211240ed93e7166604fc08b855d28660c82599cb332b5e37f677e89c696672ccc7f04de99bc2108401684271bce10841aa802d06b2) (ReplayFast.packedGroup 6 0x3b6633d8aea9dab3b542874b3196622a2276ad3ab06a53b3e02f80de9d93084c4a44ebb876e19b4a1d88549d471b3436c8dc49d432244b4e4d2b86a6250c4874c798d220b44b488eee923b247417982e71e3d29fe249848f18f1189e1098d2b0c4e0e343518a7e85eb34bc17a894299ef52c416b4aaf86660a92553ccf722592a7654e8aaf0a7e2a9a740d09f1db2039c740469b8e661a6a74bc563039939f609f951a9ceb03dc1ab4e6faede396e26197789c9f050408a81ca9c8b00d401e8e1a910300244404c6f98e231ba721c30929f5040617481011f053906242848301b65bc271fcf931a1351f48464057933a0c3c02b4cf7a1b20ba47af490f921e143a0e2c1f303d60712671c4bb210d324e65a8a9b1926161c6714c89854e22cc152871b0e2a0ccc08b948e98ef52d47c944a9ab0e05040a9811706410dde185830d06ee12a41014b31891a124c540499b8922322247cc99b162e124459840d781ae23e2638cd0928fa44a2012c70d00490e9638583a4946f123451b468998e231dc3448cf69c6f291c2774aef95de44b2715c1b70356080a70ec2f31e9d38662878e051a7a34ba051c0a3115d38264b592a49c0722c43784de9a86201fc338946086ef080c1bb8a969bcf054c1904de185b20472637cfe318de3f0a6eed2a50bb610aa1f1c3e31bb92e1e8e595fc87c70f8c5c391548e271c2c3894ddfa392076a6eed18122ae12f48bf4da7830614ba389c7130e361a3a69ecd3d2bad36760e6927b2ae135767f0947d22a934f6a9292229a130b9c67ad47d219d31be2608fdc834712c40d18c2898cf0b640d18984989700e474e4aeba26e437c1738fe0947723c451d849116e1291e389871b0e3e1a3a08fc11f05b5290e89696371fad28fe5758c4a8c2f34f430b4285850a0ca41a18bec8a6b1ac429a49e783824aca4efc3b30772543c6bf49ad935a0c9619e832518dd26b6633832b193125ce00c957c92c7517caf985be92bf418472f80e71d751e9e73680e71d91027604c809c8e03004cb37418988d2257c231413b8bea1c042f4813b0f4e0f5432c8743272a18a4453824d083a0ea40c44917801a19723d3c5f50f4e1c063808280919b17ac8f347a782761d0c014865d001a237a3c0c8b50cb91c061ea813a8c4f1cb4380801e8bff2d3c517848f168d0a16569832b15c908ae73a80e71d9d04ee2fa824d045604ec8e8850e845708ac313862119ea008c10286590cb617d42f487a7114e10740c48383050a48ac70185ff195223343c089de919b008c2ff8ca90c4e188432c82050cb648ac70188a70c520ecc90c81e912ee29045358a6914ca295c52a8a610e5a26b22ffc4550f0217fc4b98a4128fa2332142c22b0cb2196c2fa85e90f4e189c3108023040a0a146b188bb0d1e143a0c4c0231b9a279c0c4922b2a1e245a0c4c28512c607cc0c491bb2899279e6e6802308aa279c915950f12e5279e142945313ce258a4efca471122291c52894eb1485233687980ed1cc11fce3f9857a8c6b28fca0f8a348bab342479b459f942629a453287b514ad08ae1158023195229a45098a6508d214dc70686850d0e29848e88a56845708ac67a80230bea093420e878113f217542cf873d07062e6c5208b9f1722593c10b94eb017a02d44668b8c8bab17d41268781083a08ac67a89df1722167c39e96408b3f008c32e91bf23e600345c9863520d211b4832422b8bea08ac12643d9805652c4287422b8e8a197490c81eb237600348318e491fd600d411590710b860f6401182050bde107432e906920ca22d491e85d50cbe1f943a6859f2b0617f483388fd204535661ba87249a7b47541f74d35891e2e4a31acb9f17162e6c5208635172534ce35783a0944b08245124d01842e0834508423d90c21a5a09dc23d027518d639986348bff3e8c7bd8fa71ee217fc7d24917a0c635fc7248feb20d23a9c81183d90cde19b401a805124da41ac48b905299eb13d42fa824c9237246c88f495da56216fc46a895c985319bc25849dfa1d23ff472f906121ca30a4876426b84ca09ac71a495f887a15a2491d0f328fa3e9a3f1d0e528fa3e7a126c923049a1e9c4af8d22849b248c3d38d230b2a07b43d3859503d6248c215874323ea17a46e8865900460f5414097d108a2229c42a866f049a277c3f1418f8036063a491c7a712463a4c20c8cf5193a00a45c88b9f2e7617342fb97d11c7e0cf48394cf58f4e3a4c32587430cba3744140800d20e241a4832845908963a9c9368d5d20cd292673181611e5909363d383d5049a1e9c1ea80c692471e9cbe8977f07aa0ea43d3842b12460f541408cf5149258c467fd23717ad33d63a1865d176f0034839492387aa0a042ed97d10b9617dc3a185950cba47cc49181e9001a59b4a728ded20da418c8358feb097a5d5a14dd26b176e0a6a66ec73f0dd616324afc4571ba109264af824899af046c16d4ab39566447a669c39b171d332690083a69983530c5284afda32a4212561cf711f4614f47d4429ba0da0a6c789415182a22b0c0a8826b15f932e6570948915c50f7e24480db26a109a67c68e4f04d241a2061c0b907bd00a6061878100525bda654d26d2cc241a2653c96b0b7d32762e692ba992317746ce45df8e4a177c34a418f8032063c4ce4c6b8f0a00aa5dbc16502c638725d3d34b25052e26b36842a8b7b))) (q (ReplayFast.packedGroup 6 0x115c228825700ae24b6892969f124a121cae249258f4a1c72480cf9b2b0a462a478cf9b00fe462a07cd78901f202aa449c349209910362068f6c91070f3caac83cc8f4b565c37cd71b14ca124460946f197b629ac15c8c3e8d530d2c37c40a383e207e40514025804a59da2b5c8f11476124c4788a371475155e1558ce703e63bba182c4930609103ebba8a6d002d065e214827480af065c92680570aae0d540cb83b3040a15ac22e87a50e02143c34988830c5600943a08a390de21aa4458840f1a5d1e962b580570aae0d540cb8205017a087428786930f4a496c25447a58a1e02f422e81c90302233c9c3841124b6224a2b5c0570aae0d540cb83b3040a15ac287813f0d261e94441862b004a1d0451c86f11162103c4a1811c9107015c6df47a580ae155c1aa850f0d26065c1d98dbf0c56563c4c0462787162e3a2b5c0570aae0d540cb83b3043a143c0ad86930ad607348cd87a52b0e24f4aa186272c8e3332313d29d14da1d04354456b8ace36fa2abc197085f49d416ec13f1f35065e02b83592c622bf202bc057249a065a13fcbe3184a308c17f8b48832f108c0cb41b7919e072a0cbc0570a1a08140cb8353036e1584311862b004a1cfc67985ed116106de02b850d032e0d4c1028a6d04fe04fc7ed821f0ac64cc438582dd008a550425491930482571412b81b685bb29b412b919f1b3a49ec19082412b8a2ff463780aa84ff081402b850d032e0d4c536827f05ba047425a87a9083f5e24063825701550b7602b850d032e0d4c2c5811d1ef2241213fc21f0ac64cc474b97ed03921c2c05e817d0302233c16e82470641065e0cb8561269a009439f8557269e07b4614813f0f525e24496419794da3e6c09f821f0ac6065c02281ab9aee05020cbcd9d2315015e2118197027e06ac923819704fe06cc05a81a7008a015c0d5827f032e06cc05a80450ace009420f856b270d107e93e918b1a02515444180d928b509fe0d592470356159c8cd8025032e09fc1a9841f1a6e379220fd45b04ae571471f427f8ace467c1d2918b1a025974a2a8de9120209fc49241ab832e06ac09f426198822fbc3da8c3a80af08141a983b702a609842879541298a1a4c02b890e84c30d4c1209541121d06ae0cb8261016a01140d58205083e143ca6288af083a335a20fc1b3034e011427a83532a8253147dd426184c20d8e303890484c329b40cb8d590a1e09841b1919b233e11843d28ccd253a1024be1848886c729b40cb81ab04c20d3403f821d1ab2143c228855d253a10bc1d9807d083e09b44bd97cf06c6037a217caef28a2095c638855d08a214dc217832314da13d430a82050b92107413789eb1756147c6688a130c4e2992130c1ab0a1e1d241a983b704c13566ac3819699af13cc62bc70b25ad06de6388bfd1f0d06ae53681972316045c03f950d035606dc8c38aa788c2122e3028904836f065c8c58a6d00fe54340d59571022e06dc3a4850f04c31a4c6e441b790be122ca2993ae8357045c09f850f028206ac0db855d1f6e056c1018f992669065e211819707663e6c1a68261154e00943a08935130a0472553ca6d04c2065c7cd834d064613d45218a7f023a47f43d48c251846307c2e085b694ff0ecc10e81c903e60604523ca9702390bd659f82b916a1098628781971f360d341d9820505ea0984311862b0dbe291c6ba90a3023a47f49558adb0b6e04b478c4261869a0bd42288a6d04c10bd622e84510766159c0e2821d131229b49958cd7154e147c556959718ae360c52c8a7f17ed065e6ac8f9b06a60c8c27a819708aa047420e82f4832f07340cb97891fa204dc7b58f490a8e3f7a0cbc1cd032e3f426accf9b06a6143c34983b7040a3fa400695c51b263bcc1208749054e35646734fe984ae38fa7f3c2c314cd3f7e5a78391180d0bd617a850e9c2f03b40758e169fbb044c2794fd9a4ea04fa7ead19921f93f465a28b4f16a21bf45174fcf801a339cae24fcd8c0e413c9cb458794be303c6008c212e1a161a7e3c00d054e57127deca65186e0b04603416382c605947124d01ab8a2bf2364c2131a01155e39f85570d910a8615097609f770edc8c58aeb0a1e243c779869302b6015eb2380569f6f09048e84f9f8b5a1a349a54f9b9f363e267c48fb705de3bc27cdd0ef108f211c7d74f998a1e10244a14f8ba57600a2301c60306fd3e2617882ed1e910cd61a3833514e93e0e08d82d6845b44dc1168fe09f031f4c2754f7f890612143868efe93df06542db41458b5a27bc0a24f79876e0c343004f77b00e3daa758c30905a222ca6b6c0f921092dce5b990ae84bf097c1b68d6c9c83121cb368e40978b120c242805d262d294e52996e71789394e72980e91d613dce7af9173098645e254ec3f1153930d62c68c350b1d3dc61398004819b3c2c0668f869bfb24a46fe4f6f86a6243c9e9850e86df0c341b787249edb035c2444f69876a0b5a6cac02b01ae3652598cb3115153a861b88ea10f793d8e0f591b29eab02140024f4d8e7e4c227a1c3cb0e913c86019806e831f063c1284e4f9c9e0732492c41d12493c7e076919c880b165c20287569e233e4c7fa825d1ca93c1667983529dff07ac2c94e1381da03ac7094e1989f228821b1c2a506c60a9a449ce1906a909862b4811d11260b6212cc26104b238d277ec1e909e53be6281850711f1) (q (ReplayFast.packedGroup 6 0x137e0f78ccd00c6143402b841f07520e8c0c0856314da0d4c1c18615040a10742f989052ae618146d8945f1d6225044f584b52b8a1ea457b441fa92e1d1c3758dce83df07bc27086e1083e081403184df0be617b4458826f199a1854191835311361b7c857441f83de018c26f842b199a0d3402b8b310812449420f4b31a48e04fc3758d7c89bf138426f81ef00c608141a983b70a1e1a4c640841d04de3b54461489b840a0034ae28cf30c0e0a9a26fc1ef199a018c1a6924700ae0e6c287813f09be139454a8cf705b1139637583b3001a2cc449644dfa48e0ecc27284df113624b20f7c06303de33342f99573120a0d9c215825700ae3d0c6bb8dcf081236e2649cc9314d107be0f78ccd0e9217246ce44e1999a03e403141ef999a29b40318615040a0ecc1a680570a1e3d0c6e9841d0be624144618dab0c0a13844a084830f5207ba6e9c063199a29b412b820508a2107446184831b731e946dc4dcfaeea29b41d9834d0d2a37226cecccd2a0655cc31683671aed31e6844907f2156429463c84c12f093656311868e9b270034ae283b90e490c3e76a850f06a60c3c2794d8187a63bf42874d7d9bfa24b2649d40d18792bde57b8c929aef333403180f906a63de4b094d75aee630e2645c40913d52cc63d484e11901266e5988c8b0926266a6a3c3a31bc134e610b8d38999b17d40314b33840a00ac66680be93a33da44e8463994ae29a4509967514c907be31c868103dd2bde84d90b10a2642a24bbccab2145226e9558d750f51224e26090a88d7f4bec6aa82a680c7224c35f85cf00c60814661889b15ee39d248ec7a5123a3e3235fc0630d7e1c8c38687151c111afe4498063040a015c1ac83550dc21b541d986be92831fe46be489380c636fa35fcd9b0e49018e32c8063040a1afc33d47b19c9a03a475540638c52018a35fc5e911260d52158cb3f05622ce231ccbe3184630946c18bf280c700140314311abd629020f7cc2316da2d2460f9485184901ee03d8c0680c708142e485e90cb619641aa806312ee056c31c406386b20ecc1aa86590cb617a42e482050d7e0c4431088a70d2207bc3368941074e4e543d8842b00c63aec22883e303b6351a3d8c6bf040a19642e4865b0bd20d54310869112823c041d3431186aa196432d85e90b920c444a083a716664e543d846bf86aa0d6432c85e90b924ec40f4863906b24ec40f3924d0cb619646bb86bf16661ec26a3c4a5172925de2e482372d8e35dc6a385bf12ba10744bb4d77846e351c3038601062232426b6ca5f145e295c5358a69100e284a6acd6cb184135065c78ba1171a360c5cf4af78766374c6df404b827e012a55ed5db157927f657b8b0084d309a4135c26b13f9349e31e96f09a473a0c76d80e72145340654a8cd12e3133ae83f8f1305d24172672d06f20da15fc8344997a0c2265c7844063a392018a115c22b2111335e8558e8701ce3b72667ce811c2e394a65dd1ff04a931b614e8c6c96431a9c21540a3814613b2588cb111642124450f4aa199762a842488cea999b233c0924a7f85c643924f9cf9b2ae2462a449c3b714fd161e44989f283eb07d42c345b9868616e25e2d4551f3524a627a89288def1bdc5e24185804e06124adc34912b531be06d93e4985302d499b4a39876628e2305c39b1a810a8630582a08a4308cc2904c13846233924a6c205004625325dec7290d2d18e64de86389407333c5014bab8e163602577c5a51b9d29fe39e8dfe934308c46ed492184662ef244ac0451241161e0f388948357140c803405780ae03e400281ab08b637720d5c0f900ae00144d0845707ee06ac7498587224a57ac5208a65145e297c2a386ba8357268422b85d1004a03e42268057000a0934191861506ae58c469181ab0dbe466c84e88550f49268602b80f9000a37724c0c3590499150e61d8c2f0a862d3a496cadb18422d246118c1f05862f8a492ca5f18420ae45e745878766087457741aba24a3f440d595c5090e107e3d2917683573abc83f8199215503e60d5841f089a174407c80570c2a04fc01289811d265f442c7977514da18b4ab981e703d626849d288552b8a2dcc2c341ab883e116c07c81cd00ae57ec1fb820511c2050400d8117036e08740d5835323922eaa0d5c1ab0399107e20f80f900ae18544968701230e29fc749892494ff3e6c7c4822d06a624a4bc486df2fa235b2496c41f08aa03e402b95fb017a24b496b924724ea1c2c536834d14fe531403f81551757076c5754a7f80ae03e420f8455125a491c5368a7e925b57ec12b892c8dbf076cba786de883f015c5d5841f1d26260609f8925a24a08b220fcbab01f2015c4c0826f124a1634be8858f0e1a07ac15595c52a0e107a492c98106a6015c13780f908c2095c49286050bda172491f81da930303e4230860500ae2604be88904975703e423086051756491c4824bab81f2015cafd8257130209bc8928925ad3e2494a0195c48dbf1b7c5568ef906091b7e3de83711d4218c436f89131636140c58b4305ab4e0c146934aefa33625f40e64a3b8b9207f2206c40d1b2928deac3957c84c309845734981a24a2aca36fcb11196e26ac65d40f980ae03e47498457224a0ecc12b969f156608b4575800d069a045c4e8807f0dbe29b24bdcc0d2cca30fa07cc45704ae015c4bd977f0ac2031c73e80f892f7) (ReplayFast.packedGroup 6 0x2b82324cc772119186676290f9222a12f488d46178e1a3fba253c399143912567b8969f1ca2095c25290af0bba3e3c844803f0b8e534cab79217214a4174325802300c6044443790ad05ce1f943f387e90c2e41fc409880d109e17ec2fe925f0c32425c81490ab014213042538d9108d614ec24a909c84db09b400246138e4a0c344c24073806601ca301c6030dce184c006864713b22a52309c4870c0e5d8442a46038c0e264cab945a78b7e1b4cae744e78ace0732272c45700490f060f9812487572adc5a78b412cea2d4a147d7db167109fe39f85610c56380a119c99d0451068e5ff848d181106162b386f481e31ccc0d140cf817604fa033d361017604fc0c2806726c21724137802308ba116c012925d27e6514c2f68603019e0d349e18a6d1bc1033e070811d24461ea4335978520ea3fb47258e3b1f0d019e9b08185003a09bc05980b90176033c2f68067046608841a693c307a6483438588c104fe10ac90980f10246047213fc459159d08ce05d8353046609fc06386f50ab6328c116427f81c2546c335827e84671064a17823280cf507406780bb017202cc00e826f09ea108c20e806700560a3c110834d27860f4c385850f1a6615a41e0428f86a63dbc167890e84ff420c83a8fed1c96381c7c340cf817602e400e826f04464e149268d950206033c460835304fe1ad4aae8459164109fe06380e108465dec6c0423383b608b20d1c737187906169b08233030a0e6c9c283cb069a09bc01185f30bda34fc90f94cb18ce068c37586d708a6116413f842b1b3a484c14786d70c92346434784e707ca26d213fc6d70dd6143c13f828f8c26003454a427f8dae008c324868f055a229454a828f130d068e01183cb0736487c63394cb283a497492393850346188c22d864919020eac21584e704fd0eae92393850046143c2728a94834702cc9239385079624442f186ed139e22c421184190b4e1e544d2418584660d341108023034617242d495732eea4d8447189bb017202ec22e845b00560e9c43b818523fa09fe3d4892c83474d8411983cb069a088413780b3017202ec1d385ed1a7e26ec90686e308a611640d18e930856484c2b483ab1a164dda0d1c1a30ad234dc1d588c0834713d45b3921f0046228c28681a301c209fc33b8e85233a4062371c0bb10ee1b8c567d12504fe2cc4bbd8f648dc721dc27a8423078309fc3d48b3123fa3dda119c38304de0c8c01182330c2a4d8492e80bb08ba115422d83a9270a4c34371842b15d25d7485787bd03b60dc48518e0b07825d445674ae9801a19ac64083e51bfa1a4c27346e3a70a10746954233a6c259a49c291250465169e27a845908322cd40ed4233a83a59a405d826f0466169c57486e3138e42bc1a983a1001a0dba2d3d669283a08cc9c280bb017202cc137841d0b4e156c69545a7a83a019c92e95cd08be4fccbe288fd0bc61c241a983a11036169c6c64cf7980e4f7461b42338bda17cc05d826f089e116495995cd06a633dc1d083210e120b44119836b1ba92ba607095cd08be4fcc47e90af2ef62ba47138efb1dda381c7b3492f925e0adc4a64d9da24a45da6cac22326bd36068948e211dca38ec77a4ca389ea0d4c0ed8ca31c0935a62d085a51ad1244e4898cb69afb2d4c5a08ab7110e2d3a6bbd7752ae6180a6b8c6e10daa36524fbc0f913ed34e61c5839117e12fde5fb8b44923b58a448e4a97952e0c82335c0230cd534de2b4850f095a4dda68fd6891689273e11083cb12e2577c2f1845e89c7138c68f44d989b242ca34ac0232b8119ae0068c0118424fccb5845e39222273c37644e789ce178c33586949a67019c2798d0b895a00aa67bc35307420ea46b886ec84b30dac7c1416984b205a2675d75d08b22dca66ec73f0ddd33360118dbc98f3342c8e74bf7a9022d42598cb310a8e15145aa4baba58a30825c4c52708bd2d9e5b39234966330ec2a58b4e8c4f189c59c4af797561c92301c01d0c0528963768d330de9271660f96971801250646a84f28f6f27143db452d8a5a1b54b6b491d97e20e2c5a248ed86124a0a2a1d4770a8522464488d388bbf22442ef820f151104960fc812501ad226e1038a248ebf0c344b446df8ebe2e2226fca5714d21a1c26f8a128bbf224469c8b0889bf29947068a68883f2d3c61d838f17ed0fb6a6283e281f350bc476406380c609cc07c41efaa0607ba1afd07f05ce417213fc27f15b507be26f805681f33334031820501f2173ca8186e70db207bc137835f0cfa510c2d986671c0a38dc0f4953e86bf333407c95030db21b34102806303de10ac689858d06be173c33e86631b26199c2d9826f0dce185419183530dbe31e21afd5030d9a1b6437383b3069a491c1af86691606076c09f800d19d50d7e46185de83df03e466695030db21b9c68985cf040a07bc9a794970b2619f4a21813f06a6079c0f6866707da3bbc20f976f1dd60d7c72d87d385ce3c1a20fd785019907be07c8ccd2a061b3436c85cf040a143c33e94430b66198c33381ef06a60c3c77987d319e507be66680f90b9e143c33e86670cc6510ca8186d90dce0ecc581800d248e360409f8409123903e6666806303de107c07c84df99ba3a4cbbf83a8883f07bc6668063040a143402b841f06a6137c9a7873f0dd60e842c981e904de188c6cd9389147513860068d372b89)))) (q (q (ReplayFast.packedGroup 6 0x3f45a78149145e2d24282807710821de4149c14d065222aa0eec149051e07745a9428f945e03f44ec8b4e83bb0d2c0a48a2f00da03f45a7873316921414b2d93be829303f45a7802316a21cdc5a48505042602b40ee858910921f840a48b45044a2ce45a9807517ee4fcc11b82411af9089615e8345078d05265a4814916a507760118b51169e02b42468b47070e034c29c8baf169905263a0802316a203f45a780ad02922d2c6ec8b47091a077427f8b3883bb03f45a7802316a21cdc2828213091a16240b5c84110ca262a0a4c0fd169e008c5a887371d9103f60a480fd015a1d1c1d9900282932d140ee8b4b02922d4c10885010ee105260a48b3f02d62d145fb82b5114905ae0a4823f044a1d1c926816b243108fe59f8b3905620acc4c3416b81fa1d1c1d981dd015a0d3433d86d115ed03f60a4828f145e03f417a85f5056103f61478a2f041e07745a58b531692256c5a2816b01fa08fc5a8416b83ba2d2c5a48b53051e28bc10784fb029e0a4c5a6849f1f6a20a43be965b02d50a4e0ee8b4b16922d4c4ad875516890a3e147965b28250a3e0118b510446052459f8bf705660ecc3a3921916723d540334277800a09320a4c1dd169605245a2828f16a617d413b895b16910a3e1498a2f167201b40a48b45068a0a3c10881dd1696053c162816f0ef21f6c1e3873516a50b160ee8b4b09f62d22149c149168a07745a5802316a21ce48d58b39068a0af456487db10ca5e845a94149815a08943a38149145e034492682ab055248646a691ab06a905260948b5116a61cc40ee8b4b041e05220eecb53058a2d443a1850d292628bc10780ad076207744748e93236616345a281e903da14dc39a8349078e1f6c3ec886510a65f442aa837b16922d545a68683052613bc3928b430d8219bc4c186b70c2a0084380965717750dee7498b4506920dea1d8c50d08125cf47b18488858b0b145a0868703ba5ddc5a2834915921f6c432850d06f75f445aa8d0316910b160ee9777168a0d2456487df10161f6c40e850d2d5e5d3c8e483f9168e1274ae98a2f0d6a14dc5a485072bc9077628681dd1d2609de5a88b4517ee0b0415e8a2f23562ce20eec0231d2617d4147410992d20b1207ec32310b102b6386862f156e02b407e8b470ae62d4c1d88b510e622d242208b5504ee28bca49850d06f62d2c29b81090d0a1a8c24f8fb510462094418879303ba4bd213bc3b116a22d4c55b80ad01fa2d1c31780c50922135c5a5850d078a3a4c1fc8b4504ee11da26bcab716a60ec43a58b5088832d2455b80ad0ac20dea1d8cb49156e02b41bd8555169a158455b80ad06f614dc5a9863d167e0ec407e8b470ae618bc5aa87290d4611045a282252e6e2d2c342849f2aed11065aa8023145e083c1dd8349018e26321bdcb53156e02b4006870d292e16345a2850d12b62d2a084c555169903f628e8440815b2d4c5a7800d0a1202b45a8863b09ae2d1a056c509001a03f451780770926210c084876d015a4f5207ec213001a008c1bd8b5116a62ce4284834b0a2a1d845a380d308124cacb498b4d169214e407e47618e6e123497e884c8a2b2d2c22089db2bb111065a585710c5e11ac31d864716a22cfc1d88441169e1cdc3b08493145e034c55b837b16a62ce4342834b2f423834237886b10c20fe441387912d263ed428a8b4c8ec32d445a9868509fa04245178ab72daa0dec4208b3910ca0d2c6984441956e18ec5a88b4b001a2d4c398874b145e034c5a4895b168a34fc59c834b08de0fe422084848e97083c11f451d88120f1211fc731029325245a44109956e2d1c3238b3f0c762d442848d5a815b246400682170a3a490c01780c50e6615b431788eb11ce431ca11883d01161ebc402847700a62adc4d5806d168a02b43b087a10e96052411f8337021232fa11fcb39001a18bc5a0823f10be21fc59f49198a062d2228ec76d10865b5455b437b86f61472329c50516910dee0118b51001a12345a380d31a7e2d145a9850906920decabd8b4b08125a4c4da451d96a6003438689ab168a13fe4d2968489af008c517873326fe01b423dc5f5167111065a9843d169a11ec0068ab716920f145a5849f12b63ed45a28823292e20c429b8561139e2d521e2c70d0e36143448c40fd9eaa10f45a6842d0c762d4439b8ab7042614142c2883d105e4d745a188490fc2210c42b864701a623f423d800d0e2a1c34317871b0ca6185407e80b908a60f145aa86f307060e6c45c8d1e878b10f45a68441085a23a435189cf0a3a2d2c24e8a0681fb4d1407e837f04420e0c1e28b44870f2d3c1c3843d169a17fc5a88737092628bcbe28dd9156e0fe45a5821309fe161426b849f16910e1e5a78387145e27662498b510bff17fc55b49cf885a10f45a686a327b117fe01185ff169e273c01185ff0c762d3c51784f50bea2ce4036841d090610f45a68b5316921ccc1a585392cb6293a4e7c5f51672273c5a587032e9e2d4c59f87ad1681273e59c8023145e2d4c3999438936b2d3429c8b48934b0d3455b89938f6a2d024c3cb51114b008c51748a38e661cb46204855a6c21bb2371c00501fe36a40138221076625f40f986e3293e04fa3f3c00502051e563ca873717851e565df873117811bb600280fe8dc756940029210804f011402180fe802b005401381408da7171c87e468fae3e) (q (ReplayFast.packedGroup 6 0x10de045802f01d210dcb5a48a580a61942094c1290d51225e2268f5691273bc400284271e9e09cc78c84f71e6d223617184d490ff03a48fb4859aaae025423048518d4614ec752484383e607ac0e34833a94e23fa418c3a1074e0ecc6404829a39e24848e84825839a0212411c65319cd10de3f8874d00a611b421b84028fb307e418e8d548f3f22bc4a044d989b242c23cccfd522411e4e3c98ce321111e4e26084c7214907ee0df86f483db07b458a81fb014a51f468a41fb84ae001444b41ed83f61c440f6871f0846346c8d9925903b51e4622d80628efb25447b08c3a8e471c8c386871b0cb237223b8c0f909690b1604c82c486f306046f483788543120c15084848edb52d47d7476580ce0d621e8c74107a11d669e1835887a308841e8411f8cda047a3a5c03729e91cb64898b168e27081c1058ad68dff00dca7096cc8d7720cc7cd46b78a0a2582354c5f5028b196c32c85c9004608142f486290d5209dc0318427083250bc22b844d08b6229c6e881450d6d1aa613b86290bd2008c1a8865b0cb2172410280630d52109c20c862108ae113422d88a7028a19bc27586b783b657ac54e86bb14811aa6749835689d71c4c2754653af5a25cc64843518bea0edc1d9802306a20ecc1db8ba513bd194613391f689ab135435b90d089ab13547fd86531cba01447ce825d0066436432890cf0d5201c43ab87590e9a1e64ac190d5089a113c87196cd1d711aa63298e5d0d52436235bc4d51ff6194c72e80511f3a097486c8419219e171cb2486a981da417a329c651084e433a328c4d51ff63e74a7b87ef0f3e042c82f45a181da47da26ad05f09aa3ae430f85a11cb9135626a8e5d0c3f09c400244d5a0be3e7413384d521a2014c30f90e308b633d230fcf9d04ce17148fb80ed21b113567ce905f04ce106467a440589aa014c8fb840500e117fe3b391e08b433e741338cf50bfe168487180e71f3a099c000875b0eca275c22690d48bff168487180e71f3a099c05285ff219e01a4211845721be43840b290d901fe42ec2bf89a304de163452645ff9f3a171ca5a8d65025e064409f8f228b43039c7ce826700661714b77879d0ece02a400491f68b131d0439e96308a3b1d141ac41b1a10a27247c9414986aa020e6df85891b7e020c1d98745001a366400283bb0a3a087496b814915f206c40d48129292e44944e345898b921d141d9864b129a00343368f79165514760428dbf00460014191851d024e47fcac49351280a04247028cd114c229ac5348a13029e14043428729040e542228ecdbf000a008c80b971901da29ac5348a1302521f44a2740839b7e001428e860707661d140068d990b92020c094c0230846018a041c64b129a00346f181290e8a0ecc4ae81db01060a741848d4d15d5147600687851b7e04a400287450c96253401182a9054e07cc0f581f90452092c15185c90d62018c892845708b6108c35d8e15153914563a39331027d13fe2a28b9489c702ec37644d797361bfc5ca438f8d4a0e3c977447b811646bc9dc93a688ef28fc19e833b15e5110656d897512fd0f1eb6a85092f0d0f163858d0c8763387489443ab80a2097403943878d5e21421bdc4e304050dde8468893216103d68388ea701ea418a17ac8b920e508e600e8239233d0b1676982a10e490ad66b593b90c350ac6892911e823f0ddc08f428f8b4a16846a7423f8e7a172c366861f0cb22c0c653416b8a3a0ec20a4c1490052095c1aa8399047e05ac70292230d4108fe014814907964cc20a4c02904ae493496b93b30e161c242bc8cc3029208fc0fc81c50dc60d54190957128c25d8406e828e847f095c01483552766095c96b85790e16493410e8897047e259454b428f8f4a04220a4d24d27664b5c0a4821d03e60a3c0e4870d11ea04243d282b1081210740b442b188a6120a147d2d704ae1c2c00e8029008a12a41aa41498292493411fc02904ae0d540ad816b8a1e05a60ed84a482934ecc12b8579248e4b9410e8897040625940d38a46821305a490d40fd846e500a042c085156d02b642487e1140102165a980fd169e04245a88085145e124c4c980fd169e05240848b51010a28bc24996d510921f844468b450a120ad2042c14900b603f45a788e9010a05ac5a980ad044226941e696850f6a1c2c5a0936111c657b474680b9063a4c4c01540ad82d62d4c0a4810901fa2d3c0568b4513562fdc9f9823704820eaa0a4c10916a203f45a7805b16aa1cb41098b3902922d1411287df108a08fc0b58651169108fe07e8b4f02122ce40a48b45068a194c7e841e58442077606887e6829305245a9416b82122d4402d80fd169e02b4246816a829304245a8805b01fa2d3c10980ad0a12052459f823f1ab618cc3b08a2f236a05ae5a3838701a62ebca3b4149800a2ce407e8b4f0a1205ac0848b5101fa2d3c03b921f145d04265a980fd0bfe008c517847b01fa2d3c02d8b550e5a1424109858910821de4b2d86a880b703f45a78b490a0a0524517828f03ba2d1402d8b3902120cec7e8405b868a016a084cb5302920a3c07e8b4f169214140ee8b45113221243f0884110ca1cec51780ad11d20d244ac81e516962cfc1dc82b10c3e189445b8713048a0422158c73d23e507760ee8b390bea077459c8149145e03f45a78b490a0a2d441588b41056b217c6ad8b3e8563) (ReplayFast.packedGroup 6 0x571221bd111221610dc8824a1d8ac21cfc50e49d199e6274251dceff175928be7d7889305d6135250ec4230b19225e44b8892941f42c426190a891d304fc08541ed83da23a24bec1ed12f91d960f68764813b07b404e423f83da08fa275c1ed09d508e60f68238940f07b46b8406783da019a2d3c1ed0b4d097e0f6825e8c2707b4309411f83da047a12cc1ed04b1280e0f68db486df07b41b749ff83da35824fec1ed1c11278e0f68ea2831f07b40c749df83da38aa4edc1ed1b8927660f6900293af07b45d8424983da09224e7c1ed15f106be0f681ae823707b408d47c183da1f020dcc1ed037118260f68608939307b464049c583da33f24dfc1ed1a3119e60f68678936b07b4581499d83da26724c2c1ed130918060f68600930707b44c1497983da25e24b8c1ed12e119be0f6866e92df07b44b7496d83da25b24d5c1ed2bbd19b60f6866c92cf07b44b346ab83da1aaa49ec1ed12791c960f68724840707b4101437b83da0dea4d2d7ad027525ae266889291930b8c438c2f11e39166e0f6859a90db32ac4e2480d85760af45358023187d058e0b193d681bf07b4a7f80df12f901e603c80048ec7081cb26474b83da371436892da8e3f3d5463a45fb99de23220cdc12d279e52340ec806923f2066a167c013059e274a2a0c1ed12d5126626588928543516447e82a087bf18eca2c83de8217042c79c8f3f09323d1c2a08f3d0bf63b942138e210af63c2a2a0c10b1e72113c0858f391d2215042138e208a833b9424c8f470a825bbc785454189323d1c77285c50f3a1d9c79f80e923c200243a5410b8216150430f8e2082173c2c77a8ee5007e042c3ce87ed093248f47a345419dca26e478544998a82126468988928933150422e8e911e7e115c79c80391e1603ac2288f3d011602a43b1880d0c961aa424c841d08da3cea2a0c71f0a823d54aff45418e3e3c2c7a28f3f0a82388420d8f3b001a116c2268e911e7a120c075886c8a8303b422d844d039a021452f85410a8e152c5318a6528ea29aa38fcf390e3e3c9478584f71dc9101601984048e3f018c7aa8e210e3e3cec02980e11e723b942e3874b8ca23c2a38fcee503da3ce40318f5500461c7c71081031e06038471d94f71dea1f943f787f10ed21d2c748845d08aa3d1479e8e7b1e82199c2cd826f1b7d1c7e0f68e2101c2019c7728e3b1dea48b408e42e185da0b841778ee08e331dcc2c94711a1423ab47c69027006e171415a45878092011423443dd8dd604321dbd12728fa3eca1dacadb026e2ad21d9c3dd011655a21a8c58713fa2c6a105c20b2c5a2af20f6c1ed06a2535c6bf4351876a0edc1a88d7b29b236221a8c2e31a910b3650782cd10e107b61a8871103da27fc1d9871f0e32364a4d1c5dd174d0f9e11788b50c7a3e7c1f3447f88fe1192000c0012a7626da4d0c0d70909264e27e9764931b105c32a49879a4603a40768eb292ff29ec63e8c7f1ab6311244bc8972e3a130c8be497598d224a4266918092e71234b6a4969a69e143a4b0c3b70d261aaa21bc053086d25760af8d0e80f307b403c46038b66180a4acc1031bd522560f68894858b077497141ff83fe0b12112c211044908ce38f823283eb07cc0fa48bf83da22fa4a8c743237d05162fa8144923f0e6c6e045df8bbe22462be88909137083444d48f580ba31b2471cf5511c5040e011810291d713d467048d19eaa280a254c2571f15005600a84a88f83086c46846999b66341a301c5bb15dd06de00e81b6895f5acc7444101870604021f0c1ed1be103de2e780f687733a6ca3e8ebc819716fc22180ca86c755ac34c42d5809246b214fc5f303f9082e10382090416286a081cf55020508c6875911b1d860664042410391ea0b543038acd241a040c0f4891f0c56086c1d082310f820a7c4d042318c0e2b341dc920d1ac60f84474824d04ea0ee43038acd241a0f846b188e9049a08c46b182d50c0e2b341dc920d020607a448f862b053e35c4121821b26c2116c22a813f0c062c8216ac36327860d8c31588f50c0e2b342578d6307720f8411888e9049a040c0f38275048609146099361270e025405c82d51ddd23a6033834e895f0d8c08181e7095e03fa3e0c3b9055609044c044af8462366c3158d6307c2514c9c3809501721f044df82cf18d50ee61dc88e907b33d5491b43b991d203441dc800d0556496c47480d1077200341558f5501fe025430382310486107451d80b907b10ee647483b907c2181c1188855012a3d54a0e88eb00ce065c20e82430b9228ec05c850f005612bc4a048eba4b623a442a83e106c623ac9c393f3027e1f041b58a949233117442a4913a70e5d1247ad45301fd23ae94f88e9a8a621521f0cf551b3e1b6436688e907c2173c30382311ac625ac2df8579160619a463a8fcc91d3173cab983e127861b6436685cf0c0e08c46b18ea312d609bc2df93610cd2198c05980b91bce0d4a473d72524ad152612b8004881702145988c250a92307a0a2c423028907165da845d0389060e0c1843d0816273245bc3050a3e151429f8a9d198e124467c4897ae3a4602449c8931e9e3bc445b947c9127239c45b88931c5210647a980531ebe3c640768ef10066168403885970eae1d3444b48e7916e10647a98f5f112638a478c8ef100a6278c2d04897880611b444b48b7912638a477882671e31))) (q (ReplayFast.packedGroup 6 0xe436386671fb6000c2b6820309d235446e584c7183d00d608c8045235a00b40d381b3016e23040ac82028017075c27a878b006a34a43f288130016000c01c856f0ae21c1432a84a307ae569408387bb0d6a461c5c397b480171e2c01a8d290fca204c3f886c70b9600e402280030ae615bc2b882050e0a195425184a107ae176c00581070b3a197c3dd81f523da10ec2df95552f461c1a01ac039097a00d2026c00308421952020c5710ada20b46944035898e56946fb4003800600d404080390ae615c443d85b10ed6170c0c9810f00823d5438384530f96131c1f587e50e9a101c20087c7009a09c40434003806a020401c85730ade15c422e845510f616c43e58707098e000c2cc85970866200c1ff40038ae615bc2b880030c82100400484348327020443d883b0b865944239410f8ae615c42e1877f00061fc420087e52dfd00d6214808110f620ec01a84730fea1d3440087e5007215cc2b783ef0b32170c219849b0ed502062138039107611cc22d844f0fea1dac293870680731b1c01c870f0f7500e601c86c724be1ae4173878a80730b54363856f0ae2043c3b5803903261ae437380810f161c1469487e51026128432f943e832700e43e582d50f1215bc2b68199095a153a01cc10f0ed61f2c16a86c709821c1433392610f960b542608705098e16c401c81d70d8e199ca6486550f121ae40cc878b05aa1e242b985710b8e53dc9fa87e5001234b2087c2d507d24d1a01cc78905aa00e42b7856d097e1dac08787cb099a16841f9410f8d8e043c382878905aa12fc3b585c30cce00e42e594e50d7a1b3c36d86e90a82007435c85bf03260ad423d87b30c221c1a25fc6c7021e1c1433394cd0f120b5401c856f0ada1f2c26681950a9e20e4aa9410f8f120b54262810f102a1d4c40088370fd6499c3b5856f0ada370c38384512f561f2a16ac2d50f1221ec0eb84bf0aa21f2c0ca86c70ba615cc2b785710ada0fdc2618b7112122e0c5c0843d1a0a4ffa261c7cb0d8e174c2b98571143a539438284c316d605ac5ba455183ae15cc2b685510ca22dc409b8cb68ca3112c36385d30ca24cac20480d309065f3c10286670c8519460eb85710ada336c5c0812f164d15462b785710aaa15440b58cd916fe04bc59245518ae615bc5b78137196912fe0c881d7097e16c433087cb084a20ec2a888350e9a11cc4c645518d8e15bc2b685510a9e1af426186508cc31b1c225855d0ace105c54985630ae615bc2b8856d198e5f3c67644bf83ae1b1c27a86610f9619ac41d84bf0e0a159c549466b8d8e15cc2b785710ada106cbbf855d0ace331c6768a932fa5198633084271075198627a85372bf6075c264856d02c22c7a16ac78905aa106443d42d58caa21ec024856f0846109c2d8883b08e61fdc3fa8753107220046e1870708961f2c330819105aa561438287bb09763642330c6c70ade15b42a7855109761af4328ca930e090f5e330811107ad149e400877e895b20e43f584ac880f15cc2b8840686f7149c1bd46418ae615c43ff87f10e9e1f94ad184008b431fac0ca97b8895b34a43c5449b88aa1c1a239c5730ae2357a202c26704690ee696d86dd0e9500be07f8ca9005e41c47248f8511be171420c91f700a64192017c3b90832108c2028fa71f5638bc7d18e9b1f5a1934029802f15622a7c03885030eb6203c24d4405880a39a47328e631c22279432696e315611016239911d2206101488b8d3b224511ce01985c50ca208d400480530f3a43fc2ff8ebe87730ee423984ad083a17ec2d0947d21f643cc2e2864d13ca52942848ab08b433e847d685c31102506a259c0530b4112b62568fa11f4654a47d644ada8fa43ec87885c5114911ce730947d1c5d08a611481e2839306041cc81c8888f5aa46d184b287bf4d3c33d4373988e0dcc14681f6873f107421183df085204ea1a2c39f163d0a967aa8cd4844b3d545bd4223805612b450241f78bda07dc5e78023172a0a94112822303b908960118c210e722b6c11287db0ef20d140118447183e30842398c0e888f307c0688adb0e06306c22393332ef50a9661082bd172907de2f68bcf110a07dc1dd866b04822f8c11b8adb235624ac60f41f7854a09bc0fb43878f8258ca152c1f71eaa172ca2180d1054a040c9f986410e2a46ac1dd936129720e1c92f925d06f90e1e386871f070e19ea38fd443027e0d4c48785e5064b076c4e541f7a3563d54192871f0846106407f906920ca5164227845920ce33940fb471f9f0a095c3e2432586460c94120871e910b2f3c8d58f55110a08dc1208adb183e2f8c495c88718452216033871e87230e44042471f81a24fcc38f82a48bdb2f3c60083db84423d5490e42cd884e287416680ff06464494af58a5f14d21a744328a65108224aa166c3db0b9a0b342f6842701fe08144589443083228740428567288e03fc1028d3b27be13acafe91252bd6297c5348a6114c646f452c43db884e287407f8a65224a57aa166c5cd288610642138a1d07b60b34374844b0d9e1b6c44289da80f701ec52d48858c964f7c523863d1b4a449448b8aa92bd622121edc62913c50b362e694430832109c50e8465149a1b742a68d3b148e18f447e9125122e40a4af590911d5e3944856905d07b617f4029802f0599293630b8a478a9a1cf44ec4a0f941e224a51fc00d0552) (q (ReplayFast.packedGroup 6 0x1c6c923934f030a070c07e844117460d4c0eb850f02b6591a0dcc3530372075e8e483248373199c38d968d061d064e892886c830b003430b81bf0199040645c88de81bb0d7c7c740d7a1ea00ba066c0cd02021f4c76f409988ca49e404c4087810e035c152924701ba571417a41318a42274a06ec5f50325035e2b380870326035c38695cd0c8e04c406e93fb048249e4abe855f04ea109c42c40dd810e035c006924721ea41ca06bc5670326037406b818510ba479a0c2c0dd0c52035a098c6af2b3903762b3808703264ff412092b3074a0e7467340d781ba035c92390f5026206f42b38087269e06142344131a48e43d40438567054a4d3c098818588460ac2098d0730baa5e2206ed24721ea021c06b82a5040a4d3c3158a070a1e076c88f40d78ace0a9402b86f4810f035c0dc818501ba021c0c992470ace573409881eb2dd60aaa098c1c72dd604c206bc56703ae061406b81b9073a03740c992b32b9a0a9492395c5040a4d3c35e819108d2119493c87110f4a10fc1fa83f7081a07f46a2847c83af0a9406b8185248e57140dc839d01ba021c9a786bd0322159c5b9846524f232ac38841b9830a0e7404386e10daa06e438d8613152a061406b839d03260a949238fcf2dd657120dcc18501ae18ac36a82a5248e1b846c989c9010e1bac1ce934f00c611342af90a3089a06e41828a952bae283a0dcc3f7040a190c6528283185231bc015835305a62a5206bc62901ae06140c982a5040a252c4df88cc830b037404384e681bb021c1529247269e07d40c2839d038606e40eb92230546571406e87a51ee65e22151c185073a075c0e181f5010e0a949a79223141e25da0ebc087152a06e40fa8087054a491c9a795c501ba075a0dcc18503ea021c0c982a5248e06e41a9830b09c22a520c2c10f030907d6314873d03260a9410288cd0bd6556a0ebc7a52e31035e2b392b281331e9438840878132159c04384690132491c1a980d70326012406dc26f0029035e4f383c48133075c04c82a5009218a402b81b512f902660eb85d108ae01240c982a5040a491c311845b23360e7437086d5013207d461480db01ae148408c86751e0907d604c85d1009207acac380df04de32220ebc2a500c5064e15281d705461e440eb82a3054a018c0eb81f50ace466c36a86e103260a8c0fc81eb03e60a94102924700920d3caa08d9b03f60c82151d2470502075c152816d20e507d60fa92470502491c15282a320e658c497d950e8547075c0c982a5040a491c30382a30d5e511c1ce811715fa58c400685890c4a2742151c1d7146e064a04cc0992af907fe02281b312f907ee151824883af075c0fad24706b1075e0c282a5248e075c2c4828120e5075e9238281248e0a940c98087073a070495981d72b9a001412681f5084641cca87846725f203542f141f58552543c83941d7838206d493c81ff127a550c233419d952a0c245064199933a094a0c9c199054a491cb18800d2a1e064c1ce8205033a58c42c4891683ab299415d8b9a833b27fc4114199833a4d3c0cc8c1e833b064c1ce819d24462a520cec567141d06669238c0103260e0c98c87d70f9e2a541ce8bf307060b249119207234e30720c9c18503620a94923816d8c5258c2087c2a50f2103f673783272edd02de49782ac810f06f40fd4081925231a44ba896b1ec901d631e8f9f2e6a04ea035c73314261424109814d066e1a1c0358075108202045359247010a04b4a844081aeca14dc17d89c10a76021453184a71b06296203ac7330a120fea035ca5b010229ac399850907f61f6c420807511320abc03540818d0e142417e405b94ae284c2be859f00b617d4035405b8d0e284c19b821300b629aca5f8a5e80b74a2402d85f51fcd01ae2be95c50f4a03f4443405f80be299419181ab14d1017e043812f00be0644011806b069a02dc09f83b9112501ae0118087025e081c02f8323001a0d6412b89ed224a33dc2a385830d86210441f8c0901021de43c19467014a05b4034934500d5041e5cd8c37057a301a035c191025e0e0c05b80c70d8601ac5f88eef05a24f9c3b240b7a78604fc048c67b1125021e1918ae103562b9202fc323010e081c097805f1c8e151c28281d9029a160c52b883f0f06067c1c182f90d862fbc9e18bde80bf29945f48023186e017c61c408795c22b4c2a383231426008c57187371206210443291252a9e2b92040c323009a301c5cd834d18722fa402fc73103a9013639b819d1c8d01063548916807312f483e402d8fb20aa44d1400b8b9625bc2df4003800616c420e805e80071e2c026883b0016000c26581610081000e001865510f6002c01c85710ada11643e584c9083620ec0b0850b1056116c22787f10ed61dfc383400b83ae002c01c81b3027d002e005805f0072011427a8081235a21ec22c844f0b1e5ed401691ff0315020602f8039008a069c0df94c510f600e4363844f0e3214bcbda405f80061952005c00300721b1c005866703ae01147ed805f010202444b8808709d234846d640918072011436386671fb600d4102811929fe00aa043c0390d8e199c7ed8045000615cc04b80952a8225c42748d971ade1eac6e34081843e46b202fc0390232017c04081b3230d017e01c86c70cce3f6c01a82050232011400180910056017c32a4081807202040f888948103) (ReplayFast.packedGroup 6 0x30402f8745001a041e094865c8183001465440b780be226c0208005001a29a45fd8c39182e01b4062848f04d205d41d68323016e05340a78bed185a1a4c17c838b2abe31043bb8a390f063a7c619404180be1d1427a80408113022457140ad8322017c926933b074d022603d8a6704122fe40ba805f2856592c0c8834b00da329460a80c5011230dc1b887a5015902265fc83ad001a4934749949709ea022405bc1252af102b6399969a80f7001407f802300f630dc052805f249a0e0c3a3802315c6081c5fc8175075a08840c8800d0fce4c240608537030a02260a6814f17d630ac34989bf074d01ee0118bf915c630f439986b71841017e0ea807b00462f5c14080ad020e017c05b87372d0602240d194590e060fe42378c02811301ec01180ad020e02dc0ea8737000a2f5cb1c80850502022427a819a816f01ec0118281011213d40028bd72c7202146048c3d0e6a066c0ea405f80f6008c14081d5011213d45eb89c302da092c02f8c09187a1cd416280231812086c05b405f80f6008c05681070e6e017c5c8807b00460a040ea808909ea00145eb9639016f066c042405fad06003403d802317ae07540b68785015a041c1098281051a270c666829d000a038405b82bd2bb2300c1c3808504d2017c0fb41d580f6008c56b8ac7057a2b8a0b6c07b004602b408389c3046e05b4b4196752d5905b65f587b5187901360978547009902b603d8005004633fa044c07b0046001412689c30bba485c3b2407bac6202b40b689170b121d0c200807b03aa08641358a4114d629a41a380890807140c8db4401aa1e5164210841d130109ae15d8d3482db58c4135806302d909ae0a2963082db196c0b69631001a1aa427a91a3015a02dc3108423078a17a421488a7001604ec336826b00f60a042008085080620a47804403850258c405b800d0ca63554b7c88bb030225941be81b5145d10060ea97011742100c406426b885213d40569331050202240428e6b01da296c53582c7142502b61ac80052c62100448b87430b12093413584f517222e7c5d08b9b015a2262200d631016e1002201d70103a9100632d8621001a04a42f4800b050244421ffc3ff05fa39aa1ffce2f2bf2386a1fdc0e90b8a587c8fb879d001217fa1a8c48f06a10fd62ee85c912410fce1918c430bea0a021f7c5f5049a108c09d43e7829e5c121ebc20706865c4a0c2d3e303090f163548129073d0ed6201846d089a44221d2c4c9223d0e76081931a86df012433495850ace35ca11fd2e50b961cf411f878086c7224c26a82e5145d0d7e0338274866f02f405a8336869f08546924339967a0ed219bc2cf00550c9e0358a56861f29a452b806b14c90c361b79222861700cc71142fd85e2224a17ac2850d7628ba16ac52b1711091e022824702b6473c4b8852080e7171403942d3abae23ca15ac8cb0e490ac6bbd8f12855f10fc4f542ad89ea377a114cc03180e302c52d890b181105fe01182051169021e008817e802b005492380051302491c043801506b200142e5842327ce19a42bc8a4707ce04ea0ffc30d0e4907f600a8087054a08140fac6cd0db208fc4fe410f8452092207bc0fd135a41bc71e906718f641aa00ac0f703fa07fc0fe80f703ea021c00a86e7054a491c08788b90c5228fc19c410f821e03da0fec1fd01ee07d493e8087002a1b9c3729247269e07e45da862908aa16ac2af94c10b9e1b9c37281cf037107f607b81f524fa021c00a85cf0dce1b3436c86e5054a491c9a784550abe07f40fc8bb5298218a40e78d93037107f607b81f524fa021c00a86e70dca0a940ff81fc81ef021c00a80f70e360a8e36c89d881ef021c00a86e70dca03dc93e919f0d9a1b64923934f0e4a00341518667280e06e689281b90a1e107427942a3810e005436686d90e4a0a9410288c281ef021c00a86e70dca467c0e685cf054a081430382a30cd2410c08b8c1301ee1a44aa185e100c60c7a151c0150c0e511cac38288850719a406641fd8b9e0814bf68bb5055252e445e8243016a02f433386691665043e087801483eb021c00a85cf0db20a9410293870c0e511c33485a68007000c1b14193800652ea071c00301c50616001878c824b000c3a840998dba1b4439240158bea026404380150dba276200ad247010e4f7c00a8567054a07345da8125147e573c3879446824b00542b38099248e4d3c09280cd176a073404393df054a491c9a7919728860aac2e987fb24fa34f407e9785032500560c2826f002906e68558bf520fd00560c285670132021c1528205248e172c33e944327be27641a986630dba375c00a8045233d0616ac394ff0ace0a941029247030a5e240dc8275032e109c46b88b90c3106e61528099248e0614ae28241010e410ca239587054a4d3c9ef89d905121b7497c87a51f6106169a79247024b095c45c912520da108c46f4099830a159c8108125054a4d3c0c885f5001a1af404c41858ace04942eb80870b960034386871b054a08149a780b5030a117c30495f1280e16fa0c2c5f508461e94892909c824b159c04382a5040a172c32186690cce185c0dc81bd035a0614023844f0832049424241b98c2e021c1528257248e4d3c1c182050b96190c33486670c7618fc323800d1172064c0fa80fd084e06e401741f588d2550c23f8966837300340dc4185801a))))) (q (q (q (ReplayFast.packedGroup 6 0x44c8c581e904e207e412580fb0bea095c0f885dd045e17cc0178875002e25b4ae2895902b60c5c1ea86b3139220c40ed862d0382447c3028df2802f01840fc81e903e2090400b840f0dc22712125c61d04d628bc089824a84d7187413c811304d509e630e959504d7022433d80152ef5092e51791ed231508662138423049907be2ee806104a60c4c30e81ef041201045d14209827e07fe00a867a83df1774030825306261874517861d027e0054020867b20e5079e0d481b5040500f601f8e44807700f401d8e3283cb5c8c47441dd95c6284c5688d5b15c101560f3881a806301541e1803083931c84449412182424b4a0d1c2f31125061639f86e50b1905d60ba89190d6905d6be886a903dd053e0318457292e053a0b6c14500c5053e0318145024905260318457029e525c0a4414f8082018c22b845b081605b40a7834d199e35b20b6c06308b6021430a8323029e333c52d88ad14d5053e2138062829301042fa8125aa060ea402b41118efa255460f40b799820cd405b4109860a141c55640e3860a4432069c5f5000903062fa8276816f2944546832d14f102be1ba828881133cb40448f27015e3a3c05b844f1e5502de0448f270b9a02bc7478047085a02dc79984270846387c79884190afe3ca423680c10e5a5f4444995b129ca3c6c79781110a2612ec6c240c1aa6631bcb0484831efe081401586432962076a05bc0891e4e02bc22c8e8e815f02bc70f8089084e3c9a057cee31e1202247938267015e171479a844d1e56278423684191e5102be784826701123c9c3278f2b089a0fec79a408981123c22056c6d90e490226020825728fa3b8a041c519063101ee10e81c880d7099c07694a480bf04fc44940418082192c03d80832856017c5cd8acb00be01040418a4100f62e6c03b884110ca192ca1581390d39017e0418041057e284c020864b010650ac1a0807b057e2994398805f001a084c284806b14ae02245358015010a04b4a858a610d2628e4ae58a628113020c03d8041057e2994109864b28560d042018d58810701ec020805f0106282c04487a3015a0acc5ea8bd917b61f441528084815b017c0418a0b174201ec5cd8b9f008202243d18221079a0e0c09c97468113079402f408380be08840ee805f01120c8c03d80410f4602bc0418b9f17361b8c284805f27862e8400285c1010a02ec613408980be00340568089015f001402f822124ba273a044c041001a017c05687a300f6192c0418795173e2e2c02f82210112034c3f34089973601043258b931dee25cc41e880526f20fe4420886504261424002805f001a50741e583232bb211d434f8b97171a1a0c702830d09e5020e020800500be088403d800d05662f544998bcd091a042203dc05f001a0f549268083011201ec056c0ad27e501ee041804100f60afc50940ada63603446a6835481131e8c0204083808201ec159864b00be0eec04185ed1ab1020e02f924d0082192c09a83b91126145402f407b80be0f54191924d00822e7c398807b158e2e540418a41041e19ec09a962311262e5cab2872681072e54563805f249a1b8c43b86ed24be070c449812f010901ee99d805e8083017c02083d500f60d52020c04100be2e74563807b171a008c5208b9f01062e8400a808506aa104c6698dcc810701045cd86bd00822e7c03d805f173a2b1c3a28d410fa21a04042407b8082017c5ce8023148201ec042801507e64ecc5d08383173e135c0208b9d00f64e54042407b8082017c5ce8ac7004629043a2894d001a064403d8ba1025a020c1918089171e189c071814f172e1a4c15a40838082017c5ce807b17421d144a6800d1b9a27fc32e407b8082017c5ce8ac7025a1af40c880231482083c3a2800d173e04e439487d104f2588c5cd8b99172e49343498cc88083253402f800d008201ec61e808307360e6461f808506821ca405683cb15c609e409682071862588c90094f3185502b602f894d008201ec61e808306820e64042839b187e0f5461b96e10b81020e02f894d008201ec61e924d01062fac056810d24ea30fc0428c370e662b8cb6f80ae815b0d54041c05f249a2534020807b001a020c0568c3f06ca1abc3a081fe815b2534020807b186e2b8c1098c3d0682100c610408380be01044a6807b187a0d040869275000a30fc0428397127501ee02f800d010637341aa807b01131d7c1b2407b8106003402f874500f63732041c05f0e8a1a04002800d0736020c1aa80292f5a324433c91ff05e9020e02f80050e8a003404180292432079c0f48d570e4a0c546fc83810c0e245a041c05f0e8a00341cd807b82921972020c041010a01ec02f8745001a310c1aa80150106197203dc041010a005461e8bf9187e1ca403d832309c6299c1c6800515c601b4107918f18560224a418c36811330f4610867b0a0e1434744407b8082021400a8c3f00be30f410e83d5079a30dc1c1834129062b8a020c07b129a01040448bf9015a30dc0ba942b0716489461040898322554402f80050e8a00342f789170aea05149c3806307de17a432983f526a20aa434887d8808301ec02f80890e8a02b40208a1315aa2b84b978ca515b2123c48b86150c520e3c57340418112017c3a28041078a245a020c07b011202b402080b706960304532805f0e8a003417c93ef14d5030605680b70696) (q (ReplayFast.packedGroup 6 0xa2614287cc81d701042fa80eb04ae0e6c14482850b4600ba075c5c91bde55f2013c0410bea009c28a8292804f1454020834d004e0c8c12b80430092011403182290b0e14dc26f80ed01d6384ca3e8e0e8453324c1149711064e0c4e15c8ad1061b1ed45e343078bd20e2217cc88d222100de17c803f006e3b3217ccc4b1f710b2e230846302ba15a2089c11322410a9e0208e48813f528404f820280bf5dec02f4229986e10e461e42019846307c65581a197c61ed456d40af8192325c06480af034225ea06ac2cb14ad02be35e874901920c8c10080c9008200341a984e104823bcc34980d5054e1c9430780ae84033ef4114820114c20b04615422994b6085c114429383420324020826f28061e9414942dfad4a2b8a149c041052630ec61b8a65183e3ef461c872b069a2fa45709125026a0b7a149c3230526308c1e38ada8527228c191804105f20d3413091250a8a160426f8841042e1de42018ae505262fb217cc97b192e224420141a1864603240208015010a06842fa97891f7a06ac64b42c3827e3d6a136c5470a065d949649689108207645ef87c928fd0686020826f0e8201041a6800d034209b43058985002a0324a0185f50f4a04fcb8c426d8e8200346c380c900c617440d0874100822644006824504da22c4161839b0c26018c00a845b00820d340428629023204fc68042c3819206843148056834300343a089d8823329a45098a6714ca0b0c52b40c9808200344f693f3019209b46fd40c98192282c00a811a819301049ba8041001a27b41a98f550192003402089ed17ba4fcc122824326360e744c883d92c7203fcb0180b90056066c21180ff24ba107400985f32f8a046447285351aa5066e892807081933d5490f80ff014a066c5728687001a01049f9823713da43d4b1c8ad715ce02144a3871301921f6c3ef87c90f0e0c1c0ec81a10a962b6a0cdc00d008227b40cd8bec85eb00540a842ef84de01020cdc3db1eaa003402089ed15a6544c5ef802317d61cc49f9824301a226441778be5070e066c04242ef801a01044f68ad317be0844a8982ef0d0a58e4b158d248337003402089ed03360bbe28491ab17d10b6e39a873118110b2e5ef82c117d50b1639784810cfd0ad6096814d0d0e0b2c9b5876285671ca4b3886c4832b049c29b819510490a7624189a1022e19d213cc1eb231109ae02081b884b700341414259802a3b62125c10b216a0bc41728f968463005409f406580ca24da117c5d31a7507c6ab285868373428c1048f0f21463e34175870f20b1058e9eb8163149105b6315820502da06e40f889ea8373516411795c502da0a8437386e50cc6199c93281f11efe12149ff81f9037108be0b686e70db20f4c0f5848503e31134031416d8dce0434373862302da18ac33e416da8b2571437282a10c5619a4932816d1efe12149ff81f906321bdc7ac8bf51d5105b6226801500c6046c031810c821f25bc2cd40ad8d9a02b2051c1f100c60124aa081f100c6108c0f8820500c60124118816d0ba20d9ca7f813f119e53142268da72b0e29b44f59573045e05d4051824b036a584c06f83cb116609bc087424b9c9e466c10e81db022228fc855416d83e205b2118c1f10832018a117c79103e3033c42a41ef827e2d94044415d8ace1bac37282dc82a35dec091c13f0111046e09f977b11720222089c88d1fc5038e177889280e301c473280e3084e43da071c0711cca187c1f489d480e301a4038906d00d217ea038d10d1cca106488080531f5600cc836815101da12cc03885970b8a1d5c88e874d0769018605288548027022400d97ad0a2e095c030801301c600ec7c28e2f1f42044c20e8fa3131e014c076887c8227006cbd6806101c6004c7d085171c5e3e1412b80891f562df44c740e380365eb428b85dd04aa0a34030801304ae07dca5a90f3023652d41189062802703ec2e58d3b01f610642ee801b04aa5164bd680130846018414685f5004208bc4ee81f701c6287433d40e383b6038a07dc06100365eb412b851701f6044c4c781231419046e08d8e2e82471db47308fa121e21b4c259405980b223e208dd4b51cc1044e00d85170bba0954bd6825700c203ec1468089083a28344c7895303ee0ffc0768161143d03ee28b842300c2022456d83ff02c2447a030c0fb0226018408d81231a2e1164890411b81f628ba089c01b2f5a17cc07d801b2f5a17d412b851700c200bc51781231a2e115c89040fb8112005c07d85f102fa5dea07dc0fb00365eb428b85cb0bea095c017859b25c903ee07d80170e0200540be85f125c903ee00d85dd04aa145c90e821b2ef60222030c0890a6e0e9421185d4802f01840f481f9002e046c189815d0c3a07bc0f882711406096c8fe85f504ae03ec4fb8419123650740898a0d07fe2c8c118c0ed14bd044e08d82db0ce2169416b825b022609645db82a88227015c1bf88bf005d03ee211841d03d207e408d81f11406096c8fe85f501f61434a0e94592b2a345c1828b2281f703ec08d82db0b4a0b5c12d85f504ae00bc02b840f04b20e6c51f9072802f07bc13885f504ae18740fc81e903e2092c07d80170b96044c211802f195256a4a818875079a0df400a8a5b2c521f8a089c01703de09c4125861d0b9617d412b802f2b52540c0ba86e5002a4494118401783de1874839800d145e) (ReplayFast.packedGroup 6 0xad41c88ae30752079215ac239185603c461b82598a1a5dfa11cc041022a08541a68c0915c6084461e86850a02096210acc3d01e230dc1ea8c09042a57141b8821104720ad4615868504b30e1446d8258856b30f40788c3707aa302419e82390a1a01c211cc0f1186e0f5410a95c52dba0dc210acc3d022a01047db8c2b042a140457142158082045400680f1186e0f5460480c914ce08549fe8683187a0cf446d8c3f269e0e441a7411581e230dc11c934f022a49346048ae30722079208ac0f1186e08e49a78085022a0c8c5f582c718120e6c5718c3d17f2104c15a8a6709ea5eca163c3bb058d08e61638239187e2fac0788c372ba2493427a8ae3187a0bfc6c19698847330fc5f580f1186e08e41658c09249a30f41cc8d8317f10b2e61f80f1186e08e42ac8c310d462b8c29b953484732b8c61f823901090b1e1a9811484732fac61e88071841045657180f1186e0f546048beb065e08e40428c21025e022400891ad027a045416584f50a1a0b1c6158689187e255c67d9580859730840388507187908e65f58c3d01e230dc1ea8c09002a30fc57194690fb6219419786871a063082078cc210596010461e80f10a060be4191823918120d345718beb026a21e217ccc3d074a0be46048c2105962b8c18f8a67165a282c1c185b9187d0c7e6108c3d05962b8c1098fbf10821de418f838f17d50c7e6108c3d05962b8c1098fbf108221943bc83a505f2302428180f100820d0c455813512922c4c0a8869b028e0224615806924ea0874ab28683063e091c73342f987760be4ae2834906e10e9661e8c21074a0cf417c43a58596032453382171f7e21043bc80411812217c5f58ae3071f16d43da42f984723084165c5470a8a0966121808484734c2cb4482392c7d090e00a8c3e84735a2400a839084070be47eb41ed89160096241863f120a120c012818b00c60054241800d090a07ac3758f7f03e64c340fc82cb07c228320c5c5d1089a121424181eb0e1a0034b3b84570b26108c00a813f02732dcc4bb4025804a17442724025840a018c46185a514da057401240df86862e7a06dc49304d503460428b9517362e7c09c81aa816301040d8407984de17cc6eb4035808a53140229541006a58140de807906a60ab412c4079806a5814022954100f2076c0de825880f306f40228c5702a900d601a850f008a4cc4385874706b2036c1a94035841206f400e81bf034e06cc022954101be08e401a80b100f2080c03380d10dc63dd40f640df8a1a06f4022838f0366062c05a83d30e16007445794c52c8e037a0c5c1bd034e0114aa0838f09ba005400e81bf036602d4a6294ff0486037c21e818a871f0114aa0838f0f22143400a8209037a06fc0d993b105261364381851f03710e3e7798352871712bc73c43899d8e10dc7354387808241ba1c0c4fd28e24afc4c9437d819a24340d8424397fa19ec0889138805700ac12188d884674cec51241e38466078a16fc37105bd0656052819486d30e5c1b4410f8db2043a1bac4fb07cd08e60f4823881c7038c423430b8d16180a167c033080900fe01f830a80430084167437181921a520bcca1d02f1032e4de80ca830715740c143518a5a14ba1a3c71b1f01078e0f18248866b223487e423983f208e2199c63d0d7d0cb670987b08633099c2594317a88a0d444a241f78f5207da136c74504d90c562868174855302549f5427f802a0e82136c5f5078a46fa122d4b503e301c42658088836f407485641438f26429c85584bd2115035e22b80a2815f02bc53695030286035c09f4143ab8a0104008918b11e2045c19984e081af5714008829329fe087c2b18791036d02be02095c501ae090405740d7801a004446c81170aad02be311862b002a082c04295c5008200340088127003a050cac29789022a155c7778237048a34e42df90f5192e26d4136827f1f79020e1fc95d31639010e839888d1f25009e05795c4802300440218045024e009c04180d7041204fc00a84f5064601042fa8c9705be25ec16d81711262261c52d40d7801a004404180410bea5714013826f055607ac05785910106004402085f52f12325c024867b05be010412b85071ab9020e0138041008608240334027808a009c9b08040804f020c0138043008209d42fa80112b8a5e247de8241192e140c87a80708107009c02080430bea09d4008804501fe57141208041008617d40088257008a05d42f980d6804f010c02280ff0086010413a82370bea0044ae2824101aa13d402085f505be325c16d888880230104021802707aa09d42fa85dd002207c42e482a9062a107402480450a1e34bc0ad95652a56020a18ac027008601042fa801104ea09041ea8045224a01c49b08c9306860772154cb2d021a0a26a81805683e3009c0f88fd884ab559423440eb88d223dc2314011801e010c020802704ea177412a80c9046e17d41ea804500221d0407585c92ae6220c97c87a50c7201042fa95a9051103ae0088741001e010c020802704ea177412a80c90bea0f5402280eb24ea021408c828512be49b41cb826081d701140218027001e010413a85dd04aa0324008874101d601241d381c108d103ae02085f507aa0e640428119050a32a2008c00f0086010401382750bba095406485f507aa0034022801124320f3c95781eb010a0aa407581190cf2))) (q (ReplayFast.packedGroup 6 0x11342e8812106ce540c06b845714864c1408891788147018c059844d0ba20484051814f08ae055453683672a06035c6b38897060a10640f64155816604843d280b300c605540b6c16d0315055620c8062829f028c090850e8147018c059844d0242053c05184172f9e1e92051c14f00c602cc22685d1040a04840e38025060a115c1fb88970146055431188d4838f02cc0a780630ba204840e786fb0f49053e03188e101661134090822f004a0c14449813500b100962048024824302cc0908a1d00c50486a818063143a115ca4b8a6d08b6081409080a302ea109420b83f7029e087c0e3884311fe06044638d46829f018c50e814e832b0ce444941218242018c22b949706b1048613580b300c601042118419025236fc22b89e303160c1400a812082fb0e64103414998de20ca09cc32714d1031e48e86af018d024635e8090824304fc5b9411f8d5207dc059811f1d26018c22d8457002a04fc05980150232449400a812116e63c4c75790ab0dce065208cc041052603c4042834d2e2204642498228824304841498924824306e47898eaf13de42aa08fc205027208740fb8e9300c6116c2e884572a060fdc06b8a6d038e0734b3b81f302fa04841e5811f081a225c1829718827307dc74980b300c6115ca8180d7029204e20fbc23f048648643a28e932a0607dc892851083ef090c1e692190e8a08fc05982770ff207dc09f81c1084e2a9a121c277030a087402f423f8166081400a862b0c46154c08687410daa04fc506800d02a233cc14241f784863a4c059827f030a1aa4245805703ee11843fc827a83ef02cc12186a91d2607dc11f825884ff090c2e4808d1d2600540ae86230c52154c08687410daa04fc0408adb05360034679892c84f7020412ccadb1956058a121c5c9011a3a4c22d80ff0486188c2a98741243209d420c829f03d21a640ed80712bd642bc50b800d0d1a0fd418e424388b603fc22b844d1d2609d42fa841910ea540c5368057260a090c957870b11d601c4af58a13068629a2121c0ff027e150c6678a15112508fe031823e83ef018c0fb823f827e070493a42258e120f3a0fbc6a903ee3a4c375838308a214dc30a95032eba0454059912522ee1be424381dd0de209ecb8841f780c605746e68b2d051106162fa80b32a0656a41028d1303ee154c0c28225047e230c00686670cd203f42208996847f17d41519502844b17d41189502830b17d4059950303ee154cad484190846061411280af02da08e63d281b8844b540c36c95a9040a276412d88c2842b10a40ba420797362b1c5ca8ba1171e1a941c687c28313168c2d9860513d503760089540809717d41cf851d237d00e62f785e900961aa411f82390bea010412180dd0dbe081c23188fd00721d0cb838951044a15d4aa34039980a11a40dc80230ad234440c4952516da00e4bae841f2c4e1254282848f15b10376121804b0d5217d402085ef0bd208e42138259049e0c2410a912501b909660118259224a49343a1859506ae19740f48ded02fd096625283108487012c11f82390bea0104011955126a2090c20c844f08b20aa44478dd12249090e2fa80050bea08e4011823f2aa24d442f785e900961aa4215835506b21d148df85750bca1052112d24d0e8600144a883570aea48fc590404b847e17d40208023044a012c555837c8097107421185ef02520894214823f0bea008c102846908c6085428785691a221114221804b0f3d08962fa80410c520894602423fa7662f8211cc5f506b204a4a354225802a008c102813f050608fa10ad24d06b1081e0fb867b002a552c09f85cb288603320fbc063084604a4a81845b0599018e059806283cb432c89b4039a0fe00e483a41df9fca077c7b8912283bf42cc21384f722b1040e7aa876481ef1a8c34382b281730fdc1859656816702e4a6a80b31eaa008c0338dbf017202cc0118f5500ce1b8436a89fc8173007405980f70cf602e438793c306a602cc7aa86231d1a01e207bc0b31eaa008c0339767120a02cc7aa806701731d64059c85503ca02cc05d80b9120102ce011885508aa077c0f283d1003a246408186d9002a276409f845b1186003411280b30af2199c334926506c2368407b41e590aa077c103839b12321b9c0f28f550206008c22a845b265a4974bd295d70f5207dc1468bab1419081e0ef827f1416077e0118dbf040e077c9c783a683bf081c39180231eaa17241b38dbf073a16a4081925d01fe02ec05c83a90442077c6d78a02840f008c7aa85c9040e49746bb420780462414103802314da27ca103c5b3287d07966d4885482b3056474c88e319e1045657181151856079461b8213187a1ccc4a48c2083cb30f45718115185607946048747292e4cc429b855518420214618812f093e56fa0f2c11518562b8c078895b184104565718c3d0686308408a824303ca30dc61e82130805079612c8115822a063633d805e822b04541a18c3c822b021408a8c37184206ac61e4115822a2fac194815126760d4a08ac11507224cec6044115a67607943498c210e7e021410380f118120e8419d83bf0d5e1b2c3ef87251862202c317818d2c7a10b49c28a672baa3054062847907f25aba078c00d008203c461b8115042a0d345718c09047230ac34982b507220b1c39f87250d5e0e840f242c78082045410a834d1812) (q (ReplayFast.packedGroup 6 0x8e476589271d6e0b9c74e401d8dce00740c281f4828b17d41354125a3fe2832089c0630cb618840118205060e196433686a9001617d4020804282132ee45d9848f149501660898a1d00c6108c20c816d155a01640848071069208fc4cd411387ee115c22d81250226525c10f950300ae0514afa884312ca0e8a092c5d12cee113409284190905049622b87a5292e0492089c5d12cee0fdc22d8457089a08143d2840d0292045c0894145aa82044e141842303fe109c22b80630226080c8c588e1009205142e880b302ea1064102824d089a0a7412b835108b622dc31184d5071213ac17181db1fc107fe2118063030a07fa141c06306c6061400581fe8497092c170808905e60ba47ca427f80f200a213dc011026109e62da9674845f0fa40a780e10b8a505c8fb8053045e058420c8f50820304fc0448101068909ce1a6954480cf01e403342698e720b6c605413d87320de2045c13d235a3f742874001800208e40454243801a06e2045c08b18a609a4896408b80c61af433d97d4800302540a7823904e60004045841922bd000622b8001011645ea000c0010116109c741408b86de01e47d8407389f2300a000c05308b2112c039800122ce45a403c81b9220e039c1218fca80e73b5c76d80791d8205940398e9c8003116404581b910aa23bc07380011fa6297c2838a6884e7108c04a426993e245e2037c06f001226da11cc0950472108c134807922ed09a611c842300e23f4c12d870f1031096e211917684b3177406085f684870594a0b423989ea04fc89281c12bf508be20c915c83ff109c12641f99ba232720ebc2671d05053e12b8095029e00140dc826704d201e4741414f884e09a403c8fd681b317642eb89c92ee9027692e921d1405025604e81b900823ee406c914b0b8a025482282711ce607e43cd884f0c361af433d914c81b306e402081852299025606c81b90082027413785f5012a1724ab9815d03ad025606c88fd08be03640dc88fd08c6025404e80411f72450c1388e73229623bc0a795a501c206e4020809d1f7209bc87982711ce607e43ce875d12ba3d2a0a7c53701b206e4020809d04de43cc2fa811504e257146c583d5029e5c44568878f142507e616785c5229a06148a540d9813a06e4020824104de0a14879409d8372003411782ab03d607e406c81ff1f7206e487982f11e96004404e82e3219108be0dc804103ee17d4ae281ff07aa45340059125229107fe03c914c83ef3d541af807904e907ce1a6826083d3163413c858e805f12a401741d7a8a637920e7c1351125027608b8521013a2aba0e6cccb0932271a02dc1152e22324c02d84930625071e01a9186832b00d409f418b941a47bc021415f827e06520aace191451051e27d85071549040609a92f2812f11648ba40798016025c03c81ff0b96510c09f8644815316cc21f8c8a812f01e400585cb27ce19ec0e786672fa20ab40ed835309de07a492240798cf601e400586dd0772172c38781ff0cfa4f7c4ec8667001a04fcbe88273012e075c1a94097801a06e404b921f0c8e0c1402c8aad0a0e272a04bc00d068e0c9203cc70f03fe018c00585f506aa0d640208e930cf60e6ca35827d027e0c9202ac0090151002e03c867b0b960554102800b083a01540ac85b32c12534c2118185012e11a42c394050f3e25a204bc0792a9a19ea03cc5cb02aa0814005841d00aa056433485b32c1210a4a69842300f2350c1e0879f09121c34998850e80f3025c08085cb02aa0814005841d00aa056433485b325ce0d4c33d807903d24d32080c00b012e09bc19185cb02aa08142fa841d00aa0564331866928b2534c27a808503ba226c0808c9328a206e2080c12d0d3a21ac3bd83d7028e591c1908f7c812f040497385cb02aa081400585f5083a01540ac866928b213d404281dd0f6e04b404b94508203002c20e805528b2108c12b815515e204020acc2af053d015602a800b0bea0554973867b0e822764006823881332ab42b58059025a025e1a1808880ab01541ef8423001617d412b81550f4a026445c892280ab025c00581850bea05542e580550f4a055400585cb030a025c02a8099084619f4334815924be3ec20acc4690e02461c3db40558cfa19ec3b986650cd215849a680550de502662fa80270371025e04b925f0cf6025c005818508460264231809502aa362c2e586db0cfa096c4ec4099812e31ccaab4097a9a6108c005841d030a026203ac857109900ee0628631102e4d22016c03b1dcd002ea69854d02aa08142f4802d03ea1c8c32d8621001500b62f484230852055410293e70b6619a4016807515ba002a016c41d084600b404b809988be11a415088e4812f497c01c402d82aa08142e5841d0cf607d4016933b0e7e158422f8469012e057c90b958f0af2330c2ec809902b1057e0aa820503ea10a44fc86ab060e1974334835900e900b60aa820503ea00b42ec89f9242d00b60aa820503ea10a42a6873d0d560c1c8f986670cd200b41aa8f750a1d056618d873f14761122016c5ad027601d44fc802c82ab19ec9c2841d0b9619f49ef850f0b76199ca58894103d205620a7ce7302be3d2a090c1211cd20a9c2fa8e631c9204a632680f08243061415340d787e6005a051c4930371018e09481210166028c03181b9002a046401340ad839e02b2031c0a300c6) (ReplayFast.packedGroup 6 0x17601c800b083a17d41aa8d2f0a1e17d41ac83550e8a17bc1e1810702fe0b442fa835901a24c1a01fc5f501160d6421484230276035c01f89f9013d00fe21180d70bea10a409d841d0bd23c0428680eb00ba00fc23440d78bea10a4211813b0bd2035c3a191ff23e6094206bc42301ae17d4214813b083a17a48ff80eb884603ac12940d78bea10a4211813b0bd2011406b870b0e1a47fc12882532c0604c206bc5f50852108c09d91f323fe4d42045c5e90bea10a4211874528d6022c09d824f26a201740ab91ff03ce571a045c42301ae11a406b9497083a00d402289f90115035eab28038813f01142ee85f50366069c06b819912e22674098403f81ae277a01ec4630c12027c1a3852903f500b601e803f00590f868c88e42861f08bcbfe8cde82731074bae402380460c3a084c023021102a601181388133008c04c4037806e02a202dc02300b5056601b81588233008c08c4189806e06221edc0231d9d00960118024804f008c013431780460c5a05cc037017100ae01b802a83db008c0f640af804602ba1ecc0232e210f5e0118fbc87a7008c64940d580460352114c023045108060118200860f00dc18342af806e0aba1e8c02312f5077601181dc8393008c0e443cd80462c421e2c0231f8d0f0e01b88c4866f00dc19b43c180462aaa1dfc0232b6d0ee60118446844700dc11143b5804628fa105c02304150a7e01b829e875b008c4bf43a78046294a0c1c03703050e9601185de8743008c448439f804635b21cec02316d90e4601b8532871f008c5504389804632aa1bcc02311e9015e011805686e3008c380436f80461b221b3c03712c502de01180b686bf008c31a4357804650220d7c023035d051e011814686a3008c28f434f804616da1a3c03714110d1601b89cc865f008c53b432780463042192c02314290c8601189e8863f00dc4d3431d80462bc218dc02307e10c4e01187a48623008cae2430b806e235a182c0370d610c0e0118c9685ff008cbc442f9804653f2179c0370c850ba6011966a85c3008ca0242db80462ab20a9c03702a502fe01180be844f008c11342cf8046289a166c02314810b2e0118a2c858f008c52f42b7804629aa15ac02314c90ace0118a128563008c52d42ad804629a2155c02314b10aa60118a7c854f008c52242a580462862151c0370b7d0a760118a308537008c52a4289804629ca141c02314dd09ee0118a5c84ef008c5404247804628aa11fc023152108be0118aa28443008c54d421b80462a0a102c0231531080e0118a8a83ef008c53141f5804629c20c7c02314c1062e0118a2082f3008c53a4155804628d2081c023147903fe0118a108187008c51940bb8046286a059c023150902760118a88811b008c54740678046288a023c023150d00de1028023854a008c7aa806700460d640118f550442487c92e89cf006e01e40208f10806f00dc0468221008d02361ac8022808f05542358f55283a49744d58b92806f4e1401b804710ee497c02f4047a49a00de011867b0205008e01b81791eaa008c1108a0b2d0a03fc04682a503ee027444e870b018600841d34037965a008e45c8f5502f209d42ee80230b9a03fc023808d24ba507405d8419084601c40ed84f1285e13b4345809d0436113c22c89cd096e46b400940238166008c08a817904ae00dc0c5947d1f5a193446f418b806e008c030417990aa3d54126800b008205a60c58afc82ab00dc0118ef6817721541ea80bb0235051e469814702aa287a092ce31024a397c03c8e70824b04940b48e6c824b39c403c8e5f024a05b6178810a82d313dc7254055806603a402a887e824b38c402482e32a82395a070d1250561034606885f5000a010400a873d02260fbc8f9812526a1034606781790046081408980d11196479a068c0e1079217d400a81130c161cf436b85412702156c0c780d10a1e0d5432e85ef083a4eac0bf40d1a702044c30580e1079217d439e86d70a8200542ad818f06aa09f4002816901a1038601c810c819f033c01180150ab611642b087012aa217d42f7800501c210740b68355134905b6287873d00460814697815b12c2250c4c18d271bad038600a85f5000a008c067855b08b2554439e824d06aa0d64089946b237e245459040cf8bea044c01182051196479c064c079001609da030d0fb0252418a01bc0371eaa019c135403784d6095c03080370192080c0b2871d04d6095c10180b3006e0254070800b083a48cca3e964900a63f12030c1b901923d54020837101fe50741109685137625c4385809d04f60c7438789f4806f3d54211803700c2389477480ff08b608bc7ae406181920bc47aa84231fa603fc22c86b5224900de03080cf006d03261358fa7019217148878185222103267aa8e631f4e00cc135825701c208fc7ff94a523ee08d4029879d21fe1fb42f380c901fe0884909809d048e10740b140c983ea06e4064841d08325ae4038816d012908fe135823703ed080e7aa826b00ce080c731823f07d207d401181b901fe03241b88423083239fc0b190f508ee000422c942f056e30347a68aec847f108c1818e7e840702547aa947d1c6907fe0e1805e83eb008c08a4059822602cc02c414984ae51f201bc1b90082052474e85c707d200dc12b94d082db141c69441499db6052474a8e9d00f20bc476041499d9a)))) (q (q (ReplayFast.packedGroup 6 0x3c5c1789070802f17d4064805f0bea005c10c85f50082005c20c842300f24e541aa942f0375005e9ca8113008a051401b85f508c611a42ae80170072034c21580c1043a02bc04d8355122a1a9c4bc94ff02a20e72060cbe1002f0304022810f002d02660f88060808b034c06780d1043a011401a811300723a4c2fa80af00821d1401b814500f202649d98681038606b41aa827d16e6078c0ed84a50211034602280cf006e051408980391d260e740898045007217d40208079027e33aa067cbe1008b0344067867b02ae0114aa0804282af033c33d8a0d01a317d4020409b81360f6a030c15701fa025483180410bea03440304157884e03f607e8e6a82a301e41f241438e521a141ba8821047904ee13f8f10826304fc0d8412f802a0212090c7330701047e3258268821f07f49db408b8226022a083c1131b7d017602e860a81b3044c06c40fd80f2048207dc113091502062d1808081ef044cab940eb82262412072c1132549035e0ef8e8a81a3085401240cb822629b2057c11328d50266089976a810f0c5401240818b660aba039d23b2059016603995ea804302bc0898a6d287e00840408063027e015c04c83d507510086057811314da50fc0408059009613d40318057010e032c01083128197044c30a970b071e0f34117938d0726086a043c0af0226020402584f5010e5c2c1c781150a1a4e342488cb31906590c65e4087822602bc536943f00ae0e0c0408059009613d4031861500420d4465c82db039e04d41a18da92e2e222c76340218a1a4e342b19331043e0e8c38587090302032c87a8281004257b419b9287010e2282065c5d51fb61e62057c025003b4d3c09f8025269a07ac00e806311ce044c1b18f9b015e0ed450640af8dd60dac4898a1d0049023e2c58460810302040478063004a0f5445c9110811f02bc121810e803b0074057408180c6012c0cb826a80bb018c0ae8934809705d4012c025010202bc02e804b0226172420e848b120a55cc2fc908d250a426c816808f0ffa3e4a057c1132a05022e0f681892e85020604082c7004a13d40898115056a1cdc00a8085257a20f44178615041a01740bb827b00c6012c0ae80af08c20f04b9c808b01f902be15a8547085a10f40fb918301ca063c24e84091a5e008a056c3772e7254b41e093ec8103044c08a805d00c602b402c83890926057404088a900c60bd2056c05d0371020600a80630aa6494202ec11300c60104078805d01020b0415c80ad002a021405784930a8e034416f977b0195034608980f1002a02142a38493058204bc0658063117207ba065c01500c60f7416140af802a301c5ea8ae110be2fa41948150815b044c07880810572009427a86150b9202b4088850f2a06015c1c180af07b22f4c5ed821710a102be0898a6d2eea304c078804100c618547db88b3046e02bc61d8c39185e1a3c07b8be8815f01dc10b88410ef202bc065827917ce21445f740cb9866214462040af95ce214456f40ad82265dd453685c90546517ca81805e81030ad41598213022603c439b805d001a009427a85c9010202140978547257a20fc3c180ad015e0e0c06595c303ed02be0898063021a02bc08582b1077a0222065c6ad0b920e0c37086eb033e15040b983450a62181433782a2815b017401284f5022603c415a87370566084c0408085257a20fc42986152ae60adc2b282ab015a07dca928383133d02b602e802509ea044c07882b50e6e4af441f88530b5d020608980630c2a00543169573056e517c0fb8851070649d405781c50769017608980f100820bfc1c482c7183e0ae46118bcf10be0682012c113004a017408f82fe80bb0094031805d015a027c04083e900b2116c11c8163224a3854159409f8226015a040c0ad004a017489280cb013e004404040cb80c601c422e8e15023e0be2056c02500ba044c02b811f11a20c4204fc3ed010101760128185008100960dc81130626017404581130372016401295070711022e08985cf2a06199c17980ac804b017408f81b900b2044c031815d08a229b4a818487004a022c7ed975c80bb047c0dc80590226018c02e815d08a2540c243808b2eba044ca81805703820ea2045c1132a06185408a8bcf011618cc02b83a50c1901760dc805902260172045c21b0926325202ec1430711012e02c81b8802f005c780403fa8b23bda00dc2d705b2006c6c7403d807a01e438787b6807b3dc4591401989ea0c441e981151d260f6428496bf0565005e0608423085204ec2fa85e9007a012c12980190226093ca358d55001600fc07d80170a1a10742f7803713f20ccc279805d06ce1f7422f89d717910176113819905aa15a42a183868097108c214813b0a1a107408985ef0bd200dc8e78c791a5e146433983050c6e19743a2844301960d9c22f8379044e0dea01ec0c1084610a409d850d083a044c2f785e90bea00dc01e91cf1a5e146431b865d0e8a0a0201ec1450226093ca358316806f17d401b826d06b100de089863b10ce00f40258dd10bde18ec02e81db2fb25cf43378037060d017601e85f5050201c2025c04b0832112cbf5404b8bde17d401e80050bea096409d403d8226012a01cc5ef0bd201742fa83590e8a00e408386370a3246fcbb589f9079251ac1aa8423011638140ad824926a200f40d6800f064d022e28787550771) (q (ReplayFast.packedGroup 6 0x7c02781690a061ccc07f836f00ca2b040b9849300ee2d94aec8845068236dc19c885f02922ae200fc1690a0601ec00f80ff00ca01dc420883d10ca20140af8abb0d26056c69783f92ba6591c55f401f802a007a03dc01f002a007c02781690a0603fc032807702e621045b2886502be2aec03d9223278a473a03dc57d004a247c305855b05a5007e0b48085010602ecaeb9223009e049c00f855d00f5007e0548503009e19ec041801f00e6210405d95d7103a127407184cf0a8a05da071c57d01c6049c4b5855d22f102a62048121015102ee281801f00e62104432867b009e1354172869c8153140c00f8073108221940af8ad3278a31e200fc0830cf6013c09381690a06091c07f801f107e212442987e1140202ec054812f0afa038c14382a50732290a097c169024203fa054c0a92bae019c44f9268803f091c2a2816901fe02a4041849d0cf6013c09385030e6615f400f858103a2038c09095d700ce227c97a933f24d104862ae94148107013c09381690a061ccc2be86a115a60cac23a886b108a01cc12380ff0a8a360c0bd8581054a0e94071807b1312102422997ce80e7140c10b8077109600e2027c503025e05d403983a11f7e210441e8849103a219440287e109a2057c24e804f0106091c50080ba8107020c5008af5007e1a4c0ad8d2f07f2574cb238b00810700e40418afe809f01cc0978503009e04840bbc03902e62c3a090c12f00e6013c281857d0a1e19ec0ba83a11f7e21243f08a01007e124c8bb404f848e02ec17c804f031501ce15981750a0615f410b8fbf1082207443284d102be12740bb807302fe038c4a7812f02ee00e433d88930afa143c0909565136105fe2818175042e3efc420886502be05dc039812f103a134424e867b112604fc8bc81c1037e04848e484291a4504860bb821702ea04bc33d8121010d05de2818175042e3efc420886502be2b4c0ba84930a06085c7df8841103a134424e812f0cf615f48bb851b0a1d04860908323085d020e349815b1a5e591c0414175825e20220b9c33d0df904be09781698a06064409b8547027e224c33d801900163d920afc32b08e9057600e867b02bd052615c8633265d013639b97330099028624f80a0828310f499e89110ab636840c394152a3100f601e80fc81432084417847081330fe4237401d8ac20074be8934f0016050203ec0571906124410d403d80fa10a401e806900c21524122403d9f0a01f4214804b1f5a052401e407d800a01a4030809904ae52d47d3806900c205742e1809907d61fa442787e50e9a01f421480711f0a19345bb91db1f4a3dec050842104e20c2c561415d813210a4034806100963eb40028257296905263268056813301a4214809900c201c425e94c71f5201a403081490009055e29295051b7616ccacf415180ae0b1c2488c0e828b10a401041418e7e08ca08dc0570536124c5ea40198ace1ba403c810d0235005e00b801880b7005c02d4131802e2e12094c0171739047e00b83d68233005c16f4115802e0a4a089c0170401043e00b83d08213005c0ee4103802e072207cc017078900be00b802e81e3005c1d640e9802e0e9a072c0170711038e00b8cb881b3005c1a740d7802e15e206ac01706e5034e00b8cc481a3005c18940cf802e0c0a063c01705fd030600b8cf6815b005c95d40a9802e0b3a04dc0170405022e00b8cac810f005c5944073802e2bea032c0171589014e00b8b5c8093005c597403f802e2c2a01cc017166d00de00b8cae806300c404283970262005c01b801b249a0f440638cdc806f240400880e28063005c00a80310082003401b9275231a038c1888bfd022e0044015c995005500de0188015004e49349948bfc804f005c02081150526009c1ec834d0152124c114403183622bf47c9805f022e53fc0a095b500924234a3e89371e21006e00b8119004d0026004908d1f26052400b8a0d00c600e47c98a950012423400d84291caa10740dc90950aee3fd47888e0716f212445ce401b941a3e4c54a80090062006c72a4031aeba423449c8ff51a521f943a68421215e425429e87712151006e00b80092eba3e4c5068a95211a01a4a5a8f110bba0a3c2fb4009884e224c54a8a0d00c600dc0dc80091d66113c22c801b007e3fd42138e550832108c84a80f9215e00c425c90a8807f005c0dc8a0d152a09bc2ee8065033a108c0fc803f049d006e00b81b9084e095c78884231c8207e45b9970a801328340318f931bea06c454a8e55112603a400482571e22067400d835b06d601ca004d6cd0dfe35943ce8009025a1d747904045802e01145b482bb0205011615f82bd02a90086022800b00423f5c21180950016075ca3e4021808a108c010800b16ce10740438053011626e406b408b9cee0c6489f4053808a108c010800b16ce10747e08e391f9203b4029964904ae0102043c0170252011202bc01702290116005804501363e4a022c021001601147c940218846008400b84f500c600941ea800b00ae03640728275015e1724254841d010e022c00a86eb015a1922057c017046e0c7416f80f10606047c120888901a9026e04d800b02d1026e7b88063032a011202fd08505ce1352022c0390b8a01140058e55084642340dc886f0fde1da4ab18d78808b002c7594039806e08248594037806e01e485940379f22) (ReplayFast.packedGroup 6 0xc32048c0911571016e14d8bd901262104432805a8127085c4258bce80b7016c2be869d06860422048c169179d016612b8058811f2acc0a28f9a810304748fe806480fb085c10982b280b32e2c02c829b00da2b4202dc503179d01665c5804100b22f5400e867b0a92395202cc05701b60a6a022c071028a022200bc4230832173400b805907ee03440409609063e516408d82a100ae011403c804b0262076c0db864d215d005e022805900b606e408a801680b7011403c825a808b01142118427049a016420c85cd00b60344b04815907ee02fc1b09125011d016e0228423084e0164042805b02c60acc5708adb224a151c04b95ea80b706e42118427049a01641f480010472016c08f8119019e1424057827480b700d40868c41056e2b9c61d85092bd50116211842700b20fa400a80450372016c0b18001047249d4087405b95b62b8400f8ae4808b015c00a8423084e093402c84190b9a0344a2c83f72c1202040ac818302360394892831f06c218cc022807100b63474347405988463a4c00e84190122016415b82b12efe0b1c042820b00fa07dc2aa89b3092e051c857407d872a152c162405988465dfc02c80910372015c2488423083201f40498c1680fb021402b84911d2600740498c1900fa1dd456c409383d2112c242848303d652aa02cc0910372015c24884231d2610642138bff03d205ac6058c0108b20162048c09108463a4c02080cf0832015c1749459003a043c08c800d0096109c1f482b117fe1244000816304de378c1908c3503d646cc38584f11806140422c95ea8123108c74980cf00ae0074087841902320b04048818f285e5dfc1cf40918a0224c2047d5eb0045023602b8ce91ab608ba045cc4918be10c462a408385c6396203ac0210229011615b8075056500860108041008a0074211808308d2158c0c640838be6108c022850d003a018c07580cb01f603dc04793fb1c021802010c0450a1a10a400e81b90016108c20e802128b20544b9c92ab02ae155425880cb08c501160418045249a108c28684290016008404f8a431f360d645b38f9b04de022c25a811c81174aac33b8e851e3e4062041c045249a1074a2c807d818e05440dc4075831e0ab40a181f6808b0114023c747003a4cc40c64045803a0ea402284230a1a007401d81c3037a22e433d87a90baa12d41a980bd016a4cc40a9824129cd0116286801d09ea308c60d8c01184a590c163403f803a00fca4b83a8807f00fc0de938d003a465caa480f9001100fe00e867a80770d641408041019241ca01bc49300ad000e001803b008a2e4401b8c0b06960f1a01bc03700061ef458682b303aa195a01bc08b01362e440698037007d011602b804509260ac2022c003007702745c889a9161200de036803a8007015c0228b91006e000c235816b2baa302c39581a5008e0afc03a89af160a326c107806d0696262c351853f02e221ac431813302561dec3b787d510a605bc36081e103b2052c07783b30a4501d639586852ffa1a5c58388610a7e0282023c1a50166011c0a182b2808b086c64c8adb172201b41a5803b86b200f2001c0030a1a13d401b8b91056200ec6428c9f0b7a2c1201dcc0b057e1cacbfe868516021a5c2488074800701040018b910076321413b8c8d2ffa2c0201dc1b900065dfc01b849102aa086c605854b01661cac34284f90d2e21ac3ea9301008e1554855400398162e4401b872b000600ecb8387090aaa012cbbf801d010650bc0ad8411011a11142218045044602e42c3826b019204e403e403b808e00ec643408d80961554b83845f0e120fdc1c84083aefe00dc3958b91010600ec10d8179011a055201dc2bf0075023601b8b910e56201c15981d50075020e5b18c651906201c580400397fe0104318803717225dfc395803b000620bc439801d04360d7c9344003aefe055401b86a30e5659fc24e91c902f202dc1d78687000500ee025977f092203140a7884d00760fa442d842d08c61dbc052820b01e500de5c8801d19620074587809102d600dc04685bd191d01165c8804501d2020c06a4091961e0234bfe8ca0810f10a400580211419020e09f8137012101d603a886880f70cd47e1407380362622033c33f01bd00d60ca83c11b5249d200dc01b07820e6401a927480cb19dc0d192ac809f01e454a401b80ca013c058801b009f0e641cd818c8037006c0338035009e4934013837c80cf49d400dc01b00ce0b841ab8093044a0dfa033c01b00ca3e6a00dc371069a461c926801b0362551406640658cf6013e00a804f073601763578741003a009406486ee809f0e6c02e874106e20d9413983ce809310f420480812f9e12ac14f40398ab6007401294190281007e281804f003e0194024849d096a01cc0338039010e5e1c03b4039803e0194024849d009e12d40398067042e1a1413194bf0926005401c406780ce062a039c2e5002a19ec26a40678d0a140c34d886b104e136c00a81d3297e091a024c0650a061ccc03d8067042e01cc03b8585234e14e40244067803e062c03d80650afa143c02781270a061ccc041947110d6209c46e8067002a19ec2ae889680f7019400f850310822194054807b03161a1400a8bbd048d02a6032857d003e143c0278503010e56ec041c0150cf627ea03dc0650afa007c28785030926005433d917680cb))) (q (ReplayFast.packedGroup 6 0x1ee411a879d0ece3b4402a82388027005c0048007002601e466589b9202d004e004804e801f0024a3e807a801b0b8c17580888013005c0068079001a002400780410aee001c09d400f80320026004800d00c6003c146825704de004c0ca8031028a045c02e83b71cfa079489293e12bad004e5b38007005a068c1d88235024a042c3cb879d0f421fb4805960f00a208ec11682fb0102016a006c009000e012c1268009001e001c13a8241001a410caa2801b002500367cd8afd178a045c008800d0055003e0048007009a00fc0208053001e04ec00c4053807e0104026807911da001c8468f11296900fe02680630012095c029807900c2045c06e81c7006200fa030c079010201840d8400f93320c246b4944300ca045caa0800f07c101861a6810280a7095c02680630012014c08b807904de01740e3803080bb52d4031807916ce001c09280ab200a46740e387a680a7095c026800900f2014a02dc00b00a752d41d8404d809a002400a9275063a243457e404d80121c3c16e404b89ea002c047403fa8fa41d2004c009028a0134821943123fa0dac02992f900960c8c01f81c1027a0f8c02b82c7181e54e4600404b80120134a18836b23fa410c0a2804b007e06440de81c1027a0f8c06389ad01e9014e004804d28620dac029803f027a0d4a029c009009a0db403f800701ae280c0da8009009a01fc2d68007197609d2026c009000e013402980790612006406e8f1080a701340048145000e0932026c00704ae00fc00a804d10be090413a80792a9203e471f404d801200fc0e08257028a013403c834d063a541c324404d801200fc0e081bd035200540038145022e01341ea83992aaa488c47d943507c6076c0888cd7058d013600481c1037a00540c8814500961c3caa4831d1172541c07a403f827e002638780088077172c0564009809a00ec004802703fe00fa01cc00700710136026947d04ae014a026c03b00c62d9c026908d00b60174177901080bb001c8ce83ab0456039c082405b80764234026806316ce001c02d9011012a0cb48ce405b8612465c1e483cb00ea097a026c0071cf100eebe6800728fa0ffc1338a0c8073099c13280fc800f016c003854900d200e401d814500f2531c01e82ed05c6109c1db90c1127e42f201dc03900b6001c03c824a8073016c0038f712315001e00b8f710a9251f4214805b00d200f41718039298e00ec0258549219a01341df9031012a1934003812904e23fe2026c42900b601a401e888d00965b6a01dc54920ae417449f905a8073016c214803b00f2152401c403b80b601a401e803b09ee013202dc7171ee201a401e870f05f900ee2a4947d0075013603488c900c100ee034806105e23c3201cc1cd296a332a00dc2ed02d9000e01b8633008201f400d84930566142401c80410afa0094001805b0cf642bc0a280088007124c159850900320d2c020807d000500e6020807d003200ec24982b30696142401c8003a916000a01cc03b09260acc284803700321eb41a5803906aa025c02280c3026a4a2419740398076124c159850900320d2c246804100fa00dc31987330afa00e435e8403131603c411f886103260e3434285b9040a14dca0a831a8073124c15985090696123401b8633009a00e414a8135131621ac43088630ef61ebc3df88ab03c20a5c14c823704ba0a4417b82c906ba38141544039806e15f4046823f002a00e406c95cb0441013624982b306961ccc03e84d31292588c1878015064900ee020807d006e18cc00dd1b50a12140c56d4019809a2e6c03384ff059a0174026803b003202140be805d158e00ec0268067010a0064103821d0252490441e88050926060400d80730396049c0a281af049a0c8cab08b9700ee2e3458c975a80ef04a4a17974f07f2574c5c9406780322e8202ec019174201345638b9b0fa22e7a026c03b249a01340ae83df2aca014e0208008809b00ecae880410032051433d800880332b1c00e801900060cec00a835902022b1c00c8003067600f400a8129009a058409686fd0595013600c8015158e000c19d8122803300745cd8129158e0054029806700ba2cec153812d092604fc5d4804d0a8e3c5400c889280bb014c669805c80b703243054053802a04a439b8ac7010a1adc5ca4049892601dc4228148806f2b4401b801d17b600dc029804880b301c40b0803c80932f2c02b83bb05d22b4419d805715921f6c4328049006e007402c829d16be2d844838b5b02d654e45ac4059806e0074568977f179e19ec0a281ce806f00dc5ea404981162b4401b833b00ae2b243ef87870122022c02c805b15a200dc19d8057042200e4024828b18990166568830100b1022e568833b00ae2b243ef8787003a022c0fa8c6306d23174aea9539189d022e00e8ad10676015c1c28331051231640b5953918a1016601b8c5e80930eec060828300ae01645c58491189a0124045409198b6059c5e7405b80b63182045c08b179d00de01b805a80a72f64bbb8bcf0a0e2f440a1875517a500de01b847701262f6201bc03717b2024c00a8b5703562f3a01bc037002a2d7c57986c3179d00de00a829b006e024439d85092daa0d2437e8849002a1f840538052806f00dc14d4097825a0d0c02240938126016e02d8bda812715f402c8b8b15a214241a18015010a04b4022834d0236) (q (ReplayFast.packedGroup 5 0xab4284800500820b340018761069609ec015800a800b002400082b3056a0ab42848023069a0d0c0228135058d000602b80010082001400c800700da028c57040078082003a000c0570012001c24980110002003401381f3002a08c4070400da24a0032003d125000d004627a800700222b9400f8ada8023015c00484f5001a0004003849303e600540428027028a04b400840078012015c006834d15c230e45f4820f0e62001a006c057001200040068737092601240148261050a0bd2006c01d15c1000600080270026449400b4007829a1a1c40f811280030024009800100520a140cd400180ae004c000872b224a0122000c00915c230e41a1803d000e00d400680e70001004e00480570026009c1a681450022028c0048ae11aea04b403980848027002402b80210052004c24982850035004e02b802515c22fa4194800d0026193400d402180ae0ae4043401d801230e461d809725120212005c01d0132063a004c00b023200840168079019e00bc004402d8042002c08c88b9019e00bc0384021801600b408c841d004222e4067801d023e03441e3402f8a0e031a005c02f00f2002a017c8b900190086010803680070a34001402d851a0c72015c703006d00a642f8036803b516401b400180023a6a00dc0011f4d005e0008f8e802700047d6401180023b7a007c0011c5900360008f84801700047c9400980023f82003c059011100060008007004a007408340078002001c00680390031001e00680010012001c00580290076010a006c0010082004c00b80790012065412a805e80170064000c2570022005c000947d00160b9c53f400b801242f417690b68003004400b8257001e0614006802d077e51f400b8009000e002c000808301f9002e00490fb05c64332000c017005600cc005801b0b8a08d43cd884f005e0b8c81c85fd0c3615ec000402f8066171411a879b109e005c00490b72062059430d806b000100b60058017005e0b8ca3e80070f72002400d802b1cb2433475a96cd005a1e72017c5cb000e00ba016c7670eba42dc75a816501ce01ba015c00920ae0b8c831401b80120ff2006c01104ae005ca3e800d001221c485b401184ae0024008801700f231c2008c06304ae005c009814500f20044016802b003500b60038e79296a352c1c5402b80c6005c03c8b6704ae00cc11a879d0fda21bc0088013077e01e400b806304ae423401584530fe608e2015c14522aa42345b38033046a1e744089157005608e43269590805703b411c401ba8fa4562008c01304ae005c0a280791a120044003801b1cf252d4a62838a8037095c0318017002601e45b3947d000e) (ReplayFast.packedGroup 0 0x1008e0022000c05700020ad439b82b300fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40286 : (runProg 6 (evenMask 217) (s40286,get4 s40286 0) p40286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h22 h26 h58 h76 h82 h86 h88 h90 h100 h102 h104 h106 h116 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s40286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,Z7338,(R u1 Z3 1)⟩,⟨(R u79 Z755 79),Z4712,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1787 u36 36),(R (R (R Z5366 u22 22) u86 86) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2727 113),Z6676,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3881,(R Z7518 u88 88),(R u100 Z180 100)⟩,⟨Z1064,Z4851,Z1064,Z1064⟩,⟨Z2022,(R Z5705 u124 124),Z2022,Z2022⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),(R Z6865 u104 104),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4166,Z7655,(R (R Z403 u88 88) u104 104)⟩,⟨Z1361,(R Z5004 u76 76),Z1361,Z1361⟩,⟨Z2252,Z5870,Z2252,Z2252⟩,⟨(R u63 Z3239 63),(R Z7068 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4456,(R Z7845 u58 58),(R u79 Z647 79)⟩,⟨Z1499,Z5179,Z1499,Z1499⟩,⟨Z2475,(R Z6359 u88 88),Z2475,Z2475⟩,⟨Z3451,(R (R Z7201 u58 58) u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,Z7393,(R u65 Z28 65)⟩,⟨(R u79 Z792 79),(R Z4745 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u102 Z2782 102),Z6737,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z239 65),Z4018,(R (R Z7550 u88 88) u104 104),(R u65 Z239 65)⟩,⟨Z1171,(R (R Z4887 u106 106) u124 124),Z1171,Z1171⟩,⟨Z2104,Z5742,Z2104,Z2104⟩,⟨(R (R Z3097 u52 52) u58 58),(R (R Z6916 u58 58) u82 82),(R (R Z3097 u52 52) u58 58),(R (R Z3097 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4228 u106 106),(R Z7684 u58 58),(R u65 Z450 65)⟩,⟨Z1393,(R (R Z5039 u76 76) u106 106),Z1393,Z1393⟩,⟨Z2318,(R Z6102 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3260 127),Z7102,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z695,Z4500,Z695,Z695⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5207 u22 22) u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2525 113),Z6434,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3498,(R Z7228 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R Z7443 u58 58),(R u65 Z62 65)⟩,⟨Z948,(R (R Z4768 u22 22) u86 86),Z948,Z948⟩,⟨(R u102 Z1901 102),(R (R (R Z5417 u22 22) u86 86) u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2847 127),Z6767,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,(R (R (R Z4060 u22 22) u76 76) u86 86),Z7582,Z300⟩,⟨Z1202,(R Z4915 u76 76),Z1202,Z1202⟩,⟨Z2141,Z5825,Z2141,Z2141⟩,⟨(R Z3198 u58 58),(R Z6975 u104 104),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z4296 u22 22) u86 86),(R Z7740 u58 58),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1409 26),(R (R Z5075 u22 22) u86 86),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2355,(R Z6166 u58 58),Z2355,Z2355⟩,⟨(R u127 Z3294 127),Z7122,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z716,Z4636,Z716,Z716⟩,⟨Z1628,(R Z5308 u124 124),Z1628,Z1628⟩,⟨Z2541,(R Z6566 u58 58),Z2541,Z2541⟩,⟨Z3566,(R Z7255 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R Z7501 u88 88),(R u65 Z128 65)⟩,⟨Z976,(R (R Z4793 u22 22) u86 86),Z976,Z976⟩,⟨(R (R u102 Z1972 102) u104 104),Z5505,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u49 Z2932 49),Z6819,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,(R (R Z4116 u76 76) u124 124),(R Z7629 u58 58),Z353⟩,⟨(R u26 Z1289 26),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2218,(R Z5843 u106 106),Z2218,Z2218⟩,⟨Z3218,(R Z7040 u82 82),Z3218,Z3218⟩⟩,⟨⟨Z580,Z4348,(R Z7786 u58 58),Z580⟩,⟨Z1465,Z5101,Z1465,Z1465⟩,⟨(R u102 Z2388 102),(R (R Z6232 u58 58) u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3372,Z7158,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z735 15),(R Z4672 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5344 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6628 u58 58),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3619,(R (R Z7286 u58 58) u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3684,Z7348,(R u1 Z8 1)⟩,⟨(R u15 Z760 15),(R Z4722 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1796 100),(R (R Z5370 u22 22) u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2738 113),Z6696,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R Z7526 u88 88),(R u1 Z200 1)⟩,⟨(R Z1074 u86 86),Z4855,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2028 u104 104),Z5728,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3037 63),(R Z6877 u58 58),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4174,Z7662,(R u1 Z408 1)⟩,⟨Z1369,(R Z5008 u76 76),Z1369,Z1369⟩,⟨Z2261,(R Z6003 u104 104),Z2261,Z2261⟩,⟨(R u127 Z3248 127),(R Z7083 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4464 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1504,Z5189,Z1504,Z1504⟩,⟨Z2479,(R (R Z6398 u58 58) u88 88),Z2479,Z2479⟩,⟨Z3458,(R (R Z7206 u82 82) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3724,(R Z7406 u88 88),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4749 u76 76) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5404 u22 22) u86 86),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u102 Z2793 102),(R Z6747 u58 58),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4026,(R (R Z7556 u58 58) u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R Z4896 u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2109,(R Z5748 u124 124),Z2109,Z2109⟩,⟨(R u127 Z3151 127),(R Z6948 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z460,(R (R Z4264 u22 22) u86 86),(R Z7696 u58 58),Z460⟩,⟨(R u26 Z1397 26),(R Z5044 u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2330,Z6122,Z2330,Z2330⟩,⟨(R u63 Z3265 63),Z7109,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z703,Z4510,Z703,Z703⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5251 u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2529 113),(R Z6490 u58 58),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3517,(R Z7232 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R Z7469 u104 104),(R u65 Z70 65)⟩,⟨Z960,Z4776,Z960,Z960⟩,⟨Z1923,Z5460,Z1923,Z1923⟩,⟨Z2855,(R Z6794 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z318 15),(R Z4076 u76 76),(R Z7590 u104 104),(R u15 Z318 15)⟩,⟨Z1235,(R Z4924 u76 76),Z1235,Z1235⟩,⟨Z2149,Z5829,Z2149,Z2149⟩,⟨(R Z3202 u58 58),Z6982,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4300 u22 22) u86 86),(R Z7749 u104 104),(R u15 Z513 15)⟩,⟨Z1413,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1413,Z1413⟩,⟨Z2364,(R (R Z6178 u82 82) u88 88),Z2364,Z2364⟩,⟨(R Z3316 u124 124),(R Z7127 u58 58),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z720,(R Z4644 u124 124),Z720,Z720⟩,⟨Z1644,(R (R Z5315 u22 22) u86 86),Z1644,Z1644⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6575 u104 104),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3575,(R Z7263 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3862,(R (R Z7505 u88 88) u104 104),Z141⟩,⟨Z984,(R (R (R Z4797 u22 22) u86 86) u124 124),Z984,Z984⟩,⟨(R (R u102 Z1976 102) u104 104),Z5604,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2947 113),Z6827,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z366,(R (R Z4126 u22 22) u86 86),(R Z7636 u104 104),Z366⟩,⟨(R u26 Z1294 26),(R Z4953 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2230,(R Z5849 u106 106),Z2230,Z2230⟩,⟨Z3222,(R (R Z7046 u82 82) u104 104),Z3222,Z3222⟩⟩,⟨⟨Z587,(R Z4364 u124 124),(R (R Z7802 u58 58) u104 104),Z587⟩,⟨Z1471,Z5145,Z1471,Z1471⟩,⟨(R Z2397 u106 106),Z6280,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3380,(R Z7166 u58 58),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),Z4682,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,(R (R Z5348 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u116 (R u100 Z2679 100) 116),(R Z6635 u104 104),(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3635,(R Z7307 u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3694,(R Z7361 u58 58),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R Z4733 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1800 100),(R (R Z5391 u22 22) u86 86),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2745 113),Z6719,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3980,(R Z7534 u88 88),(R u65 Z221 65)⟩,⟨Z1132,(R Z4876 u106 106),Z1132,Z1132⟩,⟨Z2040,(R Z5732 u106 106),Z2040,Z2040⟩,⟨(R u127 Z3062 127),Z6890,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4184 u124 124),(R (R Z7672 u58 58) u104 104),(R u1 Z426 1)⟩,⟨Z1376,(R (R Z5029 u76 76) u106 106),Z1376,Z1376⟩,⟨Z2295,(R Z6028 u58 58),Z2295,Z2295⟩,⟨(R u127 Z3252 127),(R Z7089 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z671,Z4484,Z671,Z671⟩,⟨(R u26 Z1512 26),(R (R Z5197 u22 22) u86 86),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2503,Z6406,Z2503,Z2503⟩,⟨Z3464,(R (R Z7213 u82 82) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,Z7413,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4753,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1886,(R (R Z5409 u22 22) u86 86),Z1886,Z1886⟩,⟨(R u63 Z2814 63),(R Z6753 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z275,Z4034,(R (R Z7563 u58 58) u88 88),Z275⟩,⟨Z1188,(R Z4901 u124 124),Z1188,Z1188⟩,⟨(R Z2130 u106 106),(R Z5752 u124 124),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3162 127),(R Z6955 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4272 u22 22) u86 86),(R Z7722 u58 58),(R u26 Z473 26)⟩,⟨Z1401,(R Z5051 u76 76),Z1401,Z1401⟩,⟨Z2344,(R Z6143 u104 104),Z2344,Z2344⟩,⟨(R u63 Z3269 63),Z7113,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z707,Z4538,Z707,Z707⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5267,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),Z6514,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3542,(R (R Z7241 u82 82) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R Z7485 u58 58),(R u1 Z91 1)⟩,⟨Z966,(R Z4782 u124 124),Z966,Z966⟩,⟨(R u102 Z1958 102),Z5487,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2880 u52 52),(R Z6801 u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4096 u76 76) u106 106),(R Z7604 u58 58),(R u79 Z334 79)⟩,⟨Z1274,(R (R (R Z4937 u22 22) u76 76) u86 86),Z1274,Z1274⟩,⟨(R Z2159 u58 58),(R Z5833 u124 124),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3210,(R Z7000 u58 58),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4304 u22 22) u86 86),Z7759,(R u15 Z531 15)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z5085 u22 22) u86 86),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R Z2372 u38 38),(R Z6190 u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3321,(R Z7138 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z726 15),(R Z4652 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1655,(R (R Z5321 u22 22) u86 86),Z1655,Z1655⟩,⟨(R u113 Z2573 113),(R Z6599 u58 58),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3591,(R (R Z7272 u82 82) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3868,(R Z7510 u88 88),(R Z164 u36 36)⟩,⟨(R u116 Z1006 116),(R Z4811 u124 124),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1983,Z5640,Z1983,Z1983⟩,⟨(R u113 Z2956 113),(R Z6838 u58 58),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z375,Z4138,Z7643,Z375⟩,⟨(R u26 Z1302 26),(R Z4963 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2240,Z5856,Z2240,Z2240⟩,⟨Z3226,(R (R Z7052 u58 58) u82 82),Z3226,Z3226⟩⟩,⟨⟨Z591,Z4426,(R Z7814 u58 58),Z591⟩,⟨Z1481,Z5168,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6323 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3399,(R Z7176 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z747 79),Z4692,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1736 u36 36),(R (R Z5352 u22 22) u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u116 Z2686 116),(R (R Z6651 u58 58) u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3642,(R Z7315 u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R Z7387 u58 58),(R u65 Z24 65)⟩,⟨(R u15 Z768 15),(R Z4739 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5396 u22 22) u86 86),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6730 u58 58),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3998,(R Z7542 u88 88),(R u65 Z232 65)⟩,⟨Z1154,(R Z4883 u106 106),Z1154,Z1154⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5736 u106 106) u124 124),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z3093 u52 52) u58 58),(R Z6900 u58 58),(R (R Z3093 u52 52) u58 58),(R (R Z3093 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4191 u22 22) u86 86),(R Z7677 u58 58),(R u65 Z441 65)⟩,⟨Z1388,(R Z5033 u76 76),Z1388,Z1388⟩,⟨Z2313,(R Z6075 u104 104),Z2313,Z2313⟩,⟨(R u127 Z3256 127),(R (R Z7094 u58 58) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z691,Z4492,Z691,Z691⟩,⟨Z1529,(R (R Z5203 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u49 Z2510 49),(R Z6423 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3489,(R (R Z7220 u82 82) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,Z7424,(R u1 Z42 1)⟩,⟨Z922,(R Z4761 u106 106),Z922,Z922⟩,⟨(R Z1896 u38 38),(R (R (R Z5413 u22 22) u86 86) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2837 127),(R Z6762 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z286 102),Z4046,(R Z7571 u104 104),(R u102 Z286 102)⟩,⟨Z1192,(R Z4906 u76 76),Z1192,Z1192⟩,⟨Z2135,(R Z5820 u106 106),Z2135,Z2135⟩,⟨(R u127 Z3166 127),(R Z6970 u58 58),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z481,(R (R (R Z4288 u22 22) u86 86) u106 106),(R Z7729 u58 58),Z481⟩,⟨(R u26 Z1405 26),(R (R Z5057 u22 22) u86 86),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2349,Z6152,Z2349,Z2349⟩,⟨(R u63 Z3273 63),Z7118,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z711,Z4628,Z711,Z711⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5294 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6544 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3547,(R (R Z7250 u82 82) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R (R Z7494 u88 88) u104 104),(R u65 Z116 65)⟩,⟨Z971,(R (R Z4787 u22 22) u86 86),Z971,Z971⟩,⟨(R u102 Z1968 102),Z5498,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u116 Z2886 116),Z6808,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4106 u76 76),(R (R Z7617 u58 58) u104 104),(R u79 Z343 79)⟩,⟨(R Z1283 u90 90),(R (R (R Z4944 u22 22) u76 76) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2211,(R Z5838 u106 106),Z2211,Z2211⟩,⟨Z3214,(R Z7018 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4312 u22 22) u86 86),(R Z7768 u58 58),(R u79 Z556 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z5094,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2378,(R Z6216 u82 82),Z2378,Z2378⟩,⟨Z3352,(R Z7153 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z731 15),(R Z4660 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5325 u22 22) u86 86) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6610,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3615,(R Z7278 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z173,Z3876,(R Z7514 u88 88),Z173⟩,⟨(R Z1044 u22 22),(R Z4836 u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2003,Z5684,Z2003,Z2003⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6847 u58 58),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z390,Z4158,Z7648,Z390⟩,⟨(R (R u26 Z1314 26) u58 58),(R Z4987 u76 76),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨Z2245,Z5863,Z2245,Z2245⟩,⟨(R u63 Z3232 63),(R Z7061 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4446,(R (R Z7829 u58 58) u104 104),(R u15 Z634 15)⟩,⟨Z1494,(R Z5174 u106 106),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6346 u58 58),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3434,(R (R Z7188 u82 82) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z751 79),Z4700,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,(R (R Z5360 u22 22) u86 86),Z1765,Z1765⟩,⟨Z2700,Z6660,Z2700,Z2700⟩,⟨Z3649,Z7322,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,(R Z7342 u58 58),(R u1 Z4 1)⟩,⟨(R u79 Z757 79),(R Z4714 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1788 u36 36),(R (R Z5367 u22 22) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2731 113),Z6682,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3882,(R Z7520 u88 88),(R u100 Z183 100)⟩,⟨(R Z1070 u86 86),(R Z4852 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2024 u104 104),(R Z5725 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3018,(R (R Z6868 u58 58) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4168,Z7658,(R (R Z404 u88 88) u104 104)⟩,⟨Z1362,(R (R Z5005 u76 76) u106 106),Z1362,Z1362⟩,⟨Z2254,(R Z5962 u82 82),Z2254,Z2254⟩,⟨(R u63 Z3241 63),Z7071,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4458,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,Z5183,Z1500,Z1500⟩,⟨Z2476,(R Z6362 u88 88),Z2476,Z2476⟩,⟨Z3452,(R (R Z7202 u82 82) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R Z7399 u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z793 79),(R Z4746 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R (R (R Z5401 u22 22) u86 86) u106 106) u124 124),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u102 Z2787 102),Z6738,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z244,Z4020,(R (R (R Z7551 u58 58) u88 88) u104 104),Z244⟩,⟨Z1174,(R Z4888 u106 106),Z1174,Z1174⟩,⟨Z2105,Z5743,Z2105,Z2105⟩,⟨(R u63 Z3127 63),(R Z6925 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4232,(R Z7687 u58 58),(R u65 Z452 65)⟩,⟨Z1394,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1394,Z1394⟩,⟨Z2319,Z6110,Z2319,Z2319⟩,⟨(R u127 Z3261 127),(R Z7106 u58 58),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z696,Z4502,Z696,Z696⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5215 u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2526 113),(R Z6446 u58 58),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3500,(R Z7229 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,Z7445,(R u65 Z63 65)⟩,⟨Z949,Z4771,Z949,Z949⟩,⟨(R u102 Z1905 102),(R Z5441 u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2849 127),Z6768,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4070 u76 76),Z7583,(R u15 Z308 15)⟩,⟨(R Z1203 u22 22),(R Z4917 u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2143,(R Z5826 u124 124),Z2143,Z2143⟩,⟨(R Z3199 u58 58),Z6977,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4297 u22 22) u86 86),(R Z7741 u104 104),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1410 26),(R (R Z5076 u22 22) u86 86),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2358,(R Z6167 u58 58),Z2358,Z2358⟩,⟨(R u127 Z3298 127),Z7123,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z717,Z4638,Z717,Z717⟩,⟨Z1629,(R Z5310 u124 124),Z1629,Z1629⟩,⟨(R u49 Z2547 49),(R Z6567 u58 58),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3570,(R (R Z7256 u58 58) u82 82),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R Z7502 u88 88),(R u65 Z129 65)⟩,⟨Z978,(R (R Z4794 u22 22) u86 86),Z978,Z978⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5508 u124 124),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2940 113),(R Z6822 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z356,(R Z4120 u76 76),(R Z7632 u58 58),Z356⟩,⟨(R u26 Z1290 26),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2219,(R Z5844 u106 106),Z2219,Z2219⟩,⟨Z3219,(R Z7041 u82 82),Z3219,Z3219⟩⟩,⟨⟨Z581,Z4352,Z7787,Z581⟩,⟨Z1467,Z5140,Z1467,Z1467⟩,⟨(R u102 Z2389 102),Z6242,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3373,(R Z7162 u58 58),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z737 15),Z4674,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6631 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3620,(R (R Z7289 u58 58) u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R Z7352 u58 58),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),(R Z4724 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1797 100),(R (R (R Z5371 u22 22) u86 86) u124 124),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2739 113),(R Z6700 u58 58),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z3910 u22 22) u86 86),(R Z7527 u88 88),(R u1 Z201 1)⟩,⟨Z1075,Z4856,Z1075,Z1075⟩,⟨Z2029,Z5729,Z2029,Z2029⟩,⟨(R u127 Z3056 127),(R Z6883 u58 58),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4176,(R Z7666 u58 58),(R u1 Z411 1)⟩,⟨Z1370,(R Z5009 u76 76),Z1370,Z1370⟩,⟨(R Z2264 u36 36),Z6016,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u127 Z3249 127),(R Z7084 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4468,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1506 26),(R (R Z5193 u22 22) u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2492,(R (R Z6399 u58 58) u88 88),Z2492,Z2492⟩,⟨Z3460,(R (R Z7207 u82 82) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,(R Z7407 u88 88),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4750 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5405 u22 22) u86 86),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u102 Z2796 102),(R Z6748 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4028,(R Z7557 u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),Z4897,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2121,Z5749,Z2121,Z2121⟩,⟨(R u127 Z3152 127),(R Z6949 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z463,(R (R Z4266 u22 22) u86 86),(R Z7713 u104 104),Z463⟩,⟨(R u26 Z1398 26),(R (R Z5045 u76 76) u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2339,Z6123,Z2339,Z2339⟩,⟨(R u63 Z3266 63),Z7110,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z704,Z4512,Z704,Z704⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5261 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z6494,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3519,(R Z7233 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3765,Z7479,(R Z87 u82 82)⟩,⟨Z961,(R Z4777 u106 106),Z961,Z961⟩,⟨(R u102 Z1955 102),(R Z5462 u124 124),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2859,(R Z6795 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z320 15),(R Z4078 u76 76),Z7592,(R u15 Z320 15)⟩,⟨(R u26 Z1236 26),(R (R Z4930 u76 76) u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2151,(R Z5830 u124 124),Z2151,Z2151⟩,⟨(R Z3203 u58 58),(R Z6985 u104 104),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4301 u22 22) u86 86),(R Z7752 u104 104),(R u15 Z517 15)⟩,⟨Z1414,(R (R Z5082 u22 22) u86 86),Z1414,Z1414⟩,⟨Z2367,(R Z6182 u82 82),Z2367,Z2367⟩,⟨Z3317,(R Z7130 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z721,Z4646,Z721,Z721⟩,⟨Z1645,(R (R Z5316 u22 22) u86 86),Z1645,Z1645⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6587,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3578,(R (R Z7265 u82 82) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z146,Z3863,(R Z7506 u88 88),Z146⟩,⟨Z987,(R (R Z4798 u22 22) u86 86),Z987,Z987⟩,⟨Z1977,(R Z5606 u124 124),Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R Z6828 u58 58),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z369,(R (R Z4127 u22 22) u86 86),Z7638,Z369⟩,⟨(R u26 Z1296 26),(R Z4955 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2236,(R (R Z5850 u106 106) u124 124),Z2236,Z2236⟩,⟨Z3223,(R Z7047 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z588,Z4368,(R Z7807 u58 58),Z588⟩,⟨Z1478,(R Z5165 u106 106),Z1478,Z1478⟩,⟨Z2401,(R Z6290 u58 58),Z2401,Z2401⟩,⟨Z3392,(R Z7169 u58 58),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z744 79),Z4684,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5349 u22 22) u86 86),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u116 Z2680 116),(R Z6639 u104 104),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3637,(R Z7308 u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R Z7378 u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1808,(R (R Z5393 u22 22) u86 86),Z1808,Z1808⟩,⟨Z2750,Z6721,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z3986 u22 22) u86 86),(R Z7535 u88 88),(R u65 Z225 65)⟩,⟨Z1141,Z4878,Z1141,Z1141⟩,⟨Z2050,(R Z5733 u106 106),Z2050,Z2050⟩,⟨(R u127 Z3063 127),Z6891,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4186,Z7673,(R u65 Z434 65)⟩,⟨Z1381,(R Z5030 u76 76),Z1381,Z1381⟩,⟨Z2300,Z6030,Z2300,Z2300⟩,⟨(R u127 Z3253 127),(R Z7090 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,(R Z4486 u106 106),Z688,Z688⟩,⟨(R u26 Z1513 26),(R (R Z5200 u22 22) u86 86),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2504 u104 104),Z6410,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3465,(R (R (R Z7214 u58 58) u82 82) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R Z7416 u104 104),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4755,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1892 u38 38),(R (R (R Z5410 u22 22) u86 86) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2815 63),(R Z6754 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z277 102),Z4036,(R (R Z7566 u58 58) u88 88),(R u102 Z277 102)⟩,⟨Z1189,Z4902,Z1189,Z1189⟩,⟨(R Z2131 u106 106),(R Z5817 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3163 127),(R (R Z6958 u58 58) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z474,(R (R Z4282 u22 22) u86 86),Z7723,Z474⟩,⟨Z1402,(R (R Z5052 u76 76) u124 124),Z1402,Z1402⟩,⟨Z2345,Z6146,Z2345,Z2345⟩,⟨(R u63 Z3270 63),Z7114,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z708,(R Z4546 u124 124),Z708,Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5285 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),Z6516,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3543,(R Z7243 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R Z7489 u88 88),(R u1 Z92 1)⟩,⟨Z967,Z4783,Z967,Z967⟩,⟨(R u102 Z1959 102),(R Z5491 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2881 u52 52),(R Z6802 u88 88),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4098 u76 76),Z7607,(R u79 Z335 79)⟩,⟨Z1277,(R (R (R Z4939 u22 22) u76 76) u86 86),Z1277,Z1277⟩,⟨Z2189,Z5834,Z2189,Z2189⟩,⟨Z3211,(R Z7008 u58 58),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4306 u22 22) u86 86) u124 124),Z7761,(R u79 Z550 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z5086 u22 22) u86 86) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R Z2373 u38 38),(R (R Z6207 u82 82) u104 104),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3324,(R Z7144 u58 58),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z727 15),(R Z4654 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1656 u88 88),(R (R Z5322 u22 22) u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2575 113),(R Z6600 u58 58),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3596,(R (R Z7273 u82 82) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3873,(R (R Z7511 u58 58) u88 88),(R Z165 u36 36)⟩,⟨(R u116 Z1016 116),Z4812,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1989,Z5643,Z1989,Z1989⟩,⟨(R u113 Z2958 113),(R Z6841 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z377,Z4140,(R Z7645 u104 104),Z377⟩,⟨(R u26 Z1305 26),(R (R Z4964 u76 76) u124 124),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2241,Z5857,Z2241,Z2241⟩,⟨Z3227,Z7053,Z3227,Z3227⟩⟩,⟨⟨Z618,Z4438,(R (R Z7822 u58 58) u104 104),Z618⟩,⟨Z1482,Z5169,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6330,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,(R (R Z7181 u82 82) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z748 79),Z4694,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1737 u38 38),(R (R (R Z5356 u22 22) u86 86) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R u100 Z2689 100) 116),(R (R Z6652 u58 58) u104 104),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3644,(R Z7316 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,Z7388,(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R Z4740 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1848 100),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6731 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z4000,(R (R Z7545 u58 58) u88 88),(R u65 Z233 65)⟩,⟨Z1155,(R Z4884 u106 106),Z1155,Z1155⟩,⟨(R (R Z2056 u36 36) u38 38),Z5738,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z3094 u58 58),(R Z6905 u82 82),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4192 u22 22) u86 86),Z7678,(R u65 Z446 65)⟩,⟨Z1389,(R (R Z5034 u76 76) u124 124),Z1389,Z1389⟩,⟨Z2315,Z6082,Z2315,Z2315⟩,⟨(R u127 Z3257 127),Z7095,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,Z4494,Z692,Z692⟩,⟨Z1530,(R (R Z5204 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u49 Z2514 49),Z6428,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3491,(R Z7222 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R Z7427 u104 104),(R u1 Z43 1)⟩,⟨Z938,Z4764,Z938,Z938⟩,⟨Z1897,(R (R Z5414 u22 22) u86 86),Z1897,Z1897⟩,⟨(R u127 Z2840 127),(R (R Z6763 u58 58) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4048,(R Z7577 u58 58),(R u102 Z288 102)⟩,⟨Z1199,(R Z4908 u76 76),Z1199,Z1199⟩,⟨Z2137,(R (R Z5821 u106 106) u124 124),Z2137,Z2137⟩,⟨Z3175,Z6971,Z3175,Z3175⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4290 u22 22) u86 86),(R Z7734 u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1406 26),Z5061,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2351,Z6154,Z2351,Z2351⟩,⟨(R u63 Z3274 63),Z7119,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z712,Z4630,Z712,Z712⟩,⟨Z1606,(R Z5295 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2538 113),Z6548,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3550,(R Z7251 u82 82),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R Z7495 u88 88),(R u65 Z117 65)⟩,⟨Z972,(R (R Z4788 u22 22) u86 86),Z972,Z972⟩,⟨(R u102 Z1969 102),Z5499,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u116 Z2896 116),(R Z6811 u104 104),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4108 u76 76),Z7618,(R u79 Z344 79)⟩,⟨(R Z1285 u90 90),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2212,(R Z5839 u106 106),Z2212,Z2212⟩,⟨Z3215,(R (R Z7021 u58 58) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z557 79),Z4320,(R Z7775 u58 58),(R u79 Z557 79)⟩,⟨Z1447,Z5096,Z1447,Z1447⟩,⟨(R u102 Z2382 102),(R Z6220 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3353,(R Z7154 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z732 15),(R Z4662 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5326 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6612,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3616,(R Z7279 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3878,(R (R Z7515 u88 88) u104 104),(R u100 Z174 100)⟩,⟨(R Z1046 u22 22),(R Z4842 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2015,(R Z5688 u106 106),Z2015,Z2015⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R Z6855 u58 58),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R Z400 u88 88),Z4160,Z7650,(R Z400 u88 88)⟩,⟨Z1341,(R Z4988 u76 76),Z1341,Z1341⟩,⟨Z2246,(R Z5864 u124 124),Z2246,Z2246⟩,⟨(R u63 Z3233 63),Z7063,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z643,Z4448,(R (R Z7832 u58 58) u104 104),Z643⟩,⟨Z1495,(R Z5175 u106 106),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6350 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3437,(R Z7190 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z752 79),(R Z4704 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1782,(R (R (R Z5361 u22 22) u86 86) u124 124),Z1782,Z1782⟩,⟨(R u49 Z2706 49),(R Z6669 u58 58),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3651,(R Z7331 u58 58),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,Z7343,(R u1 Z5 1)⟩,⟨Z758,(R Z4716 u124 124),Z758,Z758⟩,⟨(R Z1789 u36 36),(R (R Z5368 u22 22) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2732 113),(R Z6686 u58 58),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3883,(R (R Z7521 u58 58) u88 88),(R u100 Z186 100)⟩,⟨(R Z1071 u86 86),Z4853,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2025 u104 104),Z5726,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3024 63),(R Z6873 u58 58),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4170,(R Z7659 u58 58),(R (R Z405 u88 88) u104 104)⟩,⟨Z1364,(R Z5006 u76 76),Z1364,Z1364⟩,⟨Z2255,(R Z5974 u88 88),Z2255,Z2255⟩,⟨(R u63 Z3242 63),(R Z7081 u58 58),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4460,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1501 26),Z5186,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2477,(R Z6382 u88 88),Z2477,Z2477⟩,⟨Z3454,(R (R Z7203 u82 82) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R Z7400 u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z794 79),(R Z4747 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1859 100),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2790,(R Z6741 u104 104),Z2790,Z2790⟩⟩,⟨⟨Z247,(R Z4022 u106 106),(R Z7552 u88 88),Z247⟩,⟨(R Z1176 u88 88),(R Z4892 u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2107,(R Z5745 u124 124),Z2107,Z2107⟩,⟨(R u63 Z3128 63),(R Z6932 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z455,(R (R Z4254 u22 22) u86 86),(R Z7690 u104 104),Z455⟩,⟨(R u26 Z1395 26),(R Z5042 u76 76),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2326,Z6118,Z2326,Z2326⟩,⟨(R u127 Z3263 127),Z7107,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z697,Z4504,Z697,Z697⟩,⟨(R Z1549 u90 90),Z5236,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2527 113),(R Z6447 u58 58),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3501,(R Z7230 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R Z7446 u104 104),(R u65 Z66 65)⟩,⟨Z950,Z4772,Z950,Z950⟩,⟨(R u102 Z1906 102),(R Z5447 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2850 127),(R Z6772 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4072 u76 76),Z7584,(R u15 Z309 15)⟩,⟨(R Z1204 u22 22),(R Z4918 u76 76),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2145,Z5827,Z2145,Z2145⟩,⟨(R Z3200 u58 58),Z6978,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z4298 u22 22) u86 86),Z7743,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1411,(R (R Z5077 u22 22) u86 86),Z1411,Z1411⟩,⟨Z2360,(R Z6168 u58 58),Z2360,Z2360⟩,⟨(R u127 Z3299 127),Z7124,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z718,Z4640,Z718,Z718⟩,⟨Z1630,Z5311,Z1630,Z1630⟩,⟨(R u49 Z2548 49),(R Z6568 u58 58),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3572,(R (R Z7258 u82 82) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R Z7503 u88 88),(R u65 Z130 65)⟩,⟨Z981,(R (R Z4795 u22 22) u86 86),Z981,Z981⟩,⟨(R (R u102 Z1974 102) u104 104),Z5600,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2943 113),Z6824,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z359,Z4124,Z7633,Z359⟩,⟨(R u26 Z1291 26),(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2223,(R Z5846 u106 106),Z2223,Z2223⟩,⟨Z3220,(R Z7042 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z585,Z4356,(R Z7793 u58 58),Z585⟩,⟨Z1469,(R Z5141 u106 106),Z1469,Z1469⟩,⟨Z2390,Z6246,Z2390,Z2390⟩,⟨Z3375,Z7163,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z741 15),Z4676,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5346 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6632 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3632,(R (R Z7292 u58 58) u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R Z7355 u104 104),(R u1 Z18 1)⟩,⟨(R u15 Z762 15),Z4728,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1798 100),(R (R Z5372 u22 22) u86 86),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2743 113),(R Z6712 u58 58),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z212 1),(R Z3976 u76 76),(R (R Z7530 u58 58) u88 88),(R u1 Z212 1)⟩,⟨Z1129,(R Z4857 u124 124),Z1129,Z1129⟩,⟨Z2038,(R Z5730 u124 124),Z2038,Z2038⟩,⟨(R u127 Z3057 127),(R Z6887 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4178,(R Z7668 u104 104),(R u1 Z414 1)⟩,⟨Z1371,(R (R Z5010 u76 76) u124 124),Z1371,Z1371⟩,⟨(R u100 Z2273 100),(R Z6025 u58 58),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u127 Z3250 127),(R Z7085 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4470,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1507 26),(R (R Z5195 u22 22) u86 86),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2501 u104 104),(R (R Z6400 u58 58) u88 88),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3462,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3726,(R (R Z7410 u58 58) u88 88),Z35⟩,⟨(R u49 (R u1 Z830 1) 49),Z4751,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R (R (R Z5406 u22 22) u86 86) u124 124),Z1871,Z1871⟩,⟨(R Z2801 u86 86),(R (R Z6750 u82 82) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4030,(R Z7559 u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨Z1181,(R Z4899 u124 124),Z1181,Z1181⟩,⟨Z2122,(R Z5750 u124 124),Z2122,Z2122⟩,⟨(R u127 Z3153 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4268 u22 22) u86 86),(R (R Z7717 u58 58) u104 104),(R u26 Z471 26)⟩,⟨Z1399,(R Z5047 u76 76),Z1399,Z1399⟩,⟨Z2342,Z6126,Z2342,Z2342⟩,⟨(R u63 Z3267 63),(R Z7111 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z705,Z4522,Z705,Z705⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5264,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z6499,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3524,(R Z7236 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3810,Z7481,Z88⟩,⟨Z964,Z4780,Z964,Z964⟩,⟨(R u102 Z1956 102),Z5484,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2875,(R Z6796 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u79 Z328 79),(R Z4090 u76 76),Z7595,(R u79 Z328 79)⟩,⟨(R u26 Z1241 26),(R Z4933 u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2154,Z5831,Z2154,Z2154⟩,⟨Z3208,(R Z6994 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4302 u22 22) u86 86),(R (R Z7753 u58 58) u104 104),(R u15 Z518 15)⟩,⟨Z1425,(R (R Z5083 u22 22) u86 86),Z1425,Z1425⟩,⟨(R Z2369 u38 38),(R Z6184 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3318,Z7132,Z3318,Z3318⟩⟩,⟨⟨Z722,Z4648,Z722,Z722⟩,⟨(R Z1653 u88 88),(R (R Z5319 u22 22) u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6588,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3579,(R Z7267 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z158,Z3864,(R Z7507 u88 88),Z158⟩,⟨Z1004,(R Z4806 u106 106),Z1004,Z1004⟩,⟨Z1978,(R Z5630 u124 124),Z1978,Z1978⟩,⟨(R u113 Z2953 113),Z6829,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z372,(R (R Z4128 u22 22) u86 86),Z7641,Z372⟩,⟨(R u26 Z1299 26),(R Z4960 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2237,Z5853,Z2237,Z2237⟩,⟨Z3224,(R Z7048 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z589,Z4422,Z7808,Z589⟩,⟨Z1479,Z5166,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6310,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3395,(R Z7172 u58 58),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),(R Z4688 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5350 u22 22) u86 86) u124 124),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u116 (R u100 Z2683 100) 116),(R Z6640 u104 104),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3639,(R Z7309 u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3701,(R Z7379 u104 104),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),(R Z4736 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,(R (R Z5394 u22 22) u86 86),Z1817,Z1817⟩,⟨Z2753,Z6726,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3988 u22 22) u86 86),(R (R Z7538 u58 58) u88 88),(R u65 Z226 65)⟩,⟨Z1142,(R Z4881 u124 124),Z1142,Z1142⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5734 u106 106),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z3068 u124 124),(R Z6894 u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4188,Z7674,(R u65 Z437 65)⟩,⟨Z1382,(R Z5031 u76 76),Z1382,Z1382⟩,⟨Z2301,(R Z6034 u82 82),Z2301,Z2301⟩,⟨(R u127 Z3254 127),(R Z7091 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,(R Z4488 u106 106),Z689,Z689⟩,⟨Z1516,(R (R (R Z5201 u22 22) u86 86) u106 106),Z1516,Z1516⟩,⟨(R Z2505 u104 104),Z6412,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3467,(R Z7215 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3742,(R Z7422 u58 58),(R u1 Z39 1)⟩,⟨(R Z887 u22 22),Z4757,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1893 u38 38),(R (R Z5411 u22 22) u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),(R (R Z6757 u82 82) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z282 102),Z4038,Z7567,(R u102 Z282 102)⟩,⟨Z1190,(R Z4904 u76 76),Z1190,Z1190⟩,⟨(R Z2133 u106 106),(R Z5818 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3164 127),Z6961,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4284 u22 22) u86 86),Z7725,(R u26 Z475 26)⟩,⟨Z1403,(R (R Z5054 u76 76) u124 124),Z1403,Z1403⟩,⟨Z2347,Z6148,Z2347,Z2347⟩,⟨(R u63 Z3271 63),Z7116,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z709,(R Z4622 u106 106),Z709,Z709⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5288,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6532 u58 58),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3545,(R Z7246 u82 82),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R Z7490 u88 88),(R u1 Z104 1)⟩,⟨Z969,(R (R Z4784 u22 22) u86 86),Z969,Z969⟩,⟨(R u102 Z1960 102),Z5495,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2883,(R (R Z6805 u58 58) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z340 79),(R Z4100 u76 76),(R Z7611 u58 58),(R u79 Z340 79)⟩,⟨Z1280,(R (R (R Z4940 u22 22) u76 76) u86 86),Z1280,Z1280⟩,⟨Z2191,(R Z5835 u124 124),Z2191,Z2191⟩,⟨Z3212,(R Z7015 u58 58),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4308 u22 22) u86 86) u124 124),(R Z7762 u58 58),(R u79 Z551 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z5087 u22 22) u86 86),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u102 Z2376 102),(R (R Z6208 u82 82) u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3326,Z7147,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z728 15),(R Z4656 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1657 u88 88),(R (R Z5323 u22 22) u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2610 49),(R Z6603 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,(R (R Z7274 u82 82) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3874,(R Z7512 u88 88),(R Z166 u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4827,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2001,(R Z5648 u124 124),Z2001,Z2001⟩,⟨Z2961,Z6843,Z2961,Z2961⟩⟩,⟨⟨Z378,Z4142,Z7646,Z378⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z4980 u76 76),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2242,(R Z5858 u124 124),Z2242,Z2242⟩,⟨Z3228,Z7057,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z621 15),Z4440,(R Z7823 u104 104),(R u15 Z621 15)⟩,⟨Z1491,(R Z5172 u106 106),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6334,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3432,(R Z7183 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z749 79),Z4696,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5358 u22 22) u86 86),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u116 (R u100 Z2692 100) 116),Z6656,(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,⟨Z3645,(R (R Z7319 u58 58) u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,Z7390,(R u65 Z26 65)⟩,⟨(R u79 Z787 79),(R Z4743 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6734 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z4002,(R (R Z7547 u88 88) u104 104),(R u65 Z237 65)⟩,⟨Z1167,(R Z4885 u106 106),Z1167,Z1167⟩,⟨Z2083,Z5739,Z2083,Z2083⟩,⟨(R (R Z3095 u52 52) u58 58),(R (R Z6910 u82 82) u104 104),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z447 65),Z4202,Z7680,(R u65 Z447 65)⟩,⟨Z1390,(R Z5035 u76 76),Z1390,Z1390⟩,⟨Z2316,Z6088,Z2316,Z2316⟩,⟨(R u127 Z3258 127),Z7097,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z693,Z4496,Z693,Z693⟩,⟨Z1536,(R (R Z5205 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u49 Z2518 49),Z6430,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3495,(R (R Z7226 u58 58) u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,Z7429,(R u1 Z44 1)⟩,⟨Z940,Z4765,Z940,Z940⟩,⟨(R u102 Z1899 102),(R (R (R Z5415 u22 22) u86 86) u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2841 127),(R Z6765 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4052 u76 76),Z7578,(R u102 Z291 102)⟩,⟨Z1200,(R Z4910 u76 76),Z1200,Z1200⟩,⟨Z2138,(R Z5822 u106 106),Z2138,Z2138⟩,⟨Z3177,Z6972,Z3177,Z3177⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4292 u22 22) u86 86),Z7736,(R (R Z507 u76 76) u106 106)⟩,⟨(R u26 Z1407 26),(R Z5066 u106 106),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2352,Z6162,Z2352,Z2352⟩,⟨(R u127 Z3292 127),Z7120,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z714,Z4632,Z714,Z714⟩,⟨Z1617,(R (R Z5296 u106 106) u124 124),Z1617,Z1617⟩,⟨(R u113 Z2539 113),Z6552,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3563,(R Z7252 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R Z7496 u88 88),(R u65 Z126 65)⟩,⟨Z973,(R (R Z4791 u22 22) u86 86),Z973,Z973⟩,⟨(R u102 Z1970 102),(R Z5501 u124 124),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6817 u58 58),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4110 u76 76),Z7623,(R u79 Z346 79)⟩,⟨(R Z1286 u90 90),(R (R (R Z4946 u22 22) u76 76) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2214,(R Z5840 u106 106),Z2214,Z2214⟩,⟨Z3216,Z7027,Z3216,Z3216⟩⟩,⟨⟨(R Z562 u76 76),Z4340,(R Z7777 u104 104),(R Z562 u76 76)⟩,⟨Z1452,Z5099,Z1452,Z1452⟩,⟨(R u102 Z2383 102),(R (R Z6230 u58 58) u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3357,(R Z7156 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z733 15),(R Z4664 u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5340 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6616,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3617,(R (R Z7282 u58 58) u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3879,(R Z7516 u88 88),(R u100 Z177 100)⟩,⟨(R Z1048 u22 22),Z4843,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2016,(R Z5689 u106 106),Z2016,Z2016⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z6862 u58 58),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4162 u106 106),(R Z7651 u58 58),(R Z401 u104 104)⟩,⟨Z1355,(R (R Z4989 u76 76) u124 124),Z1355,Z1355⟩,⟨Z2248,Z5865,Z2248,Z2248⟩,⟨(R u63 Z3235 63),Z7064,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4452,(R Z7836 u58 58),(R u79 Z645 79)⟩,⟨Z1496,(R Z5177 u106 106),Z1496,Z1496⟩,⟨Z2454,(R Z6352 u88 88),Z2454,Z2454⟩,⟨Z3439,(R Z7191 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z753 79),Z4708,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1783,(R (R Z5362 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u49 Z2707 49),(R Z6670 u58 58),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3661,Z7332,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3683,(R Z7346 u104 104),(R u1 Z6 1)⟩,⟨(R u15 Z759 15),Z4720,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1791,(R (R Z5369 u22 22) u86 86),Z1791,Z1791⟩,⟨(R u113 Z2733 113),(R Z6688 u58 58),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3885,(R Z7525 u88 88),(R Z188 u76 76)⟩,⟨(R Z1072 u86 86),Z4854,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2027 u104 104),Z5727,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3025 63),Z6874,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4172,(R Z7660 u104 104),Z406⟩,⟨Z1366,(R Z5007 u76 76),Z1366,Z1366⟩,⟨Z2258,Z5980,Z2258,Z2258⟩,⟨(R u63 Z3247 63),(R Z7082 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4462 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1503,Z5187,Z1503,Z1503⟩,⟨Z2478,(R Z6388 u88 88),Z2478,Z2478⟩,⟨Z3456,(R (R Z7204 u82 82) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R (R Z7404 u88 88) u104 104),(R u65 Z31 65)⟩,⟨(R Z810 u76 76),(R Z4748 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5403 u22 22) u86 86),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u102 Z2791 102),Z6743,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z249,(R Z4024 u106 106),(R Z7553 u88 88),Z249⟩,⟨(R Z1177 u88 88),Z4894,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2108,Z5747,Z2108,Z2108⟩,⟨(R u63 Z3140 63),(R Z6947 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,(R (R Z4262 u22 22) u86 86),Z7692,Z459⟩,⟨(R u26 Z1396 26),(R Z5043 u76 76),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2328,Z6121,Z2328,Z2328⟩,⟨Z3264,Z7108,Z3264,Z3264⟩⟩,⟨⟨Z702,(R Z4506 u124 124),Z702,Z702⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5245 u124 124),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2528 113),(R Z6448 u58 58),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3505,(R (R Z7231 u82 82) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,Z7448,(R u65 Z68 65)⟩,⟨Z951,Z4773,Z951,Z951⟩,⟨Z1911,(R Z5457 u106 106),Z1911,Z1911⟩,⟨(R u127 Z2852 127),Z6774,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4074 u76 76),(R Z7587 u58 58),(R u15 Z315 15)⟩,⟨(R Z1208 u22 22),(R (R (R Z4921 u22 22) u76 76) u86 86),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2147,Z5828,Z2147,Z2147⟩,⟨Z3201,(R Z6981 u58 58),Z3201,Z3201⟩⟩,⟨⟨Z512,(R (R Z4299 u22 22) u86 86),(R Z7747 u58 58),Z512⟩,⟨Z1412,(R (R Z5080 u22 22) u86 86),Z1412,Z1412⟩,⟨Z2361,(R Z6170 u82 82),Z2361,Z2361⟩,⟨(R u127 Z3300 127),Z7126,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z719,(R Z4642 u124 124),Z719,Z719⟩,⟨Z1631,(R (R Z5314 u22 22) u86 86),Z1631,Z1631⟩,⟨(R u49 Z2551 49),Z6571,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3574,(R Z7260 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z139,Z3861,(R Z7504 u88 88),Z139⟩,⟨Z982,(R (R Z4796 u22 22) u86 86),Z982,Z982⟩,⟨(R u102 Z1975 102),(R Z5601 u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2946 113),Z6825,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z365,(R (R Z4125 u22 22) u86 86),Z7635,Z365⟩,⟨(R u26 Z1293 26),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2229,(R Z5847 u106 106),Z2229,Z2229⟩,⟨Z3221,(R Z7043 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z586,Z4360,(R Z7798 u104 104),Z586⟩,⟨Z1470,Z5144,Z1470,Z1470⟩,⟨(R u102 Z2394 102),(R Z6267 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3378,Z7165,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),Z4680,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5347 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6634 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3633,(R Z7300 u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z7357,(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R Z4732 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1799 100),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2744 113),(R Z6714 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3978,(R Z7533 u88 88),(R u1 Z213 1)⟩,⟨Z1130,Z4858,Z1130,Z1130⟩,⟨Z2039,Z5731,Z2039,Z2039⟩,⟨(R u127 Z3061 127),Z6889,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4180,(R Z7671 u104 104),(R u1 Z415 1)⟩,⟨Z1375,(R Z5011 u76 76),Z1375,Z1375⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6027 u58 58),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3251 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z669,Z4482,Z669,Z669⟩,⟨Z1510,(R (R Z5196 u22 22) u86 86),Z1510,Z1510⟩,⟨(R Z2502 u104 104),Z6402,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3463,(R (R Z7210 u82 82) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,Z7412,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4752 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1885,(R (R Z5408 u22 22) u86 86),Z1885,Z1885⟩,⟨Z2806,(R Z6752 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4032,(R (R Z7560 u58 58) u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨Z1187,Z4900,Z1187,Z1187⟩,⟨Z2125,Z5751,Z2125,Z2125⟩,⟨(R u127 Z3154 127),(R Z6954 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z472,(R (R Z4270 u22 22) u86 86),Z7718,Z472⟩,⟨Z1400,(R Z5048 u76 76),Z1400,Z1400⟩,⟨Z2343,Z6130,Z2343,Z2343⟩,⟨(R u63 Z3268 63),Z7112,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z706,Z4529,Z706,Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5266 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6507 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3536,(R (R Z7237 u58 58) u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R Z7482 u58 58),(R u1 Z89 1)⟩,⟨Z965,Z4781,Z965,Z965⟩,⟨(R u102 Z1957 102),(R Z5486 u124 124),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2879,(R (R Z6799 u88 88) u104 104),Z2879,Z2879⟩⟩,⟨⟨(R u79 Z331 79),(R Z4092 u76 76),(R Z7596 u58 58),(R u79 Z331 79)⟩,⟨Z1273,(R (R Z4935 u76 76) u124 124),Z1273,Z1273⟩,⟨(R Z2157 u58 58),Z5832,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3209,Z6996,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4303 u22 22) u86 86),(R Z7758 u58 58),(R u15 Z519 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5084 u22 22) u86 86),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2370 u38 38),(R Z6186 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3320,(R Z7136 u58 58),Z3320,Z3320⟩⟩,⟨⟨Z723,(R Z4650 u106 106),Z723,Z723⟩,⟨(R Z1654 u88 88),(R (R (R Z5320 u22 22) u86 86) u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2572 113),(R Z6597 u58 58),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3589,(R (R Z7271 u58 58) u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z162,Z3866,(R Z7508 u88 88),Z162⟩,⟨(R u116 Z1005 116),Z4809,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1980,(R (R Z5636 u106 106) u124 124),Z1980,Z1980⟩,⟨(R u113 Z2955 113),Z6837,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z374,Z4132,(R Z7642 u58 58),Z374⟩,⟨(R u26 Z1300 26),(R Z4962 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2238,(R Z5855 u124 124),Z2238,Z2238⟩,⟨Z3225,(R Z7049 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z590,Z4424,(R Z7811 u58 58),Z590⟩,⟨Z1480,Z5167,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6315,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,(R (R Z7174 u82 82) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z746 79),Z4690,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5351 u22 22) u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u116 (R u100 Z2685 100) 116),(R Z6647 u104 104),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3641,(R (R Z7313 u88 88) u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R (R Z7382 u58 58) u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),(R Z4738 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1846 100),(R (R (R Z5395 u22 22) u86 86) u124 124),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6727,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3992,(R Z7541 u88 88),(R u65 Z227 65)⟩,⟨Z1153,Z4882,Z1153,Z1153⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5735 u106 106),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z3092 u52 52) u58 58),Z6896,(R (R Z3092 u52 52) u58 58),(R (R Z3092 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4190 u22 22) u86 86),Z7676,(R u65 Z440 65)⟩,⟨Z1387,(R Z5032 u76 76),Z1387,Z1387⟩,⟨Z2312,Z6050,Z2312,Z2312⟩,⟨(R u127 Z3255 127),(R Z7093 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z690,Z4490,Z690,Z690⟩,⟨(R u26 Z1519 26),(R (R Z5202 u22 22) u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2509 49),Z6415,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3488,(R Z7216 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3745,Z7423,(R u1 Z41 1)⟩,⟨Z917,Z4760,Z917,Z917⟩,⟨(R Z1894 u38 38),(R (R Z5412 u22 22) u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2834 127),(R Z6759 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z284,(R Z4042 u124 124),Z7568,Z284⟩,⟨Z1191,(R (R (R Z4905 u22 22) u76 76) u86 86),Z1191,Z1191⟩,⟨(R Z2134 u106 106),(R Z5819 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3165 127),(R Z6964 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R (R Z4286 u22 22) u86 86) u106 106),(R Z7726 u58 58),(R u26 Z478 26)⟩,⟨Z1404,(R Z5055 u76 76),Z1404,Z1404⟩,⟨Z2348,Z6150,Z2348,Z2348⟩,⟨(R u63 Z3272 63),(R Z7117 u58 58),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z710,(R Z4624 u106 106),Z710,Z710⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5289,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6543 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3546,(R (R Z7247 u58 58) u82 82),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R Z7491 u88 88),(R u65 Z115 65)⟩,⟨Z970,(R (R Z4786 u22 22) u86 86),Z970,Z970⟩,⟨(R u102 Z1967 102),(R Z5497 u124 124),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2884 u52 52),Z6807,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4104 u76 76),(R Z7613 u104 104),(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),(R (R (R Z4941 u22 22) u76 76) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2210,Z5836,Z2210,Z2210⟩,⟨Z3213,(R Z7017 u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4310 u22 22) u86 86),(R Z7765 u58 58),(R u79 Z555 79)⟩,⟨(R (R Z1445 u76 76) u124 124),Z5091,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2377,(R Z6214 u82 82),Z2377,Z2377⟩,⟨Z3351,(R Z7151 u58 58),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z730 15),(R Z4658 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1659,(R (R Z5324 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6604 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3614,(R (R (R Z7277 u58 58) u82 82) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3875,(R Z7513 u88 88),(R Z167 u36 36)⟩,⟨Z1023,(R Z4831 u106 106),Z1023,Z1023⟩,⟨Z2002,(R Z5650 u124 124),Z2002,Z2002⟩,⟨(R (R Z3012 u106 106) u124 124),Z6846,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨Z380,Z4144,Z7647,Z380⟩,⟨(R (R u26 Z1312 26) u58 58),(R Z4983 u76 76),(R (R u26 Z1312 26) u58 58),(R (R u26 Z1312 26) u58 58)⟩,⟨Z2243,(R Z5860 u124 124),Z2243,Z2243⟩,⟨Z3229,Z7060,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z622 15),(R Z4444 u106 106),(R (R Z7826 u58 58) u104 104),(R u15 Z622 15)⟩,⟨Z1492,(R Z5173 u106 106),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6336,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3433,(R (R Z7187 u58 58) u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z750 79),Z4698,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z5359 u22 22) u86 86),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R (R u116 Z2695 116) u124 124),Z6659,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,⟨Z3647,Z7321,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,(R Z7391 u58 58),(R u65 Z27 65)⟩,⟨(R u79 Z788 79),(R (R Z4744 u76 76) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1853 100),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2781,Z6736,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z238 65),Z4004,(R (R Z7548 u88 88) u104 104),(R u65 Z238 65)⟩,⟨Z1168,(R Z4886 u106 106),Z1168,Z1168⟩,⟨Z2084,(R Z5741 u124 124),Z2084,Z2084⟩,⟨(R Z3096 u52 52),(R Z6912 u82 82),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u65 Z449 65),Z4206,(R Z7681 u58 58),(R u65 Z449 65)⟩,⟨Z1392,(R (R Z5038 u76 76) u106 106),Z1392,Z1392⟩,⟨Z2317,(R Z6100 u58 58),Z2317,Z2317⟩,⟨(R u127 Z3259 127),(R Z7100 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z694,Z4498,Z694,Z694⟩,⟨Z1542,(R (R (R Z5206 u22 22) u86 86) u124 124),Z1542,Z1542⟩,⟨(R u49 Z2524 49),Z6432,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3496,(R Z7227 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,Z7439,(R u1 Z45 1)⟩,⟨Z941,Z4767,Z941,Z941⟩,⟨(R u102 Z1900 102),(R (R Z5416 u22 22) u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2846 127),Z6766,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7581 u104 104),(R Z294 u86 86)⟩,⟨Z1201,(R Z4913 u76 76),Z1201,Z1201⟩,⟨Z2140,Z5823,Z2140,Z2140⟩,⟨Z3197,Z6973,Z3197,Z3197⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z4294 u22 22) u86 86),Z7739,(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1408 26),(R (R Z5073 u22 22) u86 86),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2354,(R Z6165 u58 58),Z2354,Z2354⟩,⟨(R u127 Z3293 127),(R Z7121 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z715,Z4634,Z715,Z715⟩,⟨Z1627,Z5307,Z1627,Z1627⟩,⟨(R u113 Z2540 113),Z6556,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3564,(R Z7253 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R (R Z7500 u58 58) u88 88),(R u65 Z127 65)⟩,⟨Z975,(R (R (R Z4792 u22 22) u86 86) u106 106),Z975,Z975⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5504 u124 124),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2912,Z6818,Z2912,Z2912⟩⟩,⟨⟨Z349,(R Z4112 u76 76),(R Z7626 u58 58),Z349⟩,⟨Z1287,(R (R (R Z4947 u22 22) u76 76) u86 86),Z1287,Z1287⟩,⟨Z2217,(R Z5842 u106 106),Z2217,Z2217⟩,⟨Z3217,(R (R Z7039 u82 82) u88 88),Z3217,Z3217⟩⟩,⟨⟨Z579,(R Z4344 u106 106),(R (R Z7781 u58 58) u104 104),Z579⟩,⟨Z1464,(R Z5100 u124 124),Z1464,Z1464⟩,⟨Z2384,(R (R Z6231 u58 58) u82 82),Z2384,Z2384⟩,⟨Z3359,(R (R Z7157 u58 58) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4668 u106 106) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5341 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6625 u58 58),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3618,(R Z7283 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z179,Z3880,(R Z7517 u88 88),Z179⟩,⟨Z1063,Z4844,Z1063,Z1063⟩,⟨Z2019,(R Z5690 u106 106),Z2019,Z2019⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6864 u104 104),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4164 u106 106),(R Z7653 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1356,(R Z4990 u76 76),Z1356,Z1356⟩,⟨Z2249,(R Z5869 u124 124),Z2249,Z2249⟩,⟨(R u63 Z3237 63),(R Z7067 u58 58),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4454,(R Z7839 u58 58),(R u79 Z646 79)⟩,⟨Z1497,Z5178,Z1497,Z1497⟩,⟨Z2465,(R Z6354 u88 88),Z2465,Z2465⟩,⟨Z3445,(R Z7197 u82 82),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z754 79),Z4710,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1786 u36 36),(R (R Z5365 u22 22) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6672 u58 58),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3663,(R Z7336 u104 104),Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40286 ok40286)
