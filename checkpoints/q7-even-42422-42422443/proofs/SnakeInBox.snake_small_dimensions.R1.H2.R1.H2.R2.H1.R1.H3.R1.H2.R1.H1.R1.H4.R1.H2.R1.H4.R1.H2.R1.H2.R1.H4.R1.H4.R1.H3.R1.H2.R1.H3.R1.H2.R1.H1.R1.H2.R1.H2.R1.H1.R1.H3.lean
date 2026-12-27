import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s35852 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 828737102253850632) (lf 57349)) (node (lf 303139) (lf 702640711539064848) (lf 91266713354278) (lf 303139)) (node (lf 1613893) (lf 9298167914032467279916) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 1004418175020449804) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3539291) (lf 7231871351402665394188) (lf 1138699)) (node (lf 59927477723179) (lf 927836086473162776) (lf 1044936275599523896) (lf 59927477723179)) (node (lf 12322920488879339945998) (lf 9150566944242804670516) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194345) (lf 120952655151140) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805715085) (lf 1134996725959720976) (lf 8560036929110215540756) (lf 10805715085)) (node (lf 29140480991253) (lf 1117010363385823256) (lf 9003056054142271029322) (lf 29140480991253)) (node (lf 8120967255) (lf 1008923970718318656) (lf 8120967255) (lf 8120967255)) (node (lf 141303956283625) (lf 107758515421244) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698373275) (lf 837769597188259894) (lf 93465736462372) (lf 14698373275)) (node (lf 12416630964) (lf 1134992876326453276) (lf 12416630964) (lf 12416630964)) (node (lf 138553297944732) (lf 9150666047623862812768) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023615) (lf 1099005867393450088) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335443) (lf 3326259) (lf 1098953083654209544) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 8264952072126085890064) (lf 8560280133385698639910) (lf 88859811120685952352403462)) (node (lf 118211393151111) (lf 95662612480046) (lf 118211393151111) (lf 118211393151111)) (node (lf 131957033582820) (lf 1004396185324437524) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 24740957921293) (lf 3211625) (lf 7453313345080875483148) (lf 24740957921293)) (node (lf 11745452199) (lf 98960878764056) (lf 9003002001051137835064) (lf 11745452199)) (node (lf 131956429406352) (lf 1135007169977516086) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577896691) (lf 909832139229970470) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013756563) (lf 774708756574732316) (lf 8117396136133673811988) (lf 12013756563)) (node (lf 134702322573461) (lf 9297933718055750565916) (lf 134702322573461) (lf 134702322573461)) (node (lf 1794139) (lf 138546787221576) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 1004418178778546244) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572230797) (lf 1135009371618508858) (lf 120952453562404) (lf 121506572230797)) (node (lf 138001260044443) (lf 6862999537914772619308) (lf 138001260044443) (lf 138001260044443)) (node (lf 876645) (lf 860288693024784392) (lf 876645) (lf 876645)) (node (lf 17249050865) (lf 6124985639985762959368) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 8117513223126915891208) (lf 10000375941)) (node (lf 7046897701) (lf 963849490866438160) (lf 882798992701292586) (lf 7046897701)) (node (lf 7047028745) (lf 7896044232040197341236) (lf 7047028745) (lf 7047028745)) (node (lf 68727060930605) (lf 945837291984273428) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 702640716170477700) (lf 3277175) (lf 9002893890470824935436) (lf 702640716170477700)) (node (lf 1466419) (lf 1135007169977434136) (lf 1098993765584617532) (lf 1466419)) (node (lf 6241804357) (lf 1135009369000771642) (lf 6241804357) (lf 6241804357)) (node (lf 139104933028083) (lf 882798991828877354) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 98966046916740) (lf 94568939257900) (lf 8560181044298291658772) (lf 98966046916740)) (node (lf 101717107859607) (lf 819740899189112860) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 1117015860944044104) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 122608834936902) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 188431) (lf 1080977171206242382) (lf 990907372917112868) (lf 188431)) (node (lf 35738221977645) (lf 8264979109117012951084) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925315) (lf 990866691188293640) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 909801896485879816) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3342667) (lf 666609717912698892) (lf 13355901063)) (node (lf 102815948431499) (lf 85766202163224) (lf 7748515314347014651954) (lf 102815948431499)) (node (lf 8634058124478159274122) (lf 963869282075738164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 105015306240036) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706443) (lf 3473791) (lf 747678904554389524) (lf 13892706443)) (node (lf 133603213615283) (lf 113254932742168) (lf 8560235113882099269700) (lf 133603213615283)) (node (lf 1761367) (lf 5100863552) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 1098983324385181746) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825410057) (lf 95668450951214) (lf 765703198936973348) (lf 3825410057)) (node (lf 35737953558553) (lf 1116978477548437532) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057741) (lf 1080987063388209228) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007727) (lf 1044950575089516626) (lf 1007727) (lf 1007727))) (node (node (lf 8191210140627507527822) (lf 810727101253746704) (lf 9002776811174164250662) (lf 8191210140627507527822)) (node (lf 1564855) (lf 1135001672419442732) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 747674510333100044) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 6789167505832317108232) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 90119) (lf 3326251) (lf 7748461248061741924360) (lf 90119)) (node (lf 1368227) (lf 6715389541134645952528) (lf 7748515307749944885286) (lf 1368227)) (node (lf 13222035588) (lf 810743594733699118) (lf 13222035588) (lf 13222035588)) (node (lf 1908841) (lf 1044940126306500620) (lf 1908841) (lf 1908841))) (node (node (lf 5033517067) (lf 3375457) (lf 765688906493804556) (lf 5033517067)) (node (lf 59926403915789) (lf 1080958476085461016) (lf 7453367412465659838520) (lf 59926403915789)) (node (lf 13893197967) (lf 9150666023434607001652) (lf 13893197967) (lf 13893197967)) (node (lf 17248952553) (lf 7248535588) (lf 17248952553) (lf 17248952553))) (node (node (lf 1319057) (lf 95668450738200) (lf 765693307761541140) (lf 1319057)) (node (lf 33538930286613) (lf 1117015860944044056) (lf 1044950569519480914) (lf 33538930286613)) (node (lf 8120885273) (lf 1135026961187029056) (lf 8120885273) (lf 8120885273)) (node (lf 1153058410315284712) (lf 127550328660028) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 18143888187405) (lf 981884785264377910) (lf 909824986230177828) (lf 18143888187405)) (node (lf 16644513974) (lf 9298140883638609985564) (lf 16644513974) (lf 16644513974)) (node (lf 778331) (lf 122605479125012) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 630578717038575624) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 8117450172732132589576) (lf 1409359877)) (node (lf 819750800901554310) (lf 819734301314039824) (lf 7231925411090868355114) (lf 819750800901554310)) (node (lf 1035941177349128326) (lf 1008901980485681198) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 1004403881905946644) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 3309933) (lf 828739304498331660) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 1080962874132037656) (lf 909834881834975292) (lf 16040452263)) (node (lf 63227757748243) (lf 1135007169977581622) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880275) (lf 1004418176765280294) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 837759151358033948) (lf 882786895388966932) (lf 1220629)) (node (lf 1098979476296319124) (lf 6715425576528734748700) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825608357357895706) (lf 1117005965339246664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 1044942872669577284) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572181645) (lf 119857706909760) (lf 891820483057057828) (lf 121506572181645)) (node (lf 1126004372998013082) (lf 7600869300864496861228) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942187) (lf 882780298319224840) (lf 942187) (lf 942187)) (node (lf 17248952545) (lf 7231790284410349322248) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1105927) (lf 3227973) (lf 9003001974662858768392) (lf 1105927)) (node (lf 1333122668064718884) (lf 1116971880478736400) (lf 909820590465564714) (lf 1333122668064718884)) (node (lf 99740291233317385855918146) (lf 9297996781644673400884) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016824881924623630630956) (lf 1044940126843371540) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 774704907479523460) (lf 3539321) (lf 8117477196528920117260) (lf 774704907479523460)) (node (lf 32439284424723) (lf 1008908577555300376) (lf 127550597431356) (lf 32439284424723)) (node (lf 5570600981) (lf 1116994970222919738) (lf 5570600981) (lf 5570600981)) (node (lf 139104933028021) (lf 1044940128319766570) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3691192343) (lf 927836092177694764) (lf 8560199058696801173524) (lf 3691192343)) (node (lf 135801968320663) (lf 7896044218846057807900) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555817037) (lf 1135043453861691464) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672121417788) (lf 1004418179181199434) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319063) (lf 1008923975214694486) (lf 1098999263142838308) (lf 1319063)) (node (lf 68723839311917) (lf 963864884029161516) (lf 68723839311917) (lf 68723839311917)) (node (lf 8929278100447367282850) (lf 105012488142856) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 74774038741000) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40133315338247) (lf 3539277) (lf 828739301008506892) (lf 40133315338247)) (node (lf 129205167055019) (lf 963856087935844376) (lf 9002893911361545863218) (lf 129205167055019)) (node (lf 59929625469003) (lf 1116991671688036404) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911023) (lf 6375833636) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842263877932630150) (lf 783715955024183312) (lf 882786895388770324) (lf 7600842263877932630150)) (node (lf 8929061901273753084066) (lf 131948912115736) (lf 990899677409542212) (lf 8929061901273753084066)) (node (lf 118211661586583) (lf 123151745351744) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 1004410481391730744) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946378251) (lf 1008901984982138926) (lf 882796790993436708) (lf 1946378251)) (node (lf 66524279136281) (lf 963856087936204828) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241755165) (lf 1135039055815114828) (lf 6241755165) (lf 6241755165)) (node (lf 115457138689183988937637950) (lf 122609640243282) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6509830173) (lf 79169669234704) (lf 8117369124431514189862) (lf 6509830173)) (node (lf 11806492703664705601592) (lf 1080958476085723180) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 860288693293219852) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 8117333079141820743688) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 9002839845076273135624) (lf 1138821)) (node (lf 3557072901) (lf 7600833256674315042832) (lf 9002893904764476096550) (lf 3557072901)) (node (lf 1630279) (lf 9150395804158429397038) (lf 1630279) (lf 1630279)) (node (lf 8121098345) (lf 1098983321835044876) (lf 8121098345) (lf 8121098345))) (node (node (lf 13624254603) (lf 3514795) (lf 8560054939110678544396) (lf 13624254603)) (node (lf 11611226252) (lf 95661806960664) (lf 882806689282687032) (lf 11611226252)) (node (lf 8781650092016033906830) (lf 837769591081353270) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255348851) (lf 860280998456541222) (lf 8255348851) (lf 8255348851))) (node (node (lf 5570207763) (lf 13086818328) (lf 7231925398996240449556) (lf 5570207763)) (node (lf 64325255864341) (lf 1135043453861691416) (lf 9003056064037875679324) (lf 64325255864341)) (node (lf 991305) (lf 1135039055815114816) (lf 991305) (lf 991305)) (node (lf 1153058410315186360) (lf 134148203995196) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51131384569869) (lf 102265520652346) (lf 882806686598234148) (lf 51131384569869)) (node (lf 33539064487963) (lf 9298239962830412316700) (lf 33539064487963) (lf 33539064487963)) (node (lf 1827035) (lf 666607518017028104) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 630578718649188360) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 7748524298456525225992) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 9297996761853464100880) (lf 8560118005998136262698) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 819754092523339828) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 882810540257738772) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000834017453136398098436) (lf 3408241) (lf 1044912086343712780) (lf 81000834017453136398098436)) (node (lf 16174669969) (lf 100059853537304) (lf 107759387836476) (lf 16174669969)) (node (lf 981902380672499858) (lf 9150666024534118629430) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16309182643) (lf 105014501408806) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004465157) (lf 981874339434151964) (lf 81371108704276) (lf 29139004465157)) (node (lf 31339772796967) (lf 810733699934355484) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 1080981565829988424) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 1098986074036666436) (lf 16846119099) (lf 16846119099))) (node (node (lf 990879889489084556) (lf 10939367496) (lf 1044942872669356068) (lf 990879889489084556)) (node (lf 35738222026781) (lf 9150395803058917769260) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 891817738707189768) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 9002677715489687502856) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 666609713080860684) (lf 4765048839)) (node (lf 32438747504683) (lf 9150548910053085855760) (lf 7231952437086679138354) (lf 32438747504683)) (node (lf 99740291233317385788735498) (lf 963869282075672628) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110016824881924623227781164) (lf 81371108990996) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5301739535) (lf 3391869) (lf 8560235083095773691916) (lf 5301739535)) (node (lf 92484965266054652776169490) (lf 5100797976) (lf 891820485607211076) (lf 92484965266054652776169490)) (node (lf 761877) (lf 1135009369000869946) (lf 761877) (lf 761877)) (node (lf 1135043461982863540) (lf 1099000916034355242) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14429642899) (lf 1008913530458210348) (lf 945837292856688660) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 9297996768450533867548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369947) (lf 1080977167783411788) (lf 8389369947) (lf 8389369947)) (node (lf 140754468946164) (lf 111063493083210) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1269911) (lf 1080983768276009050) (lf 6567806593440074252326) (lf 1269911)) (node (lf 68723570810909) (lf 1135001672419377196) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258149) (lf 1098953083654496264) (lf 7047258149) (lf 7047258149)) (node (lf 3457297) (lf 747672308961034248) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4899151881) (lf 3490127) (lf 909804095509135372) (lf 4899151881)) (node (lf 8633859947400709554314) (lf 1134992876326060056) (lf 9002956961756329164850) (lf 8633859947400709554314)) (node (lf 51132458639373) (lf 1080962874132234292) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856946281) (lf 122608700391460) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224988445433233416) (lf 89619861864464) (lf 1044916484390027284) (lf 1224988445433233416)) (node (lf 1482805) (lf 117653516156952) (lf 1098986069003436100) (lf 1482805)) (node (lf 1108007568553951382) (lf 113254932774976) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 1004418177973239864) (lf 2039929) (lf 2039929))) (node (node (lf 6107389979) (lf 837768497676632116) (lf 91266713174052) (lf 6107389979)) (node (lf 3825639449) (lf 1116978477548503068) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218715) (lf 8855446079352376918102) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 120953527591004) (lf 2105567) (lf 2105567))) (node (node (lf 4362346513) (lf 981863889643962384) (lf 7231952430489609371686) (lf 4362346513)) (node (lf 565315) (lf 9150512896649229615148) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 882782499154460684) (lf 7986798631) (lf 7986798631)) (node (lf 3195173) (lf 801715504489578504) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 945830694041911304) (lf 1204359)) (node (lf 3154436103) (lf 6715425569931664982032) (lf 8560199068592405823526) (lf 3154436103)) (node (lf 98531217785703672605851654) (lf 963865983540789294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 122605478903828) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3228003) (lf 8560090967907697573900) (lf 13624369291)) (node (lf 11142112669538808283150) (lf 1116988373152940056) (lf 909828287046959160) (lf 11142112669538808283150)) (node (lf 16175079569) (lf 100060390490166) (lf 16175079569) (lf 16175079569)) (node (lf 7986896947) (lf 882810541465698342) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013707411) (lf 123156241842200) (lf 7231952420594004721684) (lf 12013707411)) (node (lf 64324987297813) (lf 774704902646890524) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510157849) (lf 119852807848008) (lf 6510157849) (lf 6510157849)) (node (lf 8389615723) (lf 909834883244310596) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663780156267462668) (lf 981886984287633466) (lf 1098979471933243428) (lf 85837127663780156267462668)) (node (lf 94905178124558541550600218) (lf 6862972516317008347180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450695200) (lf 860278797419986952) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 8117197971152999383048) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 7748542312855034740744) (lf 4630814725)) (node (lf 3825524745) (lf 1116971880478670864) (lf 93465736609834) (lf 3825524745)) (node (lf 57729259986953) (lf 9150404814656219037748) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 1004411578487455764) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743109) (lf 3506545) (lf 7748515293456293724172) (lf 95117487743109)) (node (lf 131953073684624) (lf 981884780365135896) (lf 1044946171204288572) (lf 131953073684624)) (node (lf 761939) (lf 963872580610555962) (lf 761939) (lf 761939)) (node (lf 8389566565) (lf 1099000915765919782) (lf 8389566565) (lf 8389566565))) (node (node (lf 99516339626117) (lf 783720904101576748) (lf 8117450179329202356244) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 9150395794262824747036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855771) (lf 1080983764853276744) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732019261) (lf 1004418178912763974) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 270351) (lf 123156241842252) (lf 108858899480612) (lf 270351)) (node (lf 68723570860085) (lf 819749695013699628) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990887) (lf 945860934235734024) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 828737101985251336) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 7231790286609372577804) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 783712100156669976) (lf 1044932977064640562) (lf 90068884532266470469812234)) (node (lf 1053962173398212802) (lf 1116991671687970868) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449731119) (lf 105014500835364) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956871) (lf 3539325) (lf 990868891083964428) (lf 9731956871)) (node (lf 102816619602099) (lf 131948912050200) (lf 8560199085085080240196) (lf 102816619602099)) (node (lf 7852499013) (lf 9150593969139103825978) (lf 7852499013) (lf 7852499013)) (node (lf 2023543) (lf 882803389875388466) (lf 2023543) (lf 2023543))) (node (node (lf 963870385950048390) (lf 810743601377476654) (lf 9003001981259928535060) (lf 963870385950048390)) (node (lf 3825655861) (lf 963856087936139292) (lf 3825655861) (lf 3825655861)) (node (lf 68725718605853) (lf 1080981565829988428) (lf 68725718605853) (lf 68725718605853)) (node (lf 140754468896988) (lf 1099000918181838922) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1237135) (lf 1135039058432458864) (lf 7748398214159633039398) (lf 1237135)) (node (lf 516155) (lf 981879282807144492) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 1004384090159480844) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 8117315064743311228936) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79174032212100) (lf 3277145) (lf 76973061996556) (lf 79174032212100)) (node (lf 33538124898341) (lf 837764092583575576) (lf 1098976173398786098) (lf 33538124898341)) (node (lf 12249052438445024641036) (lf 8265105214304626065460) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1657386792662171752) (lf 115461539381284) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956877) (lf 981874338628845584) (lf 747678906030800916) (lf 9731956877)) (node (lf 64325255864371) (lf 136347495530520) (lf 9003056051943247773766) (lf 64325255864371)) (node (lf 712777) (lf 131948912148544) (lf 712777) (lf 712777)) (node (lf 113643749955258445950943288) (lf 101162318291000) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698127515) (lf 1116991671687995444) (lf 882798990016725028) (lf 14698127515)) (node (lf 8120705081) (lf 981870486714155036) (lf 8120705081) (lf 8120705081)) (node (lf 138553499295962) (lf 9298276023513268551766) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056415) (lf 127556167499880) (lf 2056415) (lf 2056415))) (node (node (lf 15100813469) (lf 1134986279256260624) (lf 9002839861568947552294) (lf 15100813469)) (node (lf 1614019) (lf 8855419034664868462636) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 909832137485139980) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 7748434226463977652232) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 7231952413996934955016) (lf 90117)) (node (lf 319523) (lf 8264843985735028801552) (lf 1098969576328626214) (lf 319523)) (node (lf 5167980613) (lf 9150666019036560490540) (lf 5167980613) (lf 5167980613)) (node (lf 16577781927) (lf 990868890211549196) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885787659) (lf 3277149) (lf 8560036924712169029644) (lf 2885787659)) (node (lf 59926403964941) (lf 963864884028997656) (lf 101162318004280) (lf 59926403964941)) (node (lf 12322920488879339913230) (lf 8855446060660679245876) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194345) (lf 122610311200804) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805715085) (lf 89620666875928) (lf 747678909252026388) (lf 10805715085)) (node (lf 64324987412517) (lf 1135024762163740696) (lf 1098989367538319434) (lf 64324987412517)) (node (lf 6510272537) (lf 1135024762163740736) (lf 6510272537) (lf 6510272537)) (node (lf 141303956283577) (lf 108858027065404) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8043618171440365453450) (lf 100066497396790) (lf 828760191729549348) (lf 8043618171440365453450)) (node (lf 136351858475188) (lf 8043744272225569259548) (lf 136351858475188) (lf 136351858475188)) (node (lf 138553499295900) (lf 9298240000213807661152) (lf 138553499295900) (lf 138553499295900)) (node (lf 1958111) (lf 134148204101727) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 7305793433487435923464) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 8855247882485865283600) (lf 9003001991155533185062) (lf 100617059360903)) (node (lf 127007486173319) (lf 927837185985019950) (lf 127007486173319) (lf 127007486173319)) (node (lf 136355080093924) (lf 860285395295158292) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 42333143965709) (lf 3178861) (lf 7748461250260765179916) (lf 42333143965709)) (node (lf 11745452175) (lf 98961147199512) (lf 1044936275868319800) (lf 11745452175)) (node (lf 16107962512) (lf 100060658991158) (lf 16107962512) (lf 16107962512)) (node (lf 16846332147) (lf 1004413778718703654) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161240211) (lf 783715955829489692) (lf 8560117993903508357140) (lf 14161240211)) (node (lf 134702591025301) (lf 6641611578635998052380) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398278219) (lf 963883575726948424) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 990899676537126980) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521223348365) (lf 10939367488) (lf 127550328635428) (lf 88521223348365)) (node (lf 855786745484361882) (lf 810742495222071340) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942181) (lf 1004403881100640264) (lf 942181) (lf 942181)) (node (lf 17249050849) (lf 6567707497755597504520) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 9002956938666584981512) (lf 13221601413)) (node (lf 7046733833) (lf 981863889644355600) (lf 8560181056392919564330) (lf 7046733833)) (node (lf 1663051) (lf 8264979113515059462196) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 1004418175557320724) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 774698310208405636) (lf 3408249) (lf 8560181039900245147660) (lf 774698310208405636)) (node (lf 32439284441139) (lf 102258876825624) (lf 1044956066809086012) (lf 32439284441139)) (node (lf 7852499027) (lf 102259682246714) (lf 7852499027) (lf 7852499027)) (node (lf 136905641320629) (lf 1004410480452206634) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 810733704834072708) (lf 94568939323436) (lf 9002902902068126203924) (lf 810733704834072708)) (node (lf 135802102669479) (lf 9150404801462079504412) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 1135030259721961544) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 1098987168514957382) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778255) (lf 1117005968225271886) (lf 1098993765584617508) (lf 778255)) (node (lf 35738221977629) (lf 9297996777246626889772) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925283) (lf 1004423672310235144) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 945830694041714696) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 9002677717688710758412) (lf 13356032135)) (node (lf 129205167038635) (lf 85766739034136) (lf 8117450195821876772914) (lf 129205167038635)) (node (lf 51132458688581) (lf 981883680853655604) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943823) (lf 105015708942372) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222791) (lf 102265520676922) (lf 801722100888141844) (lf 11745222791)) (node (lf 102816619585683) (lf 117653516124184) (lf 945863681135755332) (lf 102816619585683)) (node (lf 5839151175) (lf 113254932742208) (lf 5839151175) (lf 5839151175)) (node (lf 16712130775) (lf 105015708975160) (lf 16712130775) (lf 16712130775))) (node (node (lf 84626873552489231146975240) (lf 95668450983982) (lf 801731996492808228) (lf 84626873552489231146975240)) (node (lf 66524816023607) (lf 1134992876326354972) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555702301) (lf 1117015860944044108) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007711) (lf 1044950569250971730) (lf 1007711) (lf 1007711))) (node (node (lf 2214830105) (lf 819734300642705424) (lf 801731997163995174) (lf 2214830105)) (node (lf 1564847) (lf 927836086473424940) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 1004393985764278284) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 765686707470549000) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3375405) (lf 8117396129536604045320) (lf 155659)) (node (lf 1400995) (lf 774698305040252944) (lf 8117450189224807006246) (lf 1400995)) (node (lf 125357547602052) (lf 810743595270570030) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584161895) (lf 1044912086343999500) (lf 7584161895) (lf 7584161895))) (node (node (lf 9597722763) (lf 3408225) (lf 7231889365801174908940) (lf 9597722763)) (node (lf 59927477723149) (lf 1116987273641295896) (lf 7748515317645549535288) (lf 59927477723149)) (node (lf 16040714439) (lf 9298239976024551850036) (lf 16040714439) (lf 16040714439)) (node (lf 1974505) (lf 14966161444) (lf 1974505) (lf 1974505))) (node (node (lf 1204243) (lf 100066497314840) (lf 9002776801278559600660) (lf 1204243)) (node (lf 64325524332597) (lf 1135030259721961496) (lf 9003056058540317540434) (lf 64325524332597)) (node (lf 794697) (lf 1080987063388209216) (lf 794697) (lf 794697)) (node (lf 9445854497302812360888) (lf 127556167467068) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537050976269) (lf 1008906383028650038) (lf 1044932977064558628) (lf 33537050976269)) (node (lf 16644513972) (lf 9150593952646429409308) (lf 16644513972) (lf 16644513972)) (node (lf 778327) (lf 860264503768612872) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 6124949611188743929864) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 8560172030501967134728) (lf 2483101701)) (node (lf 1035927981531652258) (lf 9150404794865009737744) (lf 7748434245155675324458) (lf 1035927981531652258)) (node (lf 1035945575395639430) (lf 1080959575597350958) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 105013293056020) (lf 7315742795) (lf 7315742795))) (node (node (lf 81000834017446539126980612) (lf 3342701) (lf 882782497342455820) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 1116991671687872536) (lf 945863679390810172) (lf 8781505959233624260750)) (node (lf 102158438020456222074355730) (lf 1008906378532192310) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 990896932522786854) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004497941) (lf 89620667170844) (lf 945837291111677972) (lf 29139004497941)) (node (lf 134152566751380) (lf 6862999529118679597084) (lf 134152566751380) (lf 134152566751380)) (node (lf 121510733439179) (lf 1135020364117164104) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 1044957722250641476) (lf 16846315707) (lf 16846315707))) (node (node (lf 720662262378037388) (lf 123156241842240) (lf 909834881834975268) (lf 720662262378037388)) (node (lf 9224227823600260169882) (lf 8043591158634331406380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 882810539452432392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563659344281824) (lf 7748299118475156291592) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 1044909887589253128) (lf 1543577607)) (node (lf 1333122668064718856) (lf 1134986279256653840) (lf 990885383758381098) (lf 1333122668064718856)) (node (lf 99739700883462732043010058) (lf 98960878862388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016382146554406048989228) (lf 1044916484390510612) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171471) (lf 3187075) (lf 8560199054298754662412) (lf 1171471)) (node (lf 63225878470707) (lf 1116994970222805016) (lf 1099005860212703292) (lf 63225878470707)) (node (lf 7852417045) (lf 1135009369000837178) (lf 7852417045) (lf 7852417045)) (node (lf 136905641205941) (lf 93465736896554) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838675991) (lf 963864889196724268) (lf 909808495837659156) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 8264979100320919928860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057755) (lf 963883575726948428) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245789) (lf 990902975072010314) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319055) (lf 1117010366271782998) (lf 127550597431332) (lf 1319055)) (node (lf 68723839311901) (lf 981879282807078956) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 74774039224328) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 1098953083654012936) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1677860873) (lf 3359055) (lf 76969840771084) (lf 1677860873)) (node (lf 129204361715851) (lf 1008892084880637976) (lf 9002902918560800620594) (lf 129204361715851)) (node (lf 51132458688525) (lf 1135006070465953844) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040714415) (lf 14965768228) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187857) (lf 810737552788455440) (lf 909808493555646484) (lf 1187857)) (node (lf 8929043885775664726162) (lf 136347495497752) (lf 9003002007648207601732) (lf 8929043885775664726162)) (node (lf 135804116164759) (lf 131948912115776) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781975) (lf 1004411580903374904) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959660571) (lf 1080959579020197934) (lf 909818389160312868) (lf 3959660571)) (node (lf 4362543157) (lf 981870486714122268) (lf 4362543157) (lf 4362543157)) (node (lf 8389369885) (lf 1135043453861691468) (lf 8389369885) (lf 8389369885)) (node (lf 2105595) (lf 1098993770618060882) (lf 2105595) (lf 2105595))) (node (node (lf 2214797329) (lf 79169937670160) (lf 801732000385220646) (lf 2214797329)) (node (lf 96718788228421268288241696) (lf 1116987273641558060) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 828739303625916428) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 8560054936911655288840) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3408175) (lf 882780298319200264) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 8043555114444149587984) (lf 7748524314949199642662) (lf 88255274414894044026257412)) (node (lf 47834058006599) (lf 819750793988456494) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584161865) (lf 1098955282677751820) (lf 7584161865) (lf 7584161865))) (node (node (lf 11476787339) (lf 3539297) (lf 765688909715030028) (lf 11476787339)) (node (lf 1433647) (lf 95662343831576) (lf 9002893914660080746552) (lf 1433647)) (node (lf 16175079631) (lf 837769591349788726) (lf 16175079631) (lf 16175079631)) (node (lf 7852679251) (lf 860285396503117862) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570453523) (lf 10939367448) (lf 8560090972305744085012) (lf 5570453523)) (node (lf 33538661720085) (lf 6641602571436743295004) (lf 33538661720085) (lf 33538661720085)) (node (lf 598041) (lf 1135043453861691456) (lf 598041) (lf 598041)) (node (lf 1153058410180968632) (lf 891820484734795844) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 85837127537679366701088780) (lf 102265520717882) (lf 990893079265738788) (lf 85837127537679366701088780)) (node (lf 33539064422427) (lf 9298275991627431346204) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827031) (lf 1004384089891045384) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 7231754255613330292744) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630618117) (lf 3244349) (lf 8560181037701221892104) (lf 4630618117)) (node (lf 3825524773) (lf 79169669562384) (lf 828755797172748330) (lf 3825524773)) (node (lf 40136939708425) (lf 819754093060210740) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 882786897200971796) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720907) (lf 3441009) (lf 76973062193164) (lf 86321394720907)) (node (lf 16174653585) (lf 100060390408216) (lf 1098986069003108412) (lf 16174653585)) (node (lf 1089988771729391762) (lf 102259413745722) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 122606687453222) (lf 2007157) (lf 2007157))) (node (node (lf 3557007381) (lf 1008895937198424092) (lf 1098959680723976212) (lf 3557007381)) (node (lf 31339772796951) (lf 7896017197248293535772) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733373595) (lf 1117010363385823304) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 1098986069003329604) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 990878240020267148) (lf 117660831105096) (lf 107759387836452) (lf 990878240020267148)) (node (lf 68723839311931) (lf 9297969755648862617644) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 1004411577682149384) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 747672307484622856) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3227975) (lf 6272559594774731063308) (lf 9597689991)) (node (lf 90067113590792198824411146) (lf 8265123208911926280208) (lf 8560118010396182773810) (lf 90067113590792198824411146)) (node (lf 129207314800843) (lf 981883680853590068) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 122605479493652) (lf 1957999) (lf 1957999))) (node (node (lf 3154239499) (lf 3416479) (lf 945832894810177548) (lf 3154239499)) (node (lf 92487031319406406334308386) (lf 117653516058648) (lf 9002902928456405270596) (lf 92487031319406406334308386)) (node (lf 958533) (lf 8265105217603160948794) (lf 958533) (lf 958533)) (node (lf 1117027414004498612) (lf 860288695843356722) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12282159239) (lf 1080958479508570156) (lf 9002956945263654748180) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 85766739329052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 1135020364117164108) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606975708) (lf 111057922941002) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269903) (lf 1135026963804553306) (lf 765703200144965670) (lf 1269903)) (node (lf 68723570745373) (lf 94563100852268) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852630117) (lf 1099000913752653832) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 7231871349203642138632) (lf 3490065) (lf 3490065)))) (node (node (node (lf 79791760533807327459983364) (lf 3539279) (lf 945832893064970252) (lf 79791760533807327459983364)) (node (lf 8633913990596238000266) (lf 783720896249823256) (lf 9003001997752602951730) (lf 8633913990596238000266)) (node (lf 59928551661581) (lf 1116991671688069172) (lf 59928551661581) (lf 59928551661581)) (node (lf 70926084186217) (lf 108864469516324) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1224996691971784716) (lf 89619861930000) (lf 81371108507668) (lf 1224996691971784716)) (node (lf 33538930286643) (lf 119852807847960) (lf 8560235114981610897478) (lf 33538930286643)) (node (lf 1108007568553853078) (lf 117653516156992) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131113) (lf 990893079467360312) (lf 8121131113) (lf 8121131113))) (node (node (lf 10537361555) (lf 98966985769012) (lf 1098969576328445988) (lf 10537361555)) (node (lf 8120639541) (lf 1134992876326420508) (lf 8120639541) (lf 8120639541)) (node (lf 123709890977949) (lf 9150593984532266614870) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105535) (lf 1098999268176199772) (lf 2105535) (lf 2105535))) (node (node (lf 6509830161) (lf 1008885487810838544) (lf 8117396146029278461990) (lf 6509830161)) (node (lf 581699) (lf 8265105209906579554348) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1004410478438940684) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 7231925392399170682888) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 990866690986704904) (lf 1335431)) (node (lf 6912598055) (lf 810727102059282448) (lf 909818391442309158) (lf 6912598055)) (node (lf 98531217821732469624815622) (lf 1008901980485582894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803301) (lf 860278798225293332) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624500363) (lf 3260771) (lf 9002812825677532119052) (lf 13624500363)) (node (lf 11142328850567594852390) (lf 1135002771930857496) (lf 9002956965054864048184) (lf 11142328850567594852390)) (node (lf 16107962574) (lf 100060658925622) (lf 16107962574) (lf 16107962574)) (node (lf 8255332435) (lf 882796792805621798) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161191059) (lf 136350381572120) (lf 7305739396888977145876) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 774704902915325980) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120967193) (lf 123151745384520) (lf 8120967193) (lf 8120967193)) (node (lf 8389615707) (lf 1004413780731969604) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736230924) (lf 1008908582051905594) (lf 107756703416356) (lf 85837127663781805736230924)) (node (lf 102816351084699) (lf 783720897457799212) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248821469) (lf 1004393985495842824) (lf 17248821469) (lf 17248821469)) (node (lf 8657969217) (lf 8559919828922833928200) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 8117477194329896861704) (lf 9463472261)) (node (lf 7046897703) (lf 1134986279256588304) (lf 7305793452179133595690) (lf 7046897703)) (node (lf 7047028805) (lf 837768491032854580) (lf 7047028805) (lf 7047028805)) (node (lf 1126030764498567338) (lf 909832138022010900) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 95118293082253) (lf 3539313) (lf 8117450174931155845132) (lf 95118293082253)) (node (lf 131953073684624) (lf 1008906378532012056) (lf 111057922768956) (lf 131953073684624)) (node (lf 680005) (lf 1008908577555349562) (lf 680005) (lf 680005)) (node (lf 68727329300533) (lf 1004400584847409194) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 810733704834072708) (lf 810742501865848876) (lf 8560172037099036901396) (lf 810733704834072708)) (node (lf 101717107957927) (lf 9297969746852769595420) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407790235) (lf 1117012562409111624) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366109) (lf 990900776048754758) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778273) (lf 131952334995532) (lf 990902974870536228) (lf 778273)) (node (lf 33539064438813) (lf 7896026213243641315372) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892547) (lf 945830694914506760) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 74770817515528) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 7453151215494289850380) (lf 11208351879)) (node (lf 102816082665643) (lf 810733698323546136) (lf 1098976173398392882) (lf 102816082665643)) (node (lf 981897982089117834) (lf 1135006070465888308) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194347) (lf 122606686879780) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745239183) (lf 3359103) (lf 1044912086612508684) (lf 11745239183)) (node (lf 100617462112403) (lf 136347495432216) (lf 909834884116725828) (lf 100617462112403)) (node (lf 6241689621) (lf 9150666026733141884986) (lf 6241689621) (lf 6241689621)) (node (lf 7986667575) (lf 1004410480989077554) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759285257) (lf 819750800632234030) (lf 1044916484659019796) (lf 31337759285257)) (node (lf 31339772813337) (lf 981870486714056732) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321741) (lf 1117010363385823308) (lf 6510321741) (lf 6510321741)) (node (lf 1056879) (lf 990907379560972370) (lf 1056879) (lf 1056879))) (node (node (lf 1564823) (lf 702640708586242064) (lf 8117333095634495160358) (lf 1564823)) (node (lf 516151) (lf 1008900880974020652) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 105012755988492) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 8560036922513145774088) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9195012228) (lf 3359067) (lf 6272640659568023879692) (lf 9195012228)) (node (lf 24741897609229) (lf 94562295316504) (lf 882806686598266936) (lf 24741897609229)) (node (lf 12249124504285601153036) (lf 8855401024664405458996) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657395039200723052) (lf 115455096930340) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1187983) (lf 1008895936393117712) (lf 7231871355800711905300) (lf 1187983)) (node (lf 33538661834789) (lf 138546787221528) (lf 8560280153176907939914) (lf 33538661834789)) (node (lf 991319) (lf 136347495530560) (lf 991319) (lf 991319)) (node (lf 136905775554793) (lf 122607895412792) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550627475) (lf 1116999922052169780) (lf 891806189405683748) (lf 12550627475)) (node (lf 66524816023577) (lf 1008892084881031196) (lf 66524816023577) (lf 66524816023577)) (node (lf 123160135155868) (lf 8855446081551400173658) (lf 123160135155868) (lf 123160135155868)) (node (lf 2056383) (lf 127550597431391) (lf 2056383) (lf 2056383))) (node (node (lf 15100813457) (lf 6641530507245635469328) (lf 882796790993616934) (lf 15100813457)) (node (lf 1630403) (lf 9298140892434703007788) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 909804096918732812) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 8117369107938839773192) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 7305739390291907379208) (lf 155653)) (node (lf 352291) (lf 9297861653864642740240) (lf 7305793449980110340134) (lf 352291)) (node (lf 97926681079912863791333380) (lf 6715425586424339398702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 1004423672578670604) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033271307) (lf 3342685) (lf 747674511205515276) (lf 5033271307)) (node (lf 33538124849165) (lf 981879282806915096) (lf 1098979471933276216) (lf 33538124849165)) (node (lf 13893198023) (lf 9150593965840568942644) (lf 13893198023) (lf 13893198023)) (node (lf 1974511) (lf 127556167467044) (lf 1974511) (lf 1974511))) (node (node (lf 1187981) (lf 94568939094040) (lf 9002758786880050085908) (lf 1187981)) (node (lf 64324987412501) (lf 1008926169741606936) (lf 8560280157574954451026) (lf 64324987412501)) (node (lf 8120885321) (lf 1008926169741606976) (lf 8120885321) (lf 8120885321)) (node (lf 136905641238713) (lf 111057050353724) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1286173) (lf 100066497462326) (lf 97860561813540) (lf 1286173)) (node (lf 136351858475188) (lf 8265105201110486532124) (lf 136351858475188) (lf 136351858475188)) (node (lf 1826911) (lf 9298276029010826690656) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 134155384815724) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1089541) (lf 3359031) (lf 7453367386077380771848) (lf 1089541)) (node (lf 127005875364007) (lf 9150395787665754980368) (lf 1044926380263669798) (lf 127005875364007)) (node (lf 1035945575865442498) (lf 1008901980485648430) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136355549880550) (lf 1004400583371014164) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 42334217707533) (lf 3244397) (lf 8117396131735627300876) (lf 42334217707533)) (node (lf 16040452267) (lf 963869282075574296) (lf 9003056044246666379320) (lf 16040452267)) (node (lf 1728595) (lf 1080963973643829302) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 945860936248999974) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 810737553593761820) (lf 828743702544842772) (lf 14161436819)) (node (lf 101167217918100) (lf 783712101364776988) (lf 101167217918100) (lf 101167217918100)) (node (lf 104576584825608357357961290) (lf 981897974504865864) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599003) (lf 1004423676336767044) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506840682645) (lf 113260637044800) (lf 7248248868) (lf 121506840682645)) (node (lf 1126004372998078634) (lf 810742495758942252) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 876647) (lf 74771019038728) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 6789068426640514777096) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 8560280116893024223240) (lf 13221666949)) (node (lf 7046897673) (lf 1008885487811231760) (lf 891806191956049962) (lf 7046897673)) (node (lf 50033081294923) (lf 8855274923874838855732) (lf 50033081294923) (lf 50033081294923)) (node (lf 68726792429645) (lf 990873288258060308) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 774704907479523466) (lf 3449251) (lf 891789699281633292) (lf 774704907479523466)) (node (lf 63225610018867) (lf 102259413696536) (lf 120953527566396) (lf 63225610018867)) (node (lf 6241804309) (lf 963872580610621498) (lf 6241804309) (lf 6241804309)) (node (lf 139104664576181) (lf 891817740988891178) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 98966516703364) (lf 107213927022636) (lf 7748542319452104507412) (lf 98966516703364)) (node (lf 100617327796375) (lf 837755296893321244) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 1117024657037197384) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 1099000917913403462) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572614215221262) (lf 1135020366734786638) (lf 1044956066809085988) (lf 86441664369572614215221262)) (node (lf 68723839311925) (lf 94562832351276) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990851) (lf 1044940126038065160) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 990866690986508296) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3457357) (lf 747674506507878412) (lf 7305658333200028598407)) (node (lf 129204227498123) (lf 85767007469592) (lf 8560172053591711318066) (lf 129204227498123)) (node (lf 59928551710789) (lf 1008905279020531764) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943791) (lf 122607894986788) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706439) (lf 734172510832263184) (lf 828743699055018004) (lf 13892706439)) (node (lf 133603213598867) (lf 119852807815192) (lf 9002956971651933814852) (lf 133603213598867)) (node (lf 5839052823) (lf 117653516124224) (lf 5839052823) (lf 5839052823)) (node (lf 16712130743) (lf 882810542673657912) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 927837191689322542) (lf 828753594659684388) (lf 1269787)) (node (lf 3825655833) (lf 85767007830044) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057693) (lf 1135030259721961548) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 1044957723190165586) (lf 974959) (lf 974959))) (node (node (lf 2214830097) (lf 837748699420622864) (lf 7231925408891845099558) (lf 2214830097)) (node (lf 35738222010401) (lf 981879282807177260) (lf 35738222010401) (lf 35738222010401)) (node (lf 134155989721284) (lf 765688908842614796) (lf 134155989721284) (lf 134155989721284)) (node (lf 3359007) (lf 7231889363602151653384) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 8560117987306438590472) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 774698305577123856) (lf 8560172046994641551398) (lf 1466531)) (node (lf 125357547602052) (lf 810743595539005486) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584161893) (lf 105012756578316) (lf 7584161893) (lf 7584161893))) (node (node (lf 10403029131) (lf 3473761) (lf 7305676342096147333132) (lf 10403029131)) (node (lf 11068532865973856059404) (lf 1135001672419213336) (lf 8117450199120411656248) (lf 11068532865973856059404)) (node (lf 13893165199) (lf 9298276004821570879540) (lf 13893165199) (lf 13893165199)) (node (lf 2105585) (lf 134153237332004) (lf 2105585) (lf 2105585))) (node (node (lf 1543675923) (lf 102265520603160) (lf 6789203541226405904404) (lf 1543675923)) (node (lf 31339638464533) (lf 1117024657037197336) (lf 1098993765584830546) (lf 31339638464533)) (node (lf 991329) (lf 1135030259721961536) (lf 991329) (lf 991329)) (node (lf 1153058410315284664) (lf 7248535612) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237020685) (lf 1116992774085738550) (lf 1098976173398310948) (lf 51129237020685)) (node (lf 1531963) (lf 9298167905236374257692) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 630578720997998600) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 6272523563778688778248) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 882780301003620360) (lf 4630585349)) (node (lf 1035923583015338118) (lf 837748699823554576) (lf 8117369126630537445418) (lf 1035923583015338118)) (node (lf 8486466157489704943750) (lf 9298167915131978907694) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 81370236289044) (lf 7315742763) (lf 7315742763))) (node (node (lf 81000834017453136398098442) (lf 3285391) (lf 909804095509331980) (lf 81000834017453136398098442)) (node (lf 11745468561) (lf 1135006070465789976) (lf 990899676335603772) (lf 11745468561)) (node (lf 120410953375891) (lf 1080963973643862070) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 990883183862710310) (lf 16846315731) (lf 16846315731))) (node (node (lf 1946361877) (lf 89620667236380) (lf 990873288056471572) (lf 1946361877)) (node (lf 134152768102548) (lf 810733699129049116) (lf 134152768102548) (lf 134152768102548)) (node (lf 138003542139091) (lf 981902372551442504) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 107764958199876) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117288054694580748428) (lf 131952334995520) (lf 945863679390810148) (lf 8117288054694580748428)) (node (lf 35738222026805) (lf 8264952087519248678956) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892581) (lf 882780300131205128) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 8117233999950018412552) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 9003056017858387312648) (lf 2617319431)) (node (lf 1333122668064702472) (lf 1080943082922934288) (lf 1044928579286925354) (lf 1333122668064702472)) (node (lf 99740291179273090748661770) (lf 98961147297844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824881924623630434348) (lf 1044957719029415956) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1140973575) (lf 3219847) (lf 909804097791148044) (lf 1140973575)) (node (lf 63225610002451) (lf 1135009369000722456) (lf 7453376426261984362564) (lf 63225610002451)) (node (lf 761925) (lf 1008908577555447866) (lf 761925) (lf 761925)) (node (lf 139104664461493) (lf 122606955888682) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838921751) (lf 981879287706239020) (lf 8117513229723985657876) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 8855274910680699322396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555816989) (lf 981897974504865868) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 1004423676739420234) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564833) (lf 1117010368419266646) (lf 1099005860212703268) (lf 1564833)) (node (lf 33538661785629) (lf 1008900880973955116) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315726437) (lf 122604674187272) (lf 7315726437) (lf 7315726437)) (node (lf 3408145) (lf 6272640657369000624136) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40133852274697) (lf 3408207) (lf 882782497342259212) (lf 40133852274697)) (node (lf 6862972516324592599178) (lf 1080949679992307736) (lf 8560199075189475590194) (lf 6862972516324592599178)) (node (lf 59928551710733) (lf 981883680853688372) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855513644349823500462) (lf 107764957872164) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9346855575561) (lf 819744752043212816) (lf 945837291111481364) (lf 9346855575561)) (node (lf 8929061900174174208146) (lf 138546787188760) (lf 1044942872938086468) (lf 8929061900174174208146)) (node (lf 1108007568553951430) (lf 136347495497792) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781943) (lf 909832140437930040) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107144219) (lf 1135002774548742190) (lf 990883183660941348) (lf 6107144219)) (node (lf 35737953542169) (lf 1008892084880998428) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718491165) (lf 8043744299713359953998) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105591) (lf 1099000918718709842) (lf 2105591) (lf 2105591))) (node (node (lf 4362346521) (lf 927820693310210064) (lf 9002812839971183280166) (lf 4362346521)) (node (lf 11806492703664705601568) (lf 1135001672419475500) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449927719) (lf 76972189777932) (lf 7449927719) (lf 7449927719)) (node (lf 3522847) (lf 765686710691774472) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 891787497708158984) (lf 1335429)) (node (lf 1368103) (lf 9150359758868735950864) (lf 8560181054193896308774) (lf 1368103)) (node (lf 98531217821735768226848834) (lf 837765192497971246) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121032777) (lf 105013292859412) (lf 8121032777) (lf 8121032777))) (node (node (lf 13624270987) (lf 3162467) (lf 801717703512834060) (lf 13624270987)) (node (lf 25841409253391) (lf 95662612267032) (lf 8560181064089500958776) (lf 25841409253391)) (node (lf 15101190289) (lf 9150422830154240180278) (lf 15101190289) (lf 15101190289)) (node (lf 7852679219) (lf 860288695038050342) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 117658683621400) (lf 9002812830075578630164) (lf 10134659219)) (node (lf 64325524299813) (lf 6862963500321660567580) (lf 64325524299813) (lf 64325524299813)) (node (lf 991257) (lf 113254932774984) (lf 991257) (lf 991257)) (node (lf 2056315) (lf 1004411581708681284) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280084) (lf 102265520750650) (lf 1044936275599491108) (lf 85837127663781805736280084)) (node (lf 67623924949035) (lf 6641611587432091074604) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827023) (lf 105012487553032) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 7305541231908302716936) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 891787500258377736) (lf 2483200005)) (node (lf 2617548809) (lf 79169937997840) (lf 882798990016872490) (lf 2617548809)) (node (lf 7047028807) (lf 819754093328646196) (lf 7047028807) (lf 7047028807)) (node (lf 16846250187) (lf 1004410478975811604) (lf 16846250187) (lf 16846250187))) (node (node (lf 95117487743115) (lf 3457393) (lf 7305793435686459179020) (lf 95117487743115)) (node (lf 11678351504) (lf 100060658843672) (lf 1044943972181000252) (lf 11678351504)) (node (lf 1089990970752647314) (lf 102259682181178) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389599349) (lf 1098983323579875366) (lf 8389599349) (lf 8389599349))) (node (node (lf 83417800140907063963435012) (lf 1080953531236483100) (lf 7453367392674450538516) (lf 83417800140907063963435012)) (node (lf 65424767508519) (lf 8264952078723155656732) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003542139035) (lf 1135024762163740744) (lf 138003542139035) (lf 138003542139035)) (node (lf 2072701) (lf 1099000917779185732) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489035404) (lf 136352529055816) (lf 1098986069003108388) (lf 990879889489035404)) (node (lf 33539064504365) (lf 6863008545114027376684) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876131) (lf 909832137216704520) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 765686706262540296) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 6789068428839538032652) (lf 10134560903)) (node (lf 90068884532267570048622626) (lf 9298275985030361579536) (lf 9002839868166017318962) (lf 90068884532267570048622626)) (node (lf 120410416439435) (lf 1008905279020466228) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211023) (lf 1098983322371915796) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 3473789) (lf 9002956940865608237068) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 119852807749656) (lf 7748542345840383574084) (lf 92487031301390908245950482)) (node (lf 565269) (lf 8265123232001670463546) (lf 565269) (lf 565269)) (node (lf 1135041812513980596) (lf 882803388063408178) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14429642887) (lf 1116987276527599660) (lf 8560280123490093989908) (lf 14429642887)) (node (lf 1515577) (lf 85767007764508) (lf 1515577) (lf 1515577)) (node (lf 68725718605901) (lf 981902372551442508) (lf 68725718605901) (lf 68725718605901)) (node (lf 140754468946140) (lf 122609103372362) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1564827) (lf 1117015863829921888) (lf 7231889380094826070054) (lf 1564827)) (node (lf 95509714816837451367415836) (lf 927836086473392172) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7315693637) (lf 860268902083624972) (lf 7315693637) (lf 7315693637)) (node (lf 3522833) (lf 7453232278088559411208) (lf 3522833) (lf 3522833)))) (node (node (node (lf 79174032212100) (lf 3195219) (lf 990868890009763852) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 810742494416699416) (lf 1044932977333436466) (lf 8633913991695749628042)) (node (lf 59929625468941) (lf 1135006070465986612) (lf 59929625468941) (lf 59929625468941)) (node (lf 13577380161132323242088) (lf 122608834625572) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224996691971784712) (lf 89619861962768) (lf 1098959680723779604) (lf 1224996691971784712)) (node (lf 31339638579237) (lf 123151745384472) (lf 8560280150977884684358) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 119852807848000) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131065) (lf 1044940129259290680) (lf 8121131065) (lf 8121131065))) (node (node (lf 10537361547) (lf 1116991671687872547) (lf 828755793682972708) (lf 10537361547)) (node (lf 66524279119897) (lf 927827290380402716) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053766813) (lf 9298167937122211463254) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 1098999263142862940) (lf 2056439) (lf 2056439))) (node (node (lf 6510092321) (lf 1080943082922508304) (lf 8560118003799113007142) (lf 6510092321)) (node (lf 614467) (lf 9150548925446248644652) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 891789698409218060) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 7305712368694143107080) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204363) (lf 3227955) (lf 1044909887320457224) (lf 1204363)) (node (lf 30239724199943) (lf 810727102596153360) (lf 8560235097389424853030) (lf 30239724199943)) (node (lf 98531217821735768159698950) (lf 1116988373153087534) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621465828) (lf 1004393986301149204) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 828739301277106188) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 819754091852234776) (lf 8560280143281303289912) (lf 11142328850567594852366)) (node (lf 15034073232) (lf 1080963973643763766) (lf 15034073232) (lf 15034073232)) (node (lf 8255332403) (lf 1004410480183771174) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013723795) (lf 136352529055768) (lf 7453313349478921994260) (lf 12013723795)) (node (lf 101716973740181) (lf 8264916049926136627228) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120770585) (lf 131948912148552) (lf 8120770585) (lf 8120770585)) (node (lf 8389615675) (lf 945863686705791044) (lf 8389615675) (lf 8389615675))) (node (node (lf 86322065875085) (lf 1080966176089964602) (lf 108856349261860) (lf 86322065875085)) (node (lf 138001260109995) (lf 783720897994670124) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101304993) (lf 860280996443275272) (lf 15101304993) (lf 15101304993)) (node (lf 8657838145) (lf 630578721870413832) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 8560199052099731406856) (lf 10000343173)) (node (lf 7046750217) (lf 79169938063376) (lf 7453367404769078444074) (lf 7046750217)) (node (lf 4899512329) (lf 837768491569725492) (lf 4899512329) (lf 4899512329)) (node (lf 68726792478797) (lf 909808494965243924) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95118293049477) (lf 3277173) (lf 8560172032700990390284) (lf 95118293049477)) (node (lf 16107552912) (lf 1080963973643681816) (lf 1044950569250865212) (lf 16107552912)) (node (lf 958547) (lf 1080966172667019322) (lf 958547) (lf 958547)) (node (lf 8389566517) (lf 122606955495466) (lf 8389566517) (lf 8389566517))) (node (node (lf 85771907383428) (lf 819749701120606252) (lf 882786898073387028) (lf 85771907383428)) (node (lf 101717107957911) (lf 6863008536317934354460) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 1135026961187029064) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 1044943978019749958) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 221199) (lf 138549404860492) (lf 1044946171204288548) (lf 221199)) (node (lf 68723570860077) (lf 837764092986343468) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892515) (lf 1004418174752014344) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 882780298319003656) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 7748299120674179547148) (lf 13355835527)) (node (lf 96218878664843) (lf 819740897712504856) (lf 7305793456577180106802) (lf 96218878664843)) (node (lf 1053955576127045770) (lf 98961147363380) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194343) (lf 105014769303588) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892722831) (lf 3383707) (lf 9003056020057410568204) (lf 13892722831)) (node (lf 133602945179827) (lf 138546787123224) (lf 9002920942854914785348) (lf 133602945179827)) (node (lf 7852498965) (lf 9298239979323086733370) (lf 7852498965) (lf 7852498965)) (node (lf 113038991888536552793096246) (lf 1044940128856637490) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1677893641) (lf 837765199141748782) (lf 9003056024455457079316) (lf 1677893641)) (node (lf 66524279136309) (lf 1008892084880932892) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389402717) (lf 1008926169741606988) (lf 8389402717) (lf 8389402717)) (node (lf 1056863) (lf 990907373118521426) (lf 1056863) (lf 1056863))) (node (node (lf 1826967) (lf 774698303697911824) (lf 8560054953404329705510) (lf 1826967)) (node (lf 516143) (lf 1080958476085690412) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 76972189581324) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 747672312182259720) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9664798854) (lf 3391835) (lf 6789149493632830849036) (lf 9664798854)) (node (lf 59926403964965) (lf 94562832187416) (lf 945857082320977976) (lf 59926403964965)) (node (lf 12249124504285601103884) (lf 9150548929844295155764) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1657395039200723048) (lf 122609640030244) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731940489) (lf 1080953530431176720) (lf 7748380189865518874644) (lf 9731940489)) (node (lf 33538661834773) (lf 1135020364117164056) (lf 990902975944425546) (lf 33538661834773)) (node (lf 712729) (lf 138546787221568) (lf 712729) (lf 712729)) (node (lf 136905775554745) (lf 1098979471933562936) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698111123) (lf 1135006073083625524) (lf 990885382684229668) (lf 14698111123)) (node (lf 8120639513) (lf 1080949679992700956) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520860) (lf 9150593986731289870426) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023663) (lf 1099005865245966440) (lf 2023663) (lf 2023663))) (node (node (lf 123156108116112) (lf 6862891436130552741904) (lf 990883183661121574) (lf 123156108116112)) (node (lf 1663171) (lf 8855446056262632734764) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 945860934504169484) (lf 16040911047) (lf 16040911047)) (node (lf 3424553) (lf 8560090965708674318344) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 7453313342881852227592) (lf 286725)) (node (lf 417827) (lf 6420241635954756255760) (lf 7453367402570055188518) (lf 417827)) (node (lf 15302435010) (lf 6862999539014284247086) (lf 15302435010) (lf 15302435010)) (node (lf 9076870068535266164902) (lf 1044912086343737356) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885902347) (lf 3318163) (lf 6789167508031340363788) (lf 2885902347)) (node (lf 59927477723173) (lf 1008900880973791256) (lf 7305793459875714990136) (lf 59927477723173)) (node (lf 16040714443) (lf 9298167918430513791028) (lf 16040714443) (lf 16040714443)) (node (lf 17248952553) (lf 12818677796) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187977) (lf 107213926793240) (lf 765693304540315668) (lf 1187977)) (node (lf 33538930286629) (lf 1080987063388209176) (lf 9003002015344788996178) (lf 33538930286629)) (node (lf 5839069209) (lf 1080983764853276736) (lf 5839069209) (lf 5839069209)) (node (lf 141303956185273) (lf 120952655151164) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15944730714125) (lf 927841589735833654) (lf 882803388063301668) (lf 15944730714125)) (node (lf 136351858475188) (lf 8265123215508996046876) (lf 136351858475188) (lf 136351858475188)) (node (lf 794719) (lf 9298276037806919712880) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 5460866824533992112136) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 872488965) (lf 3424567) (lf 7748515291257270468616) (lf 872488965)) (node (lf 127005875298439) (lf 9297969740255699828752) (lf 9003056034351061729318) (lf 127005875298439)) (node (lf 963883583311200390) (lf 927837185985052718) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355549880548) (lf 828743701672427540) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 42334217805837) (lf 3260781) (lf 8560117989505461846028) (lf 42334217805837)) (node (lf 11745419407) (lf 1008905279020367896) (lf 891820483057057852) (lf 11745419407)) (node (lf 6107619411) (lf 1116992771199664182) (lf 6107619411) (lf 6107619411)) (node (lf 16443662515) (lf 945847187588923430) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 819744752848519196) (lf 9002839851673342902292) (lf 7748434236364146507923)) (node (lf 134152768102578) (lf 8264925057125391384604) (lf 134152768102578) (lf 134152768102578)) (node (lf 104576584825608357357961242) (lf 1008919572671742024) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 1044942878508122180) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682637) (lf 117658683621440) (lf 134148203708452) (lf 121506840682637)) (node (lf 1126004372998078618) (lf 810742496027377708) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 942183) (lf 74773166522376) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 666607515668217864) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 882786900221427845) (lf 3195205) (lf 990866692060708872) (lf 882786900221427845)) (node (lf 1333096278577676296) (lf 1080943082922901520) (lf 8560199070791429079082) (lf 1333096278577676296)) (node (lf 58829979623499) (lf 9150422829054728552500) (lf 58829979623499) (lf 58829979623499)) (node (lf 68726792233005) (lf 1004423673115541524) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 774704907278172292) (lf 3473785) (lf 7748542315054057996300) (lf 774704907278172292)) (node (lf 63225878454323) (lf 102259682131992) (lf 1098999263142838332) (lf 63225878454323)) (node (lf 7852417093) (lf 1080966172667084858) (lf 7852417093) (lf 7852417093)) (node (lf 139104933028069) (lf 1004423674591936554) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237015) (lf 94568939356204) (lf 8117477200926966628372) (lf 1237015)) (node (lf 135801968418983) (lf 837755297430192156) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321755) (lf 1135039055815114824) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672658288700) (lf 945866978798223434) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319067) (lf 981902377450422358) (lf 120953527566372) (lf 1319067)) (node (lf 35738221912093) (lf 94563100786732) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990819) (lf 1044909887320743944) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 1044909887320260616) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3490125) (lf 765688905285795852) (lf 1122313)) (node (lf 102816082649227) (lf 927827290380009496) (lf 882803390747803698) (lf 102816082649227)) (node (lf 42336231399437) (lf 1080962874132201524) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 12818284580) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892968591) (lf 774708755769425936) (lf 81367887282196) (lf 13892968591)) (node (lf 6863008549520194945170) (lf 123151745351704) (lf 8560280149878373056580) (lf 6863008549520194945170)) (node (lf 135804116164807) (lf 119852807815232) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 882806688410271800) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946378259) (lf 981880387217866798) (lf 91263491948580) (lf 1946378259)) (node (lf 8120639543) (lf 927827290380369948) (lf 8120639543) (lf 8120639543)) (node (lf 8389369933) (lf 1117024657037197388) (lf 8389369933) (lf 8389369933)) (node (lf 909407) (lf 115455969452114) (lf 909407) (lf 909407))) (node (node (lf 4362346525) (lf 79169132363792) (lf 7453286337776762372134) (lf 4362346525)) (node (lf 11806208975238779568160) (lf 1008900880974053420) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 801717705861644300) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 7305676339897124077576) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 828737105475076104) (lf 1106053)) (node (lf 3557138469) (lf 774698305845559312) (lf 882796793678037030) (lf 3557138469)) (node (lf 125357547602052) (lf 8264952088618760306734) (lf 125357547602052) (lf 125357547602052)) (node (lf 66528037642313) (lf 76973062479884) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476770955) (lf 3490145) (lf 8117333081340843999244) (lf 11476770955)) (node (lf 11611234445) (lf 810743593928343576) (lf 8560172056890246201400) (lf 11611234445)) (node (lf 16040714383) (lf 837769590544482358) (lf 16040714383) (lf 16040714383)) (node (lf 7986913395) (lf 134148203995172) (lf 7986913395) (lf 7986913395))) (node (node (lf 3422724115) (lf 10939269144) (lf 801722101559345172) (lf 3422724115)) (node (lf 64325255864357) (lf 1135039055815114776) (lf 1044956067077619804) (lf 64325255864357)) (node (lf 794649) (lf 1117024657037197376) (lf 794649) (lf 794649)) (node (lf 1121531563521933496) (lf 14966161468) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51131384569877) (lf 1135007172595253302) (lf 101159096746020) (lf 51131384569877)) (node (lf 33539064487979) (lf 9150666010240467468316) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 860268901815189512) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 6789032397843495747592) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 9002893888271801679880) (lf 1409392645)) (node (lf 1035927981061849222) (lf 837748700360425488) (lf 9002812842170206535722) (lf 1035927981061849222)) (node (lf 4899528773) (lf 6863008549512073887796) (lf 4899528773) (lf 4899528773)) (node (lf 7181262891) (lf 122605479100436) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000834017453136196747268) (lf 3375473) (lf 990868890009960460) (lf 81000834017453136196747268)) (node (lf 16174669997) (lf 837769590141796376) (lf 1044942872669356092) (lf 16174669997)) (node (lf 1089990970954113218) (lf 1116992771199696950) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315699) (lf 1044940128051331110) (lf 16846315699) (lf 16846315699))) (node (node (lf 3556974613) (lf 927831143905607708) (lf 1044916484390223892) (lf 3556974613)) (node (lf 1499191) (lf 810733699665920028) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 1008923970718318664) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 107759388057668) (lf 16846250171) (lf 16846250171))) (node (node (lf 990879889489084564) (lf 138549404860480) (lf 990899676335603748) (lf 990879889489084564)) (node (lf 35738222026797) (lf 8855247897879028072492) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925349) (lf 1004410478170505224) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 8559955857719852957704) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 1098953083654602760) (lf 4764803079)) (node (lf 1400875) (lf 1116971880478769168) (lf 828760191998033970) (lf 1400875)) (node (lf 99740291233316286277107722) (lf 927840484519837748) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824868412175078228012) (lf 105013293449236) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3154255887) (lf 3375485) (lf 9002920912068589207564) (lf 3154255887)) (node (lf 63225878437907) (lf 4832362520) (lf 8560181070686570725444) (lf 63225878437907)) (node (lf 958557) (lf 1116994970222952506) (lf 958557) (lf 958557)) (node (lf 1135043461982863588) (lf 1098971775352168490) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12282159251) (lf 1008900885470511148) (lf 8560235087493820203028) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 9150422815860589019164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869901) (lf 1008919572671742028) (lf 6241869901) (lf 6241869901)) (node (lf 1153060609606975708) (lf 1044946177043005514) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1826977) (lf 1008926174237950042) (lf 134148204101668) (lf 1826977)) (node (lf 68723570810925) (lf 1116987273641459756) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047258181) (lf 1098983321566609416) (lf 7047258181) (lf 7047258181)) (node (lf 3440913) (lf 6789149491433807593480) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4899086345) (lf 3457359) (lf 891789696731217932) (lf 4899086345)) (node (lf 8633913991695816810658) (lf 1116978477548142616) (lf 9002920932959310135346) (lf 8633913991695816810658)) (node (lf 59929625468997) (lf 1008905279020564532) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974385) (lf 107758515421220) (lf 1974385) (lf 1974385))) (node (node (lf 18143082815497) (lf 837759150552727568) (lf 990873288056274964) (lf 18143082815497)) (node (lf 8929061901273685835922) (lf 113254932774936) (lf 9003056050843736145988) (lf 8929061901273685835922)) (node (lf 999917328870719638) (lf 138546787188800) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577650871) (lf 945857083193573432) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959644179) (lf 819754099167117364) (lf 1044926379994693668) (lf 3959644179)) (node (lf 66524816023605) (lf 1080949679992668188) (lf 66524816023605) (lf 66524816023605)) (node (lf 105181121531399715726917660) (lf 8265123247394833252438) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2105583) (lf 1044956066809110620) (lf 2105583) (lf 2105583))) (node (node (lf 6509830169) (lf 963849490866044944) (lf 828753594928267302) (lf 6509830169)) (node (lf 11806492703664705568800) (lf 8043708252224643252268) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986798663) (lf 882810539720867852) (lf 7986798663) (lf 7986798663)) (node (lf 3178789) (lf 6789203534629336137736) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 909801896486076424) (lf 1138823)) (node (lf 3691372583) (lf 783705504831881232) (lf 7748542329347709157414) (lf 3691372583)) (node (lf 98530627489893313900199942) (lf 95662343979054) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487820872) (lf 81370236092436) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476885643) (lf 3195235) (lf 7231925394598193938444) (lf 11476885643)) (node (lf 61026049810471) (lf 1008901980485435416) (lf 8117477220718175928376) (lf 61026049810471)) (node (lf 16174932113) (lf 9297996782744185028662) (lf 16174932113) (lf 16174932113)) (node (lf 7986896979) (lf 105014501015590) (lf 7986896979) (lf 7986896979))) (node (node (lf 10403094675) (lf 117660831105048) (lf 828743699323617300) (lf 10403094675)) (node (lf 64325524299797) (lf 774704902110019612) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120967241) (lf 117653516157000) (lf 8120967241) (lf 8120967241)) (node (lf 8389615731) (lf 909834889686761540) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280076) (lf 927843788759089210) (lf 101162317971492) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665754) (lf 6715398563727063498796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 122604673597448) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 7453115184498247565320) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 9002902895471056437256) (lf 4630683653)) (node (lf 7046750245) (lf 1008885487811166224) (lf 990885382684377130) (lf 7046750245)) (node (lf 4899528713) (lf 7896026217641687826484) (lf 4899528713) (lf 4899528713)) (node (lf 16846250155) (lf 891794096455729172) (lf 16846250155) (lf 16846250155))) (node (node (lf 95118293049483) (lf 3482023) (lf 7453367388276404027404) (lf 95118293049483)) (node (lf 16107552940) (lf 963870381587218456) (lf 990902974870536252) (lf 16107552940)) (node (lf 8929206034056095482002) (lf 927843783054721082) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867061) (lf 1098969576328912934) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99516339626131) (lf 1134996726765027356) (lf 7748515297854340235284) (lf 99516339626131)) (node (lf 65424633258023) (lf 8855247889082935050268) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855819) (lf 1008926169741606984) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 945864779774967878) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270363) (lf 138549404860488) (lf 1044943972181000228) (lf 270363)) (node (lf 33539064504349) (lf 819749694476828716) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925351) (lf 909801897895477256) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 801715503818375176) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 666609714691473420) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 774704900767711256) (lf 882803388063383602) (lf 90068884478223274941366282)) (node (lf 129206509461643) (lf 1080962874132135988) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584210991) (lf 1099000914557960212) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 3506557) (lf 8560280119092047478796) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 123151745286168) (lf 8117477227315245695044) (lf 92487031319405306755432466)) (node (lf 958485) (lf 9150566947541339553850) (lf 958485) (lf 958485)) (node (lf 1135043461982748852) (lf 882810542271004722) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14429905047) (lf 1135001675037114412) (lf 990873289130475540) (lf 14429905047)) (node (lf 35737953558581) (lf 927827290380304412) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398229021) (lf 1008923970718318668) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105000128732) (lf 1098989367538212938) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1826971) (lf 1135030262339436640) (lf 7453250308979743342630) (lf 1826971)) (node (lf 532543) (lf 963864884029227052) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 666609717040283660) (lf 7315693605) (lf 7315693605)) (node (lf 3293461) (lf 7748380183268449107976) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79174032212100) (lf 3342675) (lf 1044912086343516172) (lf 79174032212100)) (node (lf 1417261) (lf 819749693805658136) (lf 9003056040948131495986) (lf 1417261)) (node (lf 12249124504285601153092) (lf 9150512901047276126260) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13577380161132323242088) (lf 111063492804644) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224996691971768328) (lf 927831143100301328) (lf 6789149498030877360148) (lf 1224996691971768328)) (node (lf 31339638579221) (lf 131948912148504) (lf 1044943972449714246) (lf 31339638579221)) (node (lf 794711) (lf 123151745384512) (lf 794711) (lf 794711)) (node (lf 8121032761) (lf 105015709368376) (lf 8121032761) (lf 8121032761))) (node (node (lf 12550643867) (lf 1116991674574110772) (lf 93462515236900) (lf 12550643867)) (node (lf 4362543129) (lf 963856087936237596) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218653) (lf 9150666042126304673878) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 1099000919389798492) (lf 2056431) (lf 2056431))) (node (node (lf 10805813393) (lf 1116971880478343184) (lf 828753598149492774) (lf 10805813393)) (node (lf 680003) (lf 8265123224305089069100) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 1004411577950584844) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 7453286321284087955464) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335435) (lf 3277107) (lf 74774038937608) (lf 1335435)) (node (lf 56628540203047) (lf 810727102864588816) (lf 9002956955159259398182) (lf 56628540203047)) (node (lf 127008023109831) (lf 1135002771931004974) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465828) (lf 860280997248581652) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1155085) (lf 3342691) (lf 7231952416195958210572) (lf 1155085)) (node (lf 11142328850567594819598) (lf 98960341893144) (lf 990893080339775544) (lf 11142328850567594819598)) (node (lf 16107815056) (lf 1116992771199598646) (lf 16107815056) (lf 16107815056)) (node (lf 7718199347) (lf 1004411579695415334) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161207443) (lf 138549404860440) (lf 7748461254658811691028) (lf 14161207443)) (node (lf 134702591025331) (lf 9150359765465805717532) (lf 134702591025331) (lf 134702591025331)) (node (lf 12691900407449786056728) (lf 136347495530568) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 8255135803) (lf 945863680263340100) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230805) (lf 1116994973108994106) (lf 111055640952868) (lf 121506572230805)) (node (lf 138001260109979) (lf 6715425585324827770924) (lf 138001260109979) (lf 138001260109979)) (node (lf 1153045214564941984) (lf 860285394489851912) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050873) (lf 666607514057605128) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 909801898767892488) (lf 13221568645)) (node (lf 3825508361) (lf 927820693310603280) (lf 8560172049193664806954) (lf 3825508361)) (node (lf 57729259970569) (lf 837768491838160948) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930637) (lf 1004413777510744084) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6346382602072256233604) (lf 3252619) (lf 882782500026875916) (lf 6346382602072256233604)) (node (lf 16107536528) (lf 1116992771199516696) (lf 115455969345596) (lf 16107536528)) (node (lf 679957) (lf 1116994970222854202) (lf 679957) (lf 679957)) (node (lf 112434676557187077582389300) (lf 882810541734133802) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 98966516703378) (lf 837764099630121004) (lf 9002893894868871446548) (lf 98966516703378)) (node (lf 135802102669491) (lf 819740898383806492) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 1080987063388209224) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 108864469827654) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778267) (lf 981897979403911246) (lf 111057922768932) (lf 778267)) (node (lf 68723570860061) (lf 837764093791649836) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 990896930509520904) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 891787497707962376) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3293515) (lf 8559955859918876213260) (lf 11208417415)) (node (lf 129204361732267) (lf 837755296490422296) (lf 7453367409167124955186) (lf 129204361732267)) (node (lf 1053962173196812426) (lf 927840484519903284) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194319) (lf 122606955348004) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222795) (lf 3408255) (lf 1098955282677858316) (lf 11745222795)) (node (lf 102816485367955) (lf 5100863512) (lf 8117513256112264724548) (lf 102816485367955)) (node (lf 7852302357) (lf 9298276008120105762874) (lf 7852302357) (lf 7852302357)) (node (lf 16712130803) (lf 122607492759602) (lf 16712130803) (lf 16712130803))) (node (node (lf 3825410069) (lf 95668450885678) (lf 1098959680724369428) (lf 3825410069)) (node (lf 4362543159) (lf 1080949679992602652) (lf 4362543159) (lf 4362543159)) (node (lf 6510321693) (lf 1135026961187029068) (lf 6510321693) (lf 6510321693)) (node (lf 1007735) (lf 1004423677276291154) (lf 1007735) (lf 1007735))) (node (node (lf 1564815) (lf 783705503086870544) (lf 765703203366191142) (lf 1564815)) (node (lf 1564859) (lf 1116987273641525292) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 860278797688422412) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 9002758780282980319240) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9664798852) (lf 3490139) (lf 747674507984289804) (lf 9664798852)) (node (lf 33538124898317) (lf 94563100622872) (lf 990893079265771576) (lf 33538124898317)) (node (lf 1695823) (lf 8265123228703135580212) (lf 1695823) (lf 1695823)) (node (lf 1657395039200706664) (lf 120959097602084) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731940489) (lf 1116982327450206224) (lf 8117315071340380995604) (lf 9731940489)) (node (lf 64325524299827) (lf 1008923970718318616) (lf 1044946171472969802) (lf 64325524299827)) (node (lf 6510272585) (lf 1135020364117164096) (lf 6510272585) (lf 6510272585)) (node (lf 136905775456441) (lf 107764957872188) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627467) (lf 1135006070465912884) (lf 1044928579017981988) (lf 12550627467)) (node (lf 136901614297269) (lf 1116978477548535836) (lf 136901614297269) (lf 136901614297269)) (node (lf 1135030266232520860) (lf 9298167939321234718810) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023647) (lf 1099005860212703327) (lf 2023647) (lf 2023647))) (node (node (lf 1335331) (lf 702640711002193936) (lf 1044926379994873894) (lf 1335331)) (node (lf 1728707) (lf 9150593961442522431532) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 945832893937762316) (lf 16040911015) (lf 16040911015)) (node (lf 3457321) (lf 9002812823478508863496) (lf 3457321) (lf 3457321)))))))
set_option maxRecDepth 524288 in
private def p35852 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6aa87ed0fd2841510e151809304e1510630185fb0e1510b60318605085950fe10687270e420bbaa1ec0e301be008a904c4bd09ae134c89b4ab3a4120ddc559543b86ee0d7c52e5209959e0d9464c44b387fe12ca87dc4d709a643ea87ed43b21fa137c904543b8996131c87d543983ce0ec40b581948fc7210c3f1543782e21c7c2538526a86b1c9c1d2440d807e1032a19c5fb0c4550c628a850d09f62bfa32dc65d0cb61722a16c37d06ce0de45584fad817606ca7c3d42d1f5a063c0c88f869f5b3eb40c58f98a85f17ec30f542d9f4e3e440c6901aa857015ca14c03d00e9509e1548683056d433e2328473219d506689f84bf25c912ce35884b2957f506455f542582ea02dc0d554238f421d42a10d105243e132490844b3824a12caa0fcaeb00d62922a0ec3fd0c72172203fc041051e01fa1d3c3df074d506e31680830b56095c44f8809906a2022a0cc37706ca327a55fcabf06be2b6aa0bc11b0969505601e813d2827006403a541182fe0ea2a07c057045d50362c88593095d17fe30185ff0f0d502e12d83a485ab081c16a540987fe046c25954078e4e0e9a667ccfb16fe0ec4667539d8f424e72a02c3ff09652ace559835f159d500e01e807aa6b708242fd822a90234d6c4085401819e0a7a1d4c3df07514ffe1ef872707514ff60bb81b0a7f718e404d8272a7f319a433285c8a19b08140418258a193322464093e9191942de85b90c92176119486c50c9a16e432423190bea19311a485bd0cd219211bc85b435d86ba4fe49fd8c3106f630e29fdc36106d231629fcc35d15562a741b18a9ea7ef1dd43b587108f730fd431787b927e94ba6235846725d14fd6102808904b1212e443884a8faf221c3eb53f38d121a0c3c35049a08241242639028a7e311bc2388f9ca7df16dc2dc8732a663181499853ed8ef61ddc3ba822506a6076415553eb8cae0f74067829ca7d31e3438d863f0aaa1d249f3c67b27cb234446988b0a7c71e441f553e18b0e1e642cc4759817602dc3ac805b00454f7e2e9873d0c9d4f762eb862d040a020c9c7825727b74d5c3f753d9a77a1e7c3c353d78dfe1c1c3c353d585560254073845ca7a7022412b481b9196206a9e8d3d10c82190c6b253d197ce18fc60053cfa79e176c2eb92f0a79f46cc2e991b4a79b049425b53a587ae4e929e5c02d080908b61048063055208b29e4c33b26614f1e048845aa78b05e40ba845aa787237440847df91a61f7a9e0c67d277f4d6c43553bd8e461c842e440c98c6219b2062c0c5002203229ddc20904594ee6048845ca663082499853b78bbe1c1430f45258a4a149c23693b5837a03ca9d9c7250aea1d529d8c16d0a514ebe32b867ca75b024422f53ab8aea1d5a9d4c79f0f0e1c8431a85c8a74f161c0fa93a50b3220fc447c891111d4e960fa83eea74701049af8022a7431c7c0b88396a73f0f7c397939d8cb61e1a9cdc59107be1cc43c3440b808a102a0dac6b1024a0baa0d9c1b3038e06d29ccc37706ca326a466c5f300a2106a3dec7f1119a1ef29cbc315050e084a389c7270f0d1c3e389876d0e1d4e5645287f28277061409d53938e7611d432753918f5e21129c7c20100620a24109538d8c56192a9c3c03b270d4e2e100831504f2084a9c4c73d0c994e1e07f80c2a70b101432793839092229645f88a4a6f3041c24f4801a6f220029c0c03b26e54dfe3778157069d4df60838078a6f7184c325485b90b64de64658844a6ef005c0088078a6eb005c008937381fe01da9b8c1a902794dbe357873105d94db62ed831904254dae377815709e14da642d88cb0f85051637d87010f0d04fe0a28013027d01fe04780be80fb01fc007807ca6cb0ff49b246518bf60d0402f822e8c9b19442d0864ca6cf4d7c09d53658c72026c22e53638e5e0e929b0c08f054209c29afc117022a07829aec5950cd6124298bc28122f91d660ce81a3016e078408a93168eaf1d5c3b58758a62f08240608023033a068c98b532b841a0c849954857910e215a9adc8dd115d213e465885a8f5f1ebc427535982320502432c8b710c94d5e4658800a6ab0a048cd5353803a050a003c007000618b412b48a18bd210623d9c7b311414d4608d813c903f007409e47b58f6a207a428c7b310a110261fc84088f7311343dc8806a69f193c42d88cb11454d363c6867c8ff723343fd534b8bc24d261fc840a881f0fe42f1840ea68f1a2c310485f8232050a3dcc7b910bd4d1640e8803917e200a9a1c11b02854d060f7858700d6166499fc0f7267b22343e8c8b70fa14cee0a8815500454ce60a9814f00454cde39281790a7d4cd606780f4a667191c052847aa663018c11743ed87ae0fb2997c093054609d236bc31d02320baa368c6d70b621b421aed32f26620dd41ae8ab0a6634cbc64f835b15b54cbe1b7835706da2afa996c50f0a1a13dc580532b82321a9c1755329839207440d8532782ea05e422f5325a64a4a642399288a64b11b42339290a64711cc95453218ee61dc40cf81a503c14c7e0e581d3036142be85790b308e24b12857c47308de42ba98ed31f263a4c848d382f524b54c7e98f830b05e60c1c8c6532185f20c3c8c2531da63a4c7e98f82ff062a460a98fd19905f6495298ed18f249e0c0c942531b8ee61dc498cc05b262f017c0f053158086103a989c0410285453625d84cd2299) (ReplayFast.packedGroup 6 0x223415794cca683028c2b1879926822aaaa66cc110fa2532e06780f2a99315943c78598a98f223445a87d111124f0c0678657275e234c11e80f4a94b0f2ca5246dd8e3a0e622d5c6dd0b5553163c894c387da53063a494bf915a20e2a5ec481088611146408725290152ee0f880a5293552e603680f4a96f07d49f154b580861022a59c1bd293552c63fc884ca95f1c7c2228528a95b097c31d54aba6720d42a54c0d50905529e9d480f2a94b079c2b293e281731cc42a140b5817202d401154a38b061502a31c65528c552860688483087219f2a4fc0cf2935527602080c0a9370fb4a3380f2a933195ca359497a8b219eaa4ac74929271f8c46c549182e21c7c1cc548f80de31a2a46c1710a510936126948b86ee2aaaa44c5fb290f015c9dd5401a802166263ec7a90b1e12642498c73144a31a463b806f03e2034407a87cb0fa24f0c435883d07ce0fb41af82330eb630e4469848109060f846088445082619846408c7d0e4a1bbc3c354858bf64eeaa41c79107d952060bc8540a8ff1954240547d80de03d2a3dc605085551e60b6855928ef1c6c2945475906a235aa39c5d728e30a249c793950c9d51be0c087310a8151b609681948cff1df427946798cfe1d6c33c546b83ce51a63cd83eca8cf1f4c41f54658f3a0fb29f1c79d27c5518e0688480a8c3177c311545f916a19f2a2ec16b032d516e32a84130905516642088baa8af4f2c03c545581ee028c6395453893212546448c7728a3184c32a867ca89f1664a26c88f1171511643587caa887041c03e54378c264ebaa16c659053d506e4358482a83303d49d4867ca8171c6c29354018e9222b444553e387da20fc9eec88f0b314f5640487eca7a705e4640533f83e6029499f8598a797014c02a81e0a76b4ed40cb53b181e619ec9d4c7d511754e9e38d88b6a73b034407a5397916a19ea418c83111254e4e09286b105d914962c485248eb301043ac538b87fa4ea29c2c20528354db61f89384a6c30ff49ea5335a4125062974c5d327252afe1eb93a691c30f7ca2248df8b1250da46ec46d25d1236e391939c8f7302243dc48d387ba5002468c3e32815232ea168abe918b0f5c9f148c185124f7245fc3f1279522f631793d2916f16249d848a187e62282448c03526d9221e2ed938a90ff082c9b042d1840e0b421f7c3d707dd0a761ee829c84ab081412a4259840a096212bc20504ad11461fa8450908707c499a45998b0e166220ac3f30829106e1f9841a86730f6c19c42218406088214fc3dd053d0a661ee8298889b0fd4226429b87ba0a6a129c20504a5084e100821285af081c16b42d3840e0b4a1f5c3d707d50fa61eb83e887cf0f5c1f3440587e2101220bc3f3082d10661f98418883b0fcc20e44ab87ee12aa294c5890a5112062c684808fcb210c3f2484190862102418c8431061206642188188fab210c3ea41c5912207123f0c8910fc1219e448886690e322444384835912221fa3e9c8910fa51fe641a87f88f9320d43e447c1906a1f02410c83510410036443800c8f8f221c3e348b5916e22d2437c8b710dd205645b8814901f22dc40747ff916e1ffa411c8c5104522b646988d090fb234c43e486391a6218a416c8d310592036469880c9137237444d47b791ba1eda43dc8dd10f521ae46e886a90572374415482591ba209236ec8ad0db9227e45688bc910722b44414879915a21e242ec8bf10b920ce45f88328f8b22fc3e24895919622523d6c8cb0f591da64708768913b237c3b4489b91b61da236ec8c10db916ae44d85aa913322642d54897912e16aa44ac8950b551fb644f85aa8fd722742d541c58fd607123f4c7e903891f963f681c48f6f1f940e2400d8f6e00323d8c7b100191eb63d6800c87b308042e99396872f0f641cb439987b20e62293c5890a4d120e2c6848288970fd4225444f87ea113a224c3f50891453626a914ca86b082ca21440d87be50d21fcc3f90819503e104940ea83b082ca0e540787be501aa0bc3ff282d4f2630293c8a89707cc9f053a58f3a4e929fac62f27e94f161fe93c4a78f0ff49e353cd8d624f329d6c3fd27594e3e2eb938ea6df08349b753a187b24e829dcc3fd277123361f988cc88170fe4205531587f24c529b1c3df26c54cde2ba933685570f8c15544918b2a1242136c20b04d909c6105827084df082c137440787f2101a230c3fd08c1116e1fe845a88b30ff422c46d7841a1b5a1a6c3e106990d461f0835086a70f841a944af87fe12ba1d5c3df07550e961ef83a487470f7c1d1422f841208ba115c209045508c6104823084e7082c139532f84164cba173c20d05cd0bae10682ea896f0ffc25b44b187fe12c2114c209045110ae1fd842a89eb164c27a44f38b2613ca278c59309e10d2e1f0834a869f0f841a742ef841a0bba174c20d05d10bb610682ec84eb082c13a442987f610a2212c3fb0849109e1fd842688bb0ff422e445f87fa117a25ac3ff096913b62c984ec89df164c277459f8b1e167a2a1c5910a8514fe2c8853e8a7b164429e45418b221502993c3fd264d10b61fd842ca81b0ffca0653fb84164fea9b5c59326d506d610681b4a6ff0f849bf544980864d2a328c2090ca1511e022840e8fb723143ed422d8c0a08b23f3c7e7038943ee87d910509aa48423fec8c50ff9209e4628826a88b096c1d1542182ee)) (q (ReplayFast.packedGroup 6 0x396417d8e96aa2b0e0474a551387be0f841748c890d4e386c75a83191cb154461f083e32a1f015c114550d8cae19eaa85c3c511895426a848c4b076630f2a84c3b9078a32ca412c825106d541e3cd949b83e2526a355c6af0d55541638e8748aa07178c98a54dd81aa5372a80c1810e6214faa7fc7a70e1953f606b80d9004553ee3d394f2a9f3519c1f754f782d61c741cb54f58dda0d4aa79c1f90b3d53c636d814d067153b62b2819698e715b4639489d905a2272639c3bf18e54f4632a867aa747023c10593a297fb53b49e88bfca9db4f446c186471ac1538e286850b15d5536e0ab84f4a99f1c6c6404bbb8292052c5dd52fd82e606aa96bd0b711ba4b5c23992fca99b048c08f81e0a9932a3431f8a88a97b190c5875495a92a15842b28a64a92b2bec2b18a70a91f07b41e2879106da0faaa46c3df02ee0782a45c177075151960228140a8a707d412883af0e3e05c4a328399288b20b441c540183ea5192407c71f2919202e12883af051a202c40793c3107a0a743ad83eca7d705dca034c698ada18fc3c681e9299231a464053d383ca1e3405186dc8c4f226ca7146258c4a16b431353b583ca1f4c3f093b4a67b4cf407953b184b60ea24bbc97701e54e5e01d80bea68304ac0f18194a67f07a4a6453338e361d2263bcc77032943263ba86e90dde502429f4c8d85864e82644c11905cd32160ab84f299031e3ca004c7d8fca21ca63bc7e1105d31ce0b5871d292a065a634c88d0ec24e5a62cd4930e8d311e0b68526987302ac608c7c91099211e3d9884697631cbc13183a896730f7ca6d4aab807a515a512c03f081125ee0bc8573036125e62d785bf0da5111e130844692eb511424048b38bbe1b4a436c599267a532a434c1eb00d603d2421c3ed032e1e263f0883e8ed3034407946dd8c7e5332223c2e300450936223824d18d212642858c84849b1b742238105191231643cd948b092a31dc32a8c7303f609345d886430cf622ec4209469078e0f241d78769167109366448c590f36111ca45849518ee195463482ad182203543099453116622bc45d87fd2786210414f83ef047208cc12646dd98b207b4555452582d6149231ec17302ea008a292c3bf0db9111e5128c7d267e111c346849318e631a463b948f01a2149431e8bb1014a03cc3e5886b18b253946468755297a1c9c3ad8c47075e52ea31ec0d103f20abc62c8c1100de210c3e5886b29be18f464080bd02f206c2292c0d10a4a2ec4052933301e61f5443445258aee32341578c590a4a3042223ca25291e4cfc223878918fa07e4644878d191a15dc2cf444798e63224512844717620294321868f18d11ae635294088d1f184c0378679275203da223cc73191231f499f81f9144a31642238c690c2601bc35c863f0cf222e445d87d3108203dca34809f27a5111e2238c1118b20f8c6398c8918fa4cfc0fc858f0a8a15cc2bb8c81191a18fc38d94c30766311c0bb88e104b60ea43bb872b0d1e032c0f082ab023a0d14175468fa67e31f42bb8c8d088e304462c857319021c6c2a28c73191218fca6183b3188e05dc12d83a90e561ddc47083e303f2163c51294cf013e06ac08c82eb0d1e31dc07381e1068a0aaa347c655088a1a3a223c27718e6322463e933f144a3164223897510d925de3e887e892eb195c06783dd12f625dc04f80bd016e4ec4079863f0f961f4464693c3107a1e8c9d9875511a60fbc64087750e2a08541aa858911360cd4a558c3890db4cfc63e81f9191231cc62c93fd188e4d0435ccc8d0f46167a347c67b277e12022f8c87d10d9111e6448657144a0f74639933f18fa25e44ba85450ae615dc6408c8d2192162431f871b0766533433d8c69117222bc458840310ce4f0c44d88ad08ee4fac46985f10e86111c86686b90d1e4f52a71c8af0cf5523e0f58aaaa833184c0379418a67f31f45128c8529161a34a718bb118e653b462c879d291e4cfaa77c17727fd53b62b08549191a4ecc64054e3a916289464281f318fa0abc62c8c110f3a033c63994e30b3222343e8948f01e953ae2f186d2a9173214644879918b231cca45855b157d53a63b687750ea922ae3e488aaa9cf1c8c13a8290a9cb1e441e494baa66715142b9857719023234222933290df1e8c40cc7270ea91da66238c8d0aee4ff2322c7910766526a31ec1f90cb2537c2408c81088605e429e81af0b57046c0a045258f221964068858d07ae25e44ba85450ae6320438d94df088a100c436887310de218c43e87d5103221043b484770a4a234c1f783350be21a5c31e8645094e16aa9a0c79b0c7e1c741d994c30a8a15549a054e38ac215246468c810f424ecaa70c6e70f0d537e22294dd8cb21202a6dc72b074e1aae3558786a9b3196414e54d78f661fc2a6ac033015d534e31b8274a8ab1cbc1d453d3a7fa0ecc6235341a7a606c263eca251672079463980a326825154346849318ee034407987d1107a534c60882af18b22ec40629483078e323463e906aa9a7079405180d101e61f4441e87cb10d61964240844519023164a418c8d29a31c942b88754a8ab32245128b3918b21e6c0f294550fa220f4a4583eea8ab0794a479454a99f03cc3e988b90cf2184c63454cd819e195c9d854838796520aa22d44501e54d065128b3918e6028c0f28c850ac64d046448c590f3a4f8c1e385991762) (q (ReplayFast.packedGroup 6 0x3cfe1f182bc9e7b18b49744f27a72a192a785c38f2a713b761f083889d8b1a94a024c05871e3afa103cc051c36081a757c5bf04e939ce04180851d7e555c78b4e59900210126ccc26f1b3209b2103ceaf040e382670485d10b9e39b2704cf270bba3a12103ceaf040e30126dfc11905dd36d627e841a9023543440888d29b63135470a4d9f8a5612ba3f5c7730f021c42167c2f31ccd0b3600782c780320502162c3e12a31081e162820705e255741638e8506063b72163c2f12aba1acc1f082c71cc20be4a8c8e62858f0bc4aae83e107c60c0c6cf4207840e3c9c7369511048636aa103c2c51cb20b3c34a8e09040e39cc1218e591e7e0b1c9bd8db10c5a555c76242079c12081c74382431b69081e70484310bd21a5410383f107be0f841f18f0b2a223654027802d045208ac00b85b704ea397431682cd0fd639dc42b8dbf08b93c2e34a83df07c20f8c1218229045654449bd80170b6e18b413a8d9c9c13396479e8e851ef254446e284331e163824239938f296222fa167d55f059e3b72aafd55f059f0f7c1f083e32ac608a2162c3df07c20f8c16282cf2abe5584ab1c01905de16e4115556187c20f8c114555f87c20f8c7308d9f8452015c1218d9eaabb0f7c1f083e305d20b9c2dc801904613b261ef83e11e6254bc76b42cf87be0f847938f7d1dba550435382e906423d842648e48858b39641ef83e107c6081c1678f271e7a3a147bc83f12a2237142198f0b1c1211cc45f8845109a1fe49c782c5045208ac00b85b70bce09d444a862d1d913c2e72c8f3d0866013c01c83e107c63c2c7a7822b07be0f8c2db85e7059a3b24aadc08f04e93c2e72c8f3d0866013c01c95571d9209f472c8f3d07c20f8c115955b10b21fe410982fb1e15556e2db85e7277236fe23f84189143020c05542cf859e556c45095111b5522864508db5aa223722450c2c71b62555c450862d2ab922861638db126f61a7c4504db1aa2236d2450c0391cb20f841f182290456544445080170b6e36c46dc87af08be10c4422852b080a11bc6df537b858e0fc4ab08207112e2144450ce5907c20f8c114822b2a22012400b85b71b6236d422e843108fe2282163c03907e25584103844308ca18acaaf82c7058a1fac44c884b114a4dec20255619cb20f841f185e70bd208c402b8db0aabf1dec1ef878507c20f8c13b955f0b6e18ec118801704d90b1e23280391cb2084c3fb884b080a10c4a888db0858b0f7c1f082c7058a324aaafc3df07c609dc13e826f2abb54446ce555b859e54446ca42cf840e39641ef83e107c6090c114822b1cda39cc7438049002e16dc2dc85e707e200b421f82751cba18b41668e7708ba11fc45087af10a2211444b88bf0d3e556c73c42cd8c5a0fc410383df07c211940448405108a22543d682cf059a324aaadc3e107c611bc2398e7f1bb614ac04884b508be00642db8230aab30bec77f555787be0f8caaac639013609d2757cc0507c20f8c75785ad0455554e0078408aaa318b444a554f8c5e1132aa6c2f10701552e0099348aa9316dc22e4eaf9d5e3012aa3c58d01aa071275ac9e306c6279a758c47f01d619bc24f4eaf87c20f8c9a4800f045139661f083e30c0a018c1184e1b87c20f8c9ad4d998b6e005c1184c059b32386c6028e589d5701dc752c0170181301660284cd1d553a663c48194980b366470d8c051d5e547474c8eb11b32386c0ed878109e612ec2698ea50d723ad2758cc051d5e17e46cc8e1b2a3a3a642698eb50bbe4d1a750c68b09353a5e3e380ae9d2b12149b24c05980a3a946cc8e1b097639667498e98980b39642e88e971b32386c60282f11d62102c74c803904261fdc425843b080a134c75a86a5282e14ac74a8ea0882b17a420a4eb19b32386c72c85d11d2e301417885b1282e14ac7508e931d3200e410987f71096396401c85d10876101474ac4651d613a4e02284089b33366426b8eb49bbf14ac9d64d999d2630141788d991cb200d474a87f70fae04d426a8e992a06377a6ccc4d502ba3a6444f8d98aa6f02140574e959d2e396401a8201180a0bc410988910b96177475a8e9907f2366472c803507c254dc2e88eaf047e3a54aa2c705071154de72c8c0505e23a5c109489f8bc60fe23fac05926e51afe3fa889f0d7d3a5ea9b8e969bbf377c0c58e969d2704440878ea52a823a4aaa1c5e1080d55061ef83e12a7f049435882eeaa7b2294324553baa4e02aaa9cc003000a09649a282d6aa6f39641438eb0aa6b0f8ca9055339a1e0da464e551387be0f8ca89553199420d9456e552f8d4e0ba2a96c3b1189154ae04180aeaa531cd436a55278f8a1fcaa8bc1a9262554565968b2b07662ceaa89c08f04d93a4621c85e9009e106a602c3df07c2301474982e9036a32243538ea51c36132c75a4c059cb2544c1f08c051d6a0c0c618951b1d2a0ddc54e4c059cb20f84a8b8e5907c23014a9385df1d5e0904a8a4c0587c20f8ca898c0507be30bc72c8b9f04a23a44136808f1d620a246ef5527aa263a5c1f08c3107be30bc0e681d5071e0ec47488b29051e06ac7588ddf081630d42398e98aa3354641c1551387c20e04a89551d8bc2102aa89d5132a3a3a52a92c5e107f1548e1f181072a431a2c15e551f8d4a505aa8ec35f06ca2a7aa8dc3e1070154663b983e10f020e04385551785ea5452a89d5131d26) (ReplayFast.packedGroup 6 0x8a275cc5930b2a3ae42168f449e4b148c7924f4d81d619bc2504f25aad23d7c25e8f768a47562ca2385231e4a559c25d8f5e8a473d34266846b2ace027c2c781cf03ae164479085231aba157c0d88b789e9b559c7a48f4d09823c6aac5d5671c8e12e47214e2f8e8238baac4c5d11f0300c41094f658d4e046419082ec9bb717746ed4f2b8b2216549e34e4d9f02562479594471f02559c7b284bf1c995596a81858f039e075c2c894472ac956267c0956709763d927c0cf812b12135c72655899f0255a425e8f64ab0f1de43b8858f0b221d442bc55618b261654ab05585852603ac15a4f3d85063cf2ac1c5910b2a026c31c8460ab031a9c176457d8e6a15f2abfc58f0b2215e2abec5910b2a116c22c957b802255e62d79348a9b30354a6c544da89a1662abbd45f07dd5136a26867caaeb1e6c1f4545fa8be20f2ab9d4bf0e8d55c600785ad269155be25d95691c0155b602b9402aad70cec1c055698b261644ab155678d4a5032ab2c1ab0af5558e08d84b0a79b0ffc9e64df79bee10b46f1556180b2109aa59c7a30aee53ca421c56d014607943c683cb2966210aaafc73103020ea2aa0c3cb077e2b0aa61c7910e36530aa3dc06328f554d63d287108e271e8438955298bf639daa88c49308b9536e13d8feca6f717e421453719c9e101a9a7c63908bd393e01f80450bc6178425f8e4ea6870a849dd4e7f8c5611b47308e7f1d0f021423680aa9c9f393c74384bd1f613dae12190f49d6315e40bc85829d0f090c25e90f49cff3ac43254e61810a18ac7304e798bd210e402784189cef0cec1174e678e4e1d42730c46d0899397619d82ea9c9f12fc25e915c9c7711cc2024e2b8eea1db4711c6cd0ea1387e37794da9c2b16bc2d684850852383600b845c9bb700e41094833810a18ac236934f08990f5610983d510661fca650c03100563e4a402c26102fe0e8a3dac11305f60b5c65082128b4700d41c7810f04b220149ab87b50fde0b5c2d182128ff7007406347f18ff61fc26eac6a51b6314aca0b4d9d803a030a6c7c2d51943206c3f74c2f88ca3832603c1e71085087e08280c48287050c77f84d51c55050e0a18def09aa375210ec20704060f7c1f1821f043a1fb43d68629010209d20a1c1431b1e301c71880351dae0bec79685d7050e32843f79357103630bc0878207071e18b4168821704a930be9bd8ebe980f301c61780390bba0bc465087ef10364d5c26a8d9d04ee09e4a898e1e9b3b36749bd8e1e9b3b0e3c6ce825504a616a400582d69b3b0e3c727862d1b3a096400582d09b3b085c1034ca187c6084c13b8d9d0569301e6038c2f89aa388a603c2fb180e13546174c9f87662e8a617c5dd0072387caab95131ed638ec13b8e4f0c5216bc2df846504261fcc45293df0c9e54a472a4c0785f6081c1ef83e107c6301a464c8411191050e73681431b61301e1c782cf980e085c61741439b1e39b46ed82cf193e010425d84cd1cf239fc08d81a90285327e73184d51c2a0c8c7468041098e136473c8e7f02364dc264bc1ed07dd324e42083ee97331e5c1f74b41842e2e6240ec3cb17850b3e6ed82cf1cc2081c198835507be0f847338b41064a4dec72e838f192e2cf40d48e7f0e823a1a167c2cf1cc2081c198835507be0f847338b41064a0c9c40e86c91cf2325464f84c1076239fc0d48b4296830bcc103833107be0f846178c31071e0ebc72e828f173d2076730832516820c9a167ce61059e1bc4730820706620d541ef83e12a2220741bd835d191e324c65086b51d1a2d0473c8e6709820efc73f81a9167d324e7438e610e6a399c193838f1682397473c8c930d3e044c451881b05a92076378951100823984103833106aa4d0c7438b411cf21a7c08984c105aa39fc40e81a9114a39dc7338b3d071e39747b58f7d8b5e16fc3674b3d87be0f846478c9707962cf273bc3df07c21cd47338c931efa3972649c5d52aae544c7b58e7704ee18a4232864e96833a1c3bd877303aa046c35284b5168239fc2a095571cba1d541ef83e11cce1d041c78c9696831a9408d84b51d0e06a42958e7708ca399c1ef83e11682326c1d88c92aa233984103833106aa0f7c1f08e150992137c73c8e8d0d4a399c1928c2f0da60e3c2d78f6b1cb94d0e74684c709b239e473f81a9064e4d0a7bec38f155d3d861aa83269eb7033c322c1f10c8936e607f8e109b1f55046c78e6d1cf23d6c7b08e8d064236e27b0cd8f2a8239b42638e789eb755041ef83e1191239e47368db9899238526c7cf5b2a22363caa08db92a6a3d8426582071efa372477ac2331de95576316864aaab7005c0614e498b7216c43114e1180763aaa6fec013003a03026dcd5351c91363e10382331eb6544410382351b72375407e8d8e9b7355046dc8dfd1bd237242658e109b930f7c1f0955a9b73081c11a8db901fa3722aadc6a7063e0ba26e4c3e11b42373c6e28705063e0e0a6dcc207046a550407e84cb1b71367613b9513040e08d407e8d9d04fa3722a9cd541097e3c727adc20707be0f84644831d1eb654661198ee49ee70acc3104f5b87c20f7c644831d040e3d6c1198de89eb70f8408c932b2a823d6a7b5c3df07c6556a7adc0411ed6010426384d926e23d6a7b5cf6b09824dc47b95511846e081a3fac03b0fe94e5602c8076a6f70a3ca8952e9802600747bcc1050181)))) (q (q (ReplayFast.packedGroup 6 0x13f46b94b1b8c72026c2ba845e957f1954068883f107a1f4c43888b5294203d2331c6630b9122763ce8abe8b0b19043c6867a8a470264299845e88c3023c139442d8ede1ddc3a743f98f3e1c220e7c549289504ee0f48194809b148cab3804d027655947af413b809a04ec21a8b1b0a46362430484e30bc6164c0e781d72aca511c23081ad0b0a10b41fc8dc302ba29a22c2c4610b260fe46e1815d15e110b6702802f014610b41fc8dc2885b013c0ae841b0b0a01ca026c13b1636148c2c78593039e075c2c88545009a138ca2381ad085a22746ab85571add22762c98591113910b62c785930b222ddc5c185491709013658d95670c123804216804c9637540c291c609085a118402685232ade182421684612ad2148c30484610b1e16446c984bb099a3d7a44ec5630a9a3552291c42d0c1201346f98e710a4637641218dae8a4704ec3048435085a164c2c88595009a11846f195691e563aa475184e31a4634b42228d16898b080444893db117910b621684c509aa135c79a44c5897e10b4ab384d51e4110b626285b1281a178cac3842c898b0fe42c98591098a552c25844c5898a12fc6de44c5848612fc73e442d885a3ddc2658f5e885b13742628f6c827704ec2c985951cb504ee58d95611cea04ec6fb889c8277148c304813b2ace12fc2164523aac23ae426b85229bef3a7c6ecc0572701148e74f8609009a1184291889c9b9b0cec17580191ced2c6e1218b1a9b670c8c6cdc1a9027d36262f485eb1b123ae4ab38d9b085a12ec78a4d898bd217ac30484bd09ae36242164d9b8bd217ac3049567085a12fc02695031139364e0d4857a9b1355a4230442d8b261654754842d1e712c6e2c985951b6610b46cd489d8b2616546fb487f863a4d62423c2370486366a3d9c31d0d37046402081408c9f023c13845858f822162291c0fd28551186729804d1bb21a6c726958d1c32080444e84611cae148c72695910ba20fd444b87b3009a37640828e4d1c321744ac8858f0b2a1284379866f0c2d11860268dd91c9a118432788470bc638d2230c89d1c9a38642e8804d1bb216142d685af0bc638d401c84611c7e1194202884526ae2c6c710828f046e21fc70e4b1b840209f445e8243052608dc6c994871c3911862c885950122118244ec62b0c5a38fcac18e20908f193c42345859b9a38640268dd91c9a1614423d3151c6916162c2869b9e5638fa2c2c03907ee174410095911b1216142328405108a21344249357109e22543fc88a50d361a5c34f8e25108e3884044827d27ea22f4226844f0426192c9b683b902e20e5c32c86731139211e1208237048638a470e958b1b25148e2c985910d261a5472193cd1c490b1e10285cd2aa101360268e4d0a46211c58d95831c421734abe8e35006611cc32782c708092c6e7268523108e0134ac18e211c8e2c6cabe8e34963711d431682830b9a00cc3278b1a9b9b559c7214b1b9c5e4db2423c5230276013472688471d062c6cabe8e70963755a42608e7c908f560c72f862d05061734abe8e71006611cc21d936d0e6a55fa163c62d0506020c2398033058d15f642384048a473a2c09dc04d1c9a15f409d8e531636148cab48f689637164c2ca85eb0bd23bea291cdcd2b06148c2e882010b22165458d862908b1373604195830a4600c42c885950f861fbcac48243046e0bc46e68eb3007a50ac07580a9030a4d4c22d4b1b87ee4d5c44a90cd0d3e1a4c1c68edf1eca3e1209dce4d027616542c782432b2e364a450c33b04511de604f82908c9f564c2188e38827715f4316804d2b06148c0188e4d0ba2163c2c8859508b61164008801d0b5e193c3bc938f048608dc178813b08163a74325866f0c26128420280eb109a1f2445047798c5a163c2ca87f70fe61f1c45288a11e9a192a327c4730816090c11b8e9c827722a43e3813b2a5515f602695830a46027c7108ecd0afa0a4475e95830c9e2c6c79281911d8d193e2c7859108ea15ec763457d830a00c4ac1877903ae0ea475e857d0fee4e3c1ec82fb1da23d9475d457d8f8e560c2c8859508b6116404085af015e102c2398ec28a470a2413d8ecc858f163c2c882c683bb138c775404d8a461644ac7858f1cd601342be846d03ba02143158e4d0b9a3c6c39a864f11521f1c0578f41830a15ea78dd57f0a453a766d7956d1d3915f62be95691e9212ecab28f1a9e1f10fc45f457d9eb255a425e8f48858f213442487c9114a02bc32781850af907760188027006639c45128d96809b01346e68e4d04863a2a026cf55007a01341639402809b02141fa95691ed2393417881dd063a3a2c76f82010062562408987ef0f5a012402694031b9901362c98595009e013477dcf41085a3aca0eec2f12ad23da472681dd0efe3becacc83211e1e3a2c1a78edf04021744018958902261a7c3da87ef0f5a0e3c40d80491d9a0b541988f451d655666ab48f69097a3e12735ce6b1e1e0a147454e6b85160a247355597820e127272dce5b085a39d2acacc110809563eac78522ab27164c2ca843f084e01646c9558f839e075c04f81ab1e4b163c2c8857a8a47148c792958f1c8d56462c985950bd617a470e842d1c71563e2678e56ab1b110421a8d932ac238e2792c5231e4a55a425c84cf1ed931f663e84809e2b164c2ca85eb0bd23a742168f14ab17015c19d8f458542) (ReplayFast.packedGroup 6 0x3c7525609826e06aaab0c7770efa55821b1ca6106c62972b03cac306c62abab02c3b71965580e16c88049e9b05dc7a683a6ab631ddc3b795b0ac03098404e55ffabfe4a8a679c41319e557fe8538473251d57ae04b95eaabfb1e5c1f555fb87662d1aafcc467227957de35382eaabeb1e543cb8d0a9ae704cc6b95533957a0d8c56c4cb1996254caaf9c63f19f557c60fa81e903de2982af7d5ef0876110480955efa55e10f480e55ed95c613ec5754b018a26144427c8b00abd718cc13a55e9990a2ddaaf3c01d05d94ade95b8c56abcb17f421255e383f6167a06cc0d902a60192aebc5ad2bad578617e9254abbf34445af83bf197957769429117060a493a684cb630a9a3422ab2d56515e9508e3629422ab130fecac44b51875a0f0c1e28b50abb72b5c0f18b5cabb3005c13a55d78b5e19b266bc16d02d6335aaeac3c3078a2e42ae9c63108b95746046808b03c1573e02e8428ab9b18cc13855cb812e0782ae4ca6b02662a9aae3c2c12741571616c940703a20d3aae1c50f0a263502ae0c041103e031aadfc14706a556f6319826eab7719043218c74ab73143c2858a7cab6f25144a185c8ab6b17d431055b3803610a2a8bc1192a2d56c62bb8754ab5f16e42df866cab5b0db41264b15962a2c4c1d88ba0962b0f0c1d68b14ab070d3c1a6815327753b4676883a6a92715aca494bffab062a2c2878bfe918f1e4c35b863f118e1be2ad5c2d9074d56a6104820d0699569e319864eab4b1ddc3b7875098ef15ac73e83bf02d631da331c6670cc5568e27c8a829e4b4aec79292b0ab43454425d913cab3f0f4458b559bab362f7c2898a8aab371454acd559d8c1e100c89d559b8a2229f2accc3b30731565e020813c87ff13c4276815508510fee1ff83fb09d9564e10683ff0d621722483c905120e17224a8c94f12a21722ac8c2dd069d563e0308352ab1b1c7c0b8852697eb13e42888bf4ab1746dc21991b0a1c3057487054cba99629d40998a56ab134cec2795587a1d243ac23290f2ab0714542868a86aaff05e425a557d81d20782a57c4f3295e13b2ab7c09304e1559668d851d1ac517c674f85f11d4555862a181d109e92c8e097812d1645524e3a39493032955466e1920caa97552c1bd836f14e9552e53d83751745551e1e58b1c88fb159c201847caa7b15d4a40551b81462c62a7bc01d29db006407454e385b24dfaa6fc15706a52cde096812f166d533e3b7877d0e11532e096812f162552fe16c832a9a8b14542898d4499630dec1b08cb09b2707dc6c954af82a212d2a50c2d9280d527e0e88352a8bb07a41dd945c918722b446154998ae21502413c8270671520e46294bf266546a621f84392351512e9af8158a8631e143c1877d06a60e6c0f0542b82420782a06c36d06c22e7a850d3252152427c23290a08e6f1cdc44d53e3a09640f42368f9aa7b717cc20e53cd830205ec25a538582ae0d429b6d04b25da10cc97b5361aa7a1fca9a1d2ff21b6119c976533787962312996c87d10714c0ea6684b4a5a74b4481a842f20594b4621e843725a1066e21e92b0833306640db819a9c471ddc3b78e228003000420252b795b20dd4687527586fa2b6290ac05f045d46fe9c98352a37746cc83c8467237d46ae3208cfca2ab19043218d20a1bf06041d540b1816246fc8d98463238d42b603193ba9edb017c7b650718a1e538a7c2d13b1bee457203dc011002e01ea7bbc465117d3db61a0822e9ed33da47de842f1f7d3da621b843d23513d7e2368480805300a47de4f59976618fc5d34f4582320baa463cf45118d3d5621c843f25a102c605891af08d246aa058c46508de46ea056c0b1000602b27a6c31d03553d2628c8a7a9e8b22d433a4f39871e49d25e1cf39078a0eb45e14f39977a0ee45e84f35a15a11948554f2b9e5646ac236906c9e5711cc23290709e4b119c8594f21811e030a78dcbed177e0ecc5e34f15a5e24c0c23390de9e1f07dc0d54efb80b210a277ac323027d3b7e00b82709da3025c1384e778b6216b419d8e7700320bba3acc2090eb11ed634f87b48b470bf42d14ecd85064e12763c54b299d204632b88109d8707a4a764ebd8f36526275dc1f1293d3ae61f1936096ef50c45bb471387be1c4a759c3232a353aa61ee95469d470354a6f4e9f82e252ba74ec1f129953a2e0f993e29ce317747384e5b8506396a741c3c728d5328601c8ca09cfb0efca7b4e7583ce520a4bdc1f912f522f610288bc9123080444845918b224cda738c039080939ae7358e7113420ec449b4e7187660f2c4944e6b932226bc1df892a9cbf173c7874e5b810618b412b4e578a56117a729c03d028132163778c849c8f17d42fb87869c871a9c18f86d29c7f17ec9a14e3984b6557a081c01d0026040c0d380c09c6b0c341888fca9c5f01842134e2583a207240d64e218bfa10a270ec7850efa164c0aa84f31c3301740f04e059c02350c2898b0a9c03142c2878aec9bef136426f91549be70dfc1154de3a5a60c0c92e4dc3887e10cc90a4dbd840e08dc77a4daf8d560bb26c9c59501ba078248bc20907f618149de4915922a245c2e449d583ce07c40f689da9397272c28189d49b1336242378465256d36269568469255135ce0978a6e9adf35bc099812d153d35be530812f16592e0e1d683b116692cce1d683b116652dde9968b09265a)) (q (ReplayFast.packedGroup 6 0x2d5c65b83bf19fd2e461d98b90ad371e643c78d10acdb184c33c541184c25042b32c5dd2cd9585e0d49664abeb07acb0b55918f2657d2a4cc7252931508e3909422aa7b1ba4ac854a98cb252a29c2c7252a7942b63779384995f18148564c7d8b1a31f264dc66b0cbe0ada1b3cc9b06ce33ea64dc35f06f232ba1b3c3671935329e653836706f23262653cca706be33b2710c48b1c41272eb4d89cb19f55a6e1bc837d15a15a66144917493970ddc57c45018a02272c48d45018a02246428489c88a03146c2808914a473419c91c56978bea5a562f08620ad2713dc2878a8292a3172448389510a06252ab33d66705120a0c8bc5667a11609f4836424b84961ff441d5067a0ce599ab45c63108b159468e5965121b5419e1458281050e419ab33d66720d609f4844566785125a6299ac097073604840c15209abc6126a336c5f50cd9454e99a920909aa12ec8a94783820e1e0a83dc28504f241ec11b9090acab5954b3390f4acab131c26f90eca417482c8d7823725cd1e0e3428782ac93250c91247838f06595415684952b5e575c3b7877d2bc656d42b896572c9252bc699567b876233327eccfd9244359ec1218235244159563bb876f2ca9327664e836515b159e68f79001046a463a9eac62f27aa22f2a27c799289e19eab2ac7512b631b24ae155a3ad1658c2649c79b03da324c45d494585b210323c1c7770ede5a943c148318a26568a3c1c6252d2658f408282f10efa595415b96a1021203ec14986650cd219acb5495b10ae220c44a189450f06101c2d89649295e2fd23c1d63f0f063da24a2d6972d2a47724a1d6791f1920c6312969b1286251441856a9856e19ac24d56a7978a22745ed56938eee1dbcb4996a58d921d42b49c6252d25564e14290928f0758dc3c1959308191e0e71080170f055a8e7cd823b1f155a8615282b6ad3f5a848cb969f1f915a86b50969f04663f72b50d00f046a47dab4fc23f047245c2919d197215209ec919569d82ba1ef2b4dc1051f1a5954b3c569985060a2c8bb5697acfe23047e65695846a090c4609082acf34774b3c82832cf95a4eb2a92249f1b3e3414182891f694896b499225239608d48255693ad263f2411b8fdcad27090cb3956918bfa122c336568fad1651a27cacf9508623e6ab46c6150c262c32b45d4592c5d553e044954ead13135c7d4507b850a09e483d568789b213048214fd99fb23f1411b9044ad0b41dc11a9082a3f308fc11a91f8ad0708e48b95681ad023e2413f8fb4ad0359fc13d8fccacff3e2c11b8f9aacfb41dc11e9064acf7471411e916cacf3477411a824304f6420ab3bc4bb238559d611183889fb73f6c1c451bda37a08f48b55673a2e208f48e55671a232449c263911ea963376ca588e70acdf0cb4b158326a2df0cb47edc33b06551ef601580730f7a084a7d9d1651f9e3f1c7d9823b1f713f3e7e7824104663f6a7e7cfcf201945968b28245047208fc8b75165a3ea459411e9194a3eb090c11a91f4acdb17542e791caac4317442eb85dd25d9585613c96149f9f08dc7e747838f0a1e0c00c80612c4159aeb3584df09924a6ab35d29309964a2ab34d6691f523eac2638fb0acd359a426f84c9208559a681784cb204d599e26491c2accb01049a85663908a213c22747fb80261feab30d1b122d208f47de4fcd9fd608dc7e6565facbe40747dd82371fa1597eb2f91a3047a459ab2fc235048647fab2ed1ad21d2132c8da565b9a5e13f45734b4387622d0aa26c79928995966670837715bd595e36483f89c3b109471096372c9214bc70e565585520adab29c6150c26359a8eed1dd047a090c8b051dda2fe08d48ee4f8d9f1a09f47c4565184f64932a6dcf9d29b63f22b27d1b3248209e4958564d8976134c821564ba61a4bc425e92e2a61b12ec269930cac933884b1b8019096958463589610ac8f00d47d456458baa4f3ab21d01f2592090c8d2564195be145468f563f8d9a1792699cb011a65585604485a2abb75854aed563d8eee1dbc3aa545f8f36517ca354b4382d6301a1b1c363168557c65f5851b14fd576eaf895daac7742c414491a2a47342cc91c827b234958e63c287832bdb5334258436386f60d8a063c015003e031a699d5ed0a2a13f469956378efa17f41ff95e4ac6b07b448c56338f0a1e0c98155c3a0e2570c5738511161158c63cd83eeac5f1e6c33d562d90c622c2b15c119027958a621990c2ac4f570c8388ad6ac4b057488b56238d921c3233bc79b0cee5164a34562183060782b0ad5f103da079c5354e2384b6522a5a1cb4306c229ba66fc2ef065520c63bb876f0ea2388c36293f88a4b4cfc4188524992b2b2c1b08c94969f337c1d983cb169d337e5c983b119bd28ee4ff8a3aa5af18c42438458a16f1e143c1863304ea57ac04981e091bb42dc96b88dd08ea11c496d43b9877232d2a36c3c52c2928b62b5946c93ff27f44ff83bf1459587e31f9504ac3b0edc1dc8b62ac3715542f854818ae65202b0cc03b018127f61d983cb13f9585e0f681e313fd2d6e2a58b5aa49f445c9278301231d58561dc8cbcac2722b43a15611824a12d2b07d60f2c2228e41ba89e6ac230db41b789f6ac1f093450d837b13c14f6e02893da9d6b00ec03b4a2b94563ad41bd8369145128ae51c89f706c228aab06c42100c9570e28a95c2ac17005400f80c09d4b) (q (ReplayFast.packedGroup 6 0x16dc2d7861c85eb082cb6342d3990a32bc85642cf87c61ea4330878685930f840a7942b05871b941a7421d8c7a06aa057d667248246cc13d90be800b3bfc16182f1043a09dc736820707be0f8c0028ebf2aaa0a3c78b8f2d1bde18ac23685d7271e39cc01894710fee1cd439e87c71e625d940578e31030a0efc1918321167a5d6c77240059cda081c002838f1dae0b247988dc92a310b26002838f1dae0f841ef953f1e3a132c71881192ec1001616183df07c2001476b953f1e3a0b2418e8dc91c62132c79842c99cda546410340059cda081ca8c82cf0586087413b8e6d07c6001445182c9006200ac6f781431b5603f41918f2d057a3cc4316866f2e110b2616182f1043a09dc73683e10426221c70495451e61001616182f1043a09dc736881b059216842d48213000a0b5a167c2c305e2087413b8e6d040e1fbc9ab881b04663b9416485a905ae0b4c005821704a50b2640d935705860bc410e8277219a09640a1800b06465d7416b42c39cda081c1ef83e107c60b0c1648eff05f60b3a164c2c31cda0bd46f780312ab20b2217ac21d051e3012164c2c3043a09dc73683df07c63bfc1c78ebf2aaa0a3c78b8f2d1bde18ac23685d7271e39cca3887f7077e3a5a161c3df07c23b5c764953f19123c742658e30843b39b45a09767043a0b2471882c32a723b5a161c20707c20c041618217173d0b267369767043a2d0410383df07c2322476b82c3042e2e7c18182f51e623acc77242c387c20f8c5ca82c3172d08765a08bb51dae08746f79513180908761788e6d043a4e3c796421d9ce60f8410e8bb707c62e5c1788b411cda0f7c3f787f3109e22941648ebf27f609bc78b8f2d0c525d8c2eb8e6128e2113c32594d907661c6c40942c9976a3b5c5a0838f1dfd08765da8ed705e23bfc5a082cb059239b41ef83e3071e3afc9fd951304de3c5c7968def0c520fd4bb185d7271e00c4a3887ef0ff20ecc10e8b9a976b39b410395391c620c74a8c4b41976a081c1ef83e32ece2d025dac3e107be2ed4bb3ceff1cda0a1c7964c05980a3bfabb2c02f031602babb1c3df27f6544c78b846d1bdd5d861ef83e12a7e0b9c1908f1d097a3cc2bafc3df07c20c74173575d8d2a3cc2badc3311dad5686ad084d5097e4b8abacc1ed03e227caa95c8ab2a555d5e083858f0b2a127261ccc39117d5d5634593b6aea7041c15c575180860302ba7c17d024d5d360bc81f90ae606ba46fc55111bd1a6e9f5817727fa1a6c0d74c478aa6311aba5c0cf12ed5d2637184ecae8f0f8c3348786ae8b07dc05d81b0ae8717e4212570f80765c3a783c09508b938b67838f0109b638b2ba0d37f2c224daab9fc28f2abd5cee0c080b909665ceab9ec1812e771cc41d3573991b221041f657379ece13247974c5987963162b9ac07d1b59232646486f8ae67228caae57318b6a171c3674c598ad63164516572f8bc6101ab96c5df0d9d5c7626b8e4aa983133cb8e43eba9820faab95c78907d55b5eb6b85c8ae5320b43c340b9830202e2b93c7290e5a172240fc011103d5c962fb86e70b915c8e1508caeae430ab465740038b1a1624001571f89ae3642b8ec4d71c895c6e019970b10b61012b8cc58d0b1202243178450ae2f1e94b8ac6e30e115c4e00c813cae23585c7285389850e4f7a225c28b2711000e42987af10ba2114225800308095c2e2c685892e155c3e0488022ae1b16342c4862b089110562c6858b08295c2e042844a82df013c20b4087a6ae021c12c816f0f59113e315844eae131cf42e98648ad530354b5453d5840a4f52b83c6c10d8e198ab81c3e10dca1e1a9a7c09b269d5c0603197028c37186c30c85c89b3b004c6ce558b802a007c0615319a63208c291dd23b247e10e47f2551b814a546a8d4d7012352562ab82caa100d62872b81c60508515c067e38fbd08623efab7fc07100de2782b7ec6eb09e55bee2db96f98b5e188ab7bc06b14c55bd68ab913d08c6452ab79c6ad0d521e1a27ac6e70f0e1ab427a56f1898646b2b77c4c723815bb62fd822e8d472b7c0358a3c8d431a8c3508786add71c9c1d556e98e3615443a156e783e20f241f656e58f365b62a3ec1f128f95b8e09b813928795b860f883af07d950b606a942cadbf06543ef883907cd5b7637086df0b9153e60f894f8adb71b940ab90ad09e20d4c1bf93929d0f3a1c9b48e60adb307c403594f9a9f203d222ac45509211d3e3cf874eadaf007c22f56d58d820fe2b69c4e900c210aab68c6e309e55b362db85bf2d995b3e2d685b107fe52bcb66c4b5003210a2b65c4252bca5b263008786ad835424b60530b8982136498556c784120aaab62c1f12d1d5b0e0f883ecad8333bc1d68ccaad531964a6e96a9053d5afea7c80f29187230c3a256bd8d4a12baad9c5bd2b655aeeb5c8ba5178a0f145f056b9ad72312c1e48c6aad730f041e78ceead6f1954b4756b583a606ba64fcba1193e2ecab59c1cb03a602ec7879609027253f2b58c3c50f2255cca4756af8c6a11628dfc157190a4dac65791bead5b0e2c9bf54698d921d5a416c61b0c324ef2409c813278620b441b8399036e51a2b55d4d929ba5aa64388816809b013472654978f36525c1f44529888a19543c6863f0aaa1c6c33a88b9106a21c429481bd09010446088810f24c15a967588f0f0b055a86243936495770ddc1af8aba996f) (ReplayFast.packedGroup 6 0x4efa039c235230d01462398e4f00a2080c088810926ee01ca1fed51b14190446727847300a20444101c2031fe50446727847308da497c0398099000a3b6c008810728ad01ce0288e4f08e601cc8f29443047a3fca039ce4f08e611b492f807324ba085423a9263015201440028edb07fa16dc2ff852308ba166c34684890946042408381e126363fcc20c8807022208a4122834124a10ff60288e4f08e611b492f807324ba08541fe880726ae1fbc20c8ff300ae041c03c9187007a4e3c888831324ad106642b85e907e6173423a84731c9e498c236925f004e013c73c8e9108fe5aa49b2845b245214ac10280831d9a4984254800c87fb11cc7278111290e3fcc727847300a2080e12191868223393c23982930542396c914405188e6393c23a926308da497c93283fd222201448f285fb0d1618842d795cb230e0a2444887ef26ae044472b84cb24c1044623684731c9e497c00b809b277648a41498e5a815318d4298845e80e71214b8040519c9e11cc236925f00a212242e980fb093d0146727847307fa444423a926308da497c02892290c72026c72b84bf24c101462398e4f24ca1a2c2398e4f08ea498c1fe9111005e107492e807308fe020c236925f00a20a0c054405180a217cc1f982030f62214420c9443086e3fca054c487022214aca2181110216001476d80a90946166c14ad6f3096902a67f9847f00a217cc01780eb092a3d0405487c30f5e062621b841880e7393c239841d24ba01442f983f304060ff4888802f1daa11b492f936524520a0c041862d0ba6127c07581071fe6057421b80730f761efc9ab87af010e1eb43e28e5b083204340548295052e062463e45d39c9e11cc3459264883b393c2399265000a3b6c23a926308da497c242937b002e018422d853303c2167475043fd88e6393c932846d24be1aa48f283fd0ba61f0420e925d090a4dec00b845a8f830254244845a883b393c239847524c60ff4236925f23ca174c20e80990a46116c2db85af0926188220ec47508e6393c931859d000a3b6c9af846d24be166c2e992d727164984271934f2452020c141841d2d5e225c0c297091fe6009c21b88cd10b21f2405480eb2c3d107602885f308e6393c23f841d10b21fe463b87c1028131de7278473007a461c11a8ff28f830bc43e045d39c9e11cc23a92630b3a166c236925f0a5614c429985710ae649842e9847f090a49742f9805109c6107409f885905e21fe43e0d38f230d174e2398e4f1db60014930812908da497c9b283ab0ba6497402884e3112e076427797091fe6009c21b88cd198a2da469a8859014631dc3e081e300e5225e76d80050ba6391c9af8897027a207c699800f2ba65c0c6d5489789da1b8c40f96f908b9174e72396cb26f6573c0aa81e087fb393c23991e5000a3b6c23a926308da497c1fe852b0a6249842e99729028a12f493445d38d02121c24d43fd840611cc727847524c611b492f934f0af248a431683fd28c21a1c3a6849b24d211fc24285d324ba17cc028889724c236c4badc5b90b62187244bd25d07e61a4c44b546187fa393c239846d24be4d3c914862d08ea498c2bc92d70406001476d938b24c20fdca3087870e965abc934847f090a174c349925d0be6014444bc89709c6214420e54618eea17dca30875087fb11d42398e4f24c615e43cf83fd0eea1bec3a843fd88e6393c236925f08ea498c76d800525ae15e43cf938b24c20fdc9a792290c5a020c141857b030a080c1fe87870c6a1d2cb57845f24d2121400b801f0ba61a4c92e94e10be6128c44a80eb28061f0c7f9802701514e2eb798db08d5311cc7279265000a3b6c23a926308da497c10485fb2eb649842958db125ae16c4b7986a90d0e166c30e938b0af15d6e2398e4f2eb64992bb0c5312d5d5d76299819f0af55d6e2fd934708e612f4ae557298d161892b84c1072c3f1a2c24f4e4f9d26587c727954322255b1e2fd93469c9f11b423a8e4f2c3e3a4c12190e2ace3090c7ff4e159c2a12149a4800f00225524214566b890a10a2b0fd61f00261022b33c5e30da9587eb0f846d08ea135c25f96672cd63fdcb97926eacd75cbc9395667ae5e49c2b0fc5b1080d3fe63528ff78a5612d2727c407144a10242d78ffb1fee00447278e571ff1572e2ef85e124d1556618183150632443aa9cd53906020c4c92d5539a2660bec88a44a7894e1d8462355278abe2272a33d46701e151ae1d8946aaa330d84ad1551582d60efc0cb54e18f3e1a04b945471aa2a2d44b0e8b44a897164ca70542b8d560bba9eec0a7180d4efe2fd9303854e4eea93accb1161903c607881b901ed1f961ed81490fc943560e883a6a19b1e440b68559180d3cc63c6961e9e5b16b42dc86d49dbf08ac11485b71dbd3c769df8ea29e2f1e649ee4eff81ce5bcc9814ee584da024cae54ed78e4a1d52764c6c90e1d3afe37287109d2f14b42574e73acd659c2736c5b70b7e0bb4ac14e3186e20df41264e09ac22387a6f7c31d071537266e495ad15f137261b7837b154536aea2581e09ab741e413c90929913082c1484c05851641a25dfcc0517da0ecc5df4c0587920ebc6684bb58976134c86a4b9f8062084ca9380a8972f0de493a4b41961a0ddc68744fb89f614545814b3d86ee2c42443c8871ab613f457c488789f614545784813978e2fac1bd8a7e8c53))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2607b893912be0ebc1e4895d2f6225b207bc78901ee082c14882b32c1503de2da80150f1224244b480f70a8a4d244b085c3003e124c22e896311b223a400d82090d165e84912806f08d211bc812490981ee15143c489630ac215244b689670f423b5a46cc2b30f1103debe1895d0f120acc47488d912d2322404f895f03e21e742cc888d0fa21e24104889d01ee0d54345916491b30fec4b1895f0b8e16d42e185bd002a23642bb8573269225b44b396d70766258420192a9092611144b248d992c203ac106801b04160054484807700da3fa480d838f1ff51e26bd78788918b1c943a9478991b2257c4b688c512460f2c4ad8959291e20fc41b87e110561e244b383ab12ba39f44b58f6182520c14a9c478992be05b42ac87891211256e4b6895f118a248c1e581e711b208344ad9337107e1f84195812912d625741d589670ab206524b5c95f0ad650e24adc8d9041a3d82462c8d9041a23141aa97b912be0db448448c592da5f0c4ae871d12be0ecc4b5879b2f7624240f688c5107222b43a4856712c523664af97af12da23641e583b312465f0c4ae48d992d65ebc4b686b312be1e6cbc289232f862574bdd871d0e8a2364420957512be0834104835512125cc41b0977b12b55e16bd7896d0d66257cbc289672f965f1abc2c95f12d65ebc4b686b30f360eac4ae871d0ad65e12be5c8d9108239d2be4c5c70b6a1b52be3c5592f01523e4af948f12115f0e106820b2ef15ebebe1896b12be0834105840d057a5ebc14857c58ac652dabe1c2bd2f83082cbdfc0bb05215ef603a965eaf7718fc4b14ffd9fd60e3c7fe57b9864e2562bdbc1eb00d6058abdac68b0c3d54e61069539234d5ece90191a7046a40821d5c18107555ec6106820b08195ebe3cd809f055a258c491895d076205ac2b48c06a5174a2c25d84bf22314a2e88f84d525155eb63cb94f8a9c30feca70464f874e0e8c31b864eaf570a8415b57a983525e9e048949caf4b1b8430356b583965ad2bd1cc65113a312aab9c7912ae60fa2bd0c079007e00ec46e579f878a2e02bcec56511395e6e1fd872b0e5e186a4c9c8ef00de264a4dbc90100de26da96fc4d3097a4b7a972c4cf099a12e49724d7f8aa615ac2af8d7eaf330efc62d579783d2079c0f28a3687570834105873107555e560f381e511e15e4e14882b48a87150c29e87250b0555de3cd9576af235e448098439255d5e46219843120392afe55f9630af1f10e494355518ab622726e1d5511b8610e4902562fa00a10c480654db886610fc94a4f1d8cae3c74b1753dd814a03ca7c6cf8d29b5490e21f9242a5bb1b941a852c58f42399a867c16d0aae0f1c9ee4f159e2a433c96e846d21814aee6c492bb2562118c96254bb81a252eabc6c1ed2c615e2e23f84a0af1307642484c978f2e325abc2d5731ce9584e16c8324a537584c44551378f4e167a78bc4bf25bd3b6e25c9136939b3c5c45c49b587964332488c3cb296d170676d84d309764a6a16bc69f05ad16ee24d84a30b67037424843fb922216ec1fd85b28b7716ec2e089cc8b7714542dd49b38f2253e248ec413295124563cd867c922313f4bc245c5888a431a2e0c3fb0b82145428989b48b830fec48e85bb8a2224422d9c5c50b6617042dd89b312291e261e593410f12523a960d2c109764aca4d9c51313655e1e3c88742af0b13e4488578386aa227274cce992d854e9e22293a6832b079c0b68194af031c6c3c88746ad631c6cb585445a88a39f2bbfc0a1180d5df6158807883af075c3c3577b8dca0d3216bc113071e0b5c9a293f4aef305dc1d15733917a11949ab9732aa5b0c1c6ed44ab8b1616242554b51aa5a2d4286ac2d9069a0d2c3ba90d49eef17547bb48bf8baa0a0c3259383117d5dde3ba876b0e19588e3cf9622aeeb07b41bb9630acc702243179662aee71dd43a857718a9217c299ec0cf03e64cf42cc5685aab254e2b3ec343045d42feb3e82432d093a4674890beaa0b1904a82576fa44a3f643a0965eaedb028ca8a43fb8dc60feabb5c2d9064d5da60e881c9035d48de98b92c5246e09f48d05317aed24c5c8e3576984f20a1c92557678f5253ca9aec0e726b95d8e16c82c2ae1305cc09b81aeadf31ab42575665a96a3a4c0d656218c7e513a8ddcf2b237554b61e5947096a351c45a8952cac3f15ac5bd560186fa0de456e55f18e4a12d2aefd5df062a54e2aefd5df21ea0bfc87155df85fa0c5c8c655cb8f0e14dc14a4517ab96147428b8aa6ab97319428d8aa082ff05fcb00557d876654127a8c47308ce3d42640c56503d23202a8dd5d12af92cde59b8a6d02662aa2a6fc3230715518637293bf8f3e1c4266ec3f907152e4636585e4969b577c5c88b4d079633725c8c3b117214e2eaf88be6a63712a4931c12526d5498635284b4a4bf1df43b78710a4bb5884b3291b30b9a46c292bc6c10d8e17228c3d1872252134c899518789aa135c95950d387a233027a0c6e30dde0e1a76dd28b097a4a4a76ad13f099e44e2766c4d509a6457a748c4bb21a5394e31b83a69c9f046c7294c7d8dc613c263bd13b112f135c9774857810a02aa3e2c0b7103d1efe9c9937e8f771e7c3a8877507f11ec69b884088d534e4473845d38ba601bc03889dc8ba728340358a7c89531bbca6f441d8a565842039c07323c9106615582bc84070a4415c411180b6) (ReplayFast.packedGroup 6 0xa44106820b074605dc00f80151ef1034e106820b074605dc4b580f707d21d2410b80d312560d7c3da820d04160e8c0bb892b078a24941d585270b020834104820b23d2476c8b691f302ca18b4044873d0b46488c19190fe8f6b0fec1e280f70756085c2e385b50b8616f4b6b83ab071a171c10680210412082c90d916b23ae479c2eb862d124e12d490b45278aa224c2069c0f7041a082c1d1817707d225ac3a4821707a2034c0b2c3ab071a08342da8209041645c48f591df02ca486c317808927ea168c9ab91030fde102c6ed920e81a70eac1e589a90ab225041e8896b041a082c1d181770e921cf4148852701a65e5415989ad0c7e268a293c3ab071a171c10680210412082c8b091d123c2175ca8191d500721ed425a91d881a7250410582910756082406991732a0645a40b2916b08ca268a0b2c3fb0b8e16d42e185bd2dad034e1fd862d1282082c148809f07560e342e3820d0b6a170c10485bd0bae034c8f6950323ca376c3f7935727ea5b5c8f340d3875626a42c4820d04160e8c0b283a50e2a0e3407b89270a4e22043f181930b46034c3f2890e924f1a7c78587b48e93260c1e5892687d303dc3a4821707d11d26106820b074605dc4b583ab130624f44c48749124d0fa6104896b07d20bc41ac838123dd1d263bc90cc87d30e341d5820d04160e9438a83a302ee08248e9816501ee16d44b9892b124a24c43c8835f07d220fc41b8839106a4f0c456942d0aa255cc3a494770d661ee4232832b081647ea4b9c56b041247f41d5820d04160e8c0bb858092db082410592392402469407e8235203d25ae106820904160e941d18775293d25a61058fe31f7609f480f4967aef224da4b2c2090416474c11a91768697082c199d60b05210bd6106820b1ff903de07b833301b60ab417a89650696259c4a089910b8a0ed43c1897292cf259c1d783c9078226843c1897092cf24fc1d983ad12ae1e0c49d4965866603dc08382b10b6a08242de891b8c42597a322c20904161914b40827f23b914062e3820d0b6a170c10485bd0952242c1bf85009217083410484a90b8e16d42e185bd2ef614023c4c35506ee0de41af890b2ef6246a199c0f706661e2424e49638db20d4a4b0c7912dcd257e4d5890f0a06269a4aec0d129f1254e46c890c92871954ad1492383ea513a484c61311ff07b41bb957691fb07c43cd8abe91e723cc49083b1127d23ce1d783c7125123a606897ac91cb07c4b1845c5928226bc1de899088d7254c4d683af13390e5e1bc86112aed0d2e106820b07460e940e9877705e90cce07b8789003e170c104820b08ba23a448485c5055e198415580cb03a60764199834b11ce0e5c47e80a711ca11ac47f85c3003e117400d85b50b7a082c00a95b3269223cc03c86232352185413d924688d7006c104846b088a23e42b9868b2f423f6247ed58b0036005447e434b8b86007c22e83332b16006c00a834b1282029447ec68b00f219121a5d58b06960e5c2e3801b0b6a170c2de801500f2188c32280a512aa56dc38fc06f2f590e5eac585c3003e117400d85b5002a56cc9a480790b8e16d42e182090b7a082c34592250c8a5b444a1847308da252cadb841325990d2e106820906aa0d7c1bb834b12150cce1068209041623dc4a489a503e202949ee83d729ca1f2c3e889c5105620f4a4c96eb137e265c2c481710e3e5b841d78977072e1e5c1f3833313860d54bbd89868c8b082430fd0bf2cfe3e222e2c5c512121e24644809f2c165f0ca59861f11fa27044d6899d13b20344322461fac160834491861f064e0c940d494fb2e61187eb058789041a006c10485bd002a0d5430f832b276e01d44ae863f2449187e1aa81f90b1e1e241f185b50b7a06a40ce8aab12ba257ca7d861e92bf0824bb7495d920227144d7891f01a25b924adc1d90555248e1068021002a248c4ad97c90282577a4adc97312fa0ecc4b84923ac16170c3c4801f08ba171c01085b50412248c4ac8fb32d3e51246c481a90ae61b5425a915292b3006c00a80749247582c00d8209002a5ef42da85bd002a187c9db87a7269253cc0d49186916307c4b5b45c59212170c3c4801f08ba562c45885c512b252cc4ad895d12420294491495d8f12028c0f289231292253432a80d1088a25d24adc8e711ca029c491c643124525662da80150ae24d2446e4923a0f2082c49190928b8b170cac5801f08ba23f44e08953014a171c01085b5041600549a488dd015e12ec2b889d1096a1712458c20b116223f44a989d9014a191c4ad492384f248e2458c92312b21e24106820b12ba23dc48086550f1a161445c88b1106a22b44af88e52ef223bc2b383bd2a09257e3c6856d274e0f4ca8288f9075623ba4aec20b014a256e849907904f242ca4acc9230f12171c2da85c30b7a239c4a4895701a21e349e888b90fa621a4483493987665b0a484c5c30f12007c22e82b101b60ab417a81051211248e321863f12ad24262da801b0b7a00540838e21269218848dd85c70b6a170c10485bd041648944a189532b6e184c9f182351b8523a607b85b5041216f410588e905620ab44a38105020e1884b2448e981ee1e24474958b055e127a474c9b111ea006c105801511d25df4157894700de3e32474c789093d23661bb96d88f13039c33582f481ef03dc15a8789041603dc49c81052471)) (q (ReplayFast.packedGroup 6 0x1de441b8817105e24f4b6183e727421d6c19888d2900708341048803127a12a44a5814b1209200e0a489048fcb03ac00f801504ee02fc3f247e383fe03ac0b2801f002a0d2c05f800d0fc61f943a4894c8fcb079407b80cf04160284833880a8fc70034106820b081a1d244cc477981ee033c1ee820d04121edc0e28837102e5b0c1f3875b0f2e0d5414e977b133e09444aa47498f4653420ffc0eb03fe0834105800d081a264407b801f002a02fc4a085c584a2171212cc0eb04b20ec41dd834b12811c6607b829305790cce1a588f2863707241a94259841a082c006840d132207fc479421b907e1f4c74e41ff841603ac199416583fe05944a785c70b6a170c2de850f120d05960b2820b003e005410d825904fa25b405f923884b3086c07b8251003e005412c8105017d0966106820b001a1034494906b014e265210dc20d0416003420680f704a224a41e3899082cb05940ffc01f041600547bc829082cb07fc106820b001a103407b82931282253c15a82b711e61e740b28837278609620ffc20d04160034206827704362644479831b03fd086e10d83bb0e320c6e105831a84371c6449980f7043609dc3a4421b84ee0834105800d081a03dc49588f3280220dc9e194d904351c6613b801f002a02fc0ff85c512551c5e10595932301171610583bb2112028405388f483ff09dc00a801f017e0834105800d081a23cc91c400d801a07fc13b820b075748e4082958a8437125c49741ff83fe003413b820d04160f241e985c52ef224aa0ffc00d041a082c4d781ff075e0f1c4b389a083ff07fc480800d01ee082c10d8217131e25ac4d08251063725947f180fd2471086e00682090416459c8e9827d2401084641f83e683ff003407b82772b09066607b820b0ef23a72098c58b0b12271a069c20902cd00360698199001a03dc149821b056a07fc09889af1352155422289a5069603dc14982bd056a082c24989ab0f1e0842098c0d3043603dc14982b5057a07fc0cc800d06360eac4e98445138a124c09843ab81ee1e441d988ef019e254a18dc21b075507fe07b89bd13460c6c47a879103fe3aea10dc21b128e1aee15982968437066406980f7052e0acc24b8957127e2534b0d894883330a5c345821b001a03dc14985b50412082c00a813109320ad44ac934905220664912960b137a26dc2328573072b11a4814429781ee0a4c35d82b68263034c07b829304121a2c0988957127e0ad41d98167820e597a098c20b05660a4404f960b0262275c0b38395052d04c604f80f70f2204c414b83950ac23aec47a4297852e52da10dc01f041600544d789410d7606641488f7913561e3c10d81688d7703dc149820b0a970af4293c1050521066600f82090416005424c89590d160a447bc813b8ae65dba006c0d301ee0a4c104800d0276066429389af12562644be082bd12b2152c2b9868b2edd152e4d180f71352155424985f11349149e2938e6b2f8203dc149801f0b860af4a8889590d16152c4c983b3136d152e1048fc11faa08dc81e45278756082cbdf82b30a4d0fa62da85bd1ee50eae07b8293057a08664ac82090d16597a0ccc13b01ee0a4c15a8499056d04ee06980f7052604ec4a08957127e253c1d99401106e4f0c3da82b5033250b410c4259a9b2086624b894883330fec106820901ee085c49e84a90b8e16d42e185bd12a104ee069813b043206644eb83b31335066610c8e6b01ee0a4c12c8545072a0af4ba2817907560ecc0cc43ab9342152c4cc43958f3a03dc159831b0ac2240406788d9123d0c6e4de83b31329096610c820b04b20acc14882978f3a07d407b809f052e0ecc43688ee852f03dc436890084b303dc14982bd2f8239aa10cce6b041626bc4d5878f0436084209dc00d027626bc49589ab0432086e2b089a2843326bc3c7820b04230a440b4c0f7013e02ec99e88f082770034069813b134224dc4eb94b7280220dc2a2816903ff027c64441998a8e274a0b4c79d0b0e03dc1ee820d0412082c0b3932920fe422484a8217052e0e544c789631135059e3ce80f701763aec480413b801a034c09d8c89013e059c05d855d026303dc098899a82cf1574499416587da5004b1a413b801a034c07b820b0522027ca5b899b126602ec098cf5b11f5003606980f703fe0614735816507d204ec1d581bd02d605a40b3899111c6266c73a8565107620fc41b883910461f849e188ad03321d8438c8717053e0a7410b821b043209644c088071006242c280800d11320d544b882110d7604c418d41998f22083410587470d660a4404f819902521f8a1d5c0d3030a39ac0b283e902760eac41f8e7513561f943ef888b267d1f9610587e513550eae44780d3030a39ac0b283e907564cfc4d543ab8fc204ec10583ab13361f963bc8ec28fc70cac4b895591ec246121d5c56b075504ee1068941127e253c3c88e750e3a05ac2b2883f106e20e43f0882b115a04ec3f18e7c87d303dc14983e90f6a126415a47e38e8e04a418286b3065624ea3dac0f70e930a4c15b43e981a6061473583e90a4f16d410485bd04160d2c14880fd12350fa60c2849906950eae3c8816b04160eaa0b2c0d3030a39ac00f85c3135e255c4d08165296e275c1f484930932256422e89b7202d0fa60b589af041627643cd83ab8ef2301a0b2c5691379034e069820b12ae) (q (ReplayFast.packedGroup 6 0x1b9c0a884ee92431e3431f950c923f1b8c386491ba29a44e248cc63f2b4524560f2856d2ed9243e32b9576921b177c36a490bad262a1c27e8bf2920f018470c490381464ed2480c1810e6256aa47dc1810e62540425983a691f315849f048f78142526a47ac09b0c7209c2479c45f0c6a1d52478d27f24fa130493d4305a34e0c148c248ef81ca008a476c3c7296d23ae1318e2b0041239e3c886470792520a471c0bd016e1722469c6a5279a501a44cc5df0d4a1c1419186d28dcf13b464286e705d522069fd82af2aa921b62de85fb0bf20194011482f8e4a1d42416c5612c41209e02285aa8bfb17f4b6443fb87f6495a411c3fb2e1d202e1fd972690070fecb92421d87f6087231ec3fb0c791f961fd96b28fc70fec41647b787f65b723dac3fb2dc51e261fd94aa8ef30fecb83461b87f6186a223c3fb088d198e1fd86628eb30feca7e471f87f64e8a38cc3fb27f102d61fd80b48cb70fec32d471787f61d6236ec3fb27b11aee1fd93bc8c8b0fec99c45c987f64cea011c3fb004500861fd85c8802b008400a81408b8f11b423992068b8b47747e68fb48b8712a41c445b5840e3a1411d8e6283af07540eb45a38f1a1b72280c1f107dd12de3c8893888d7133c96f43e98aaa4e9a1d5c7912af90e4e32b89148723119cb8d434b81a251f2098c1311f9d0cce1bf976285eb1ab474b42cf83ea5d6214bc0912ea109662c782ce84a31b7cb6a42198f3a5a6a0ffc1192ebd06661fd829301ee50f20b9c5fd1c3905a60f18a2c82cb09e42d14131847e47d2069c3ad2c39031e0b9960880f3411c0ae91568037209c41d400d8416003403c82770755003614b800d092e006a006c00d052e0acc00dc0790431003600680c70b86007c22e9385052e006c07b894712922534bb8894f03f215dc24c958b0261006e106820b001a10340b2893f01a623bc03c801b002a01d4486806b12d10596106820b001a103406988ef00f205a44c881f1033205943e8899f107a0de4afe416984160834006840d1912027c07b80d311de033c03c899d2a0e2642069c0f7041a082c006840d01a626744c8899500f2031c2da801f0b8600540b4899b0aee125422e899726924e146c48f1d133105a607b820d0416003420680d3133a264432b8995018e07dc03c85c303ea52dcb4785450c8604c405d893e81a70834105800d081a265403c80c7003e170c24c8497133611744c8938513321524a5b407980f204141fd80d3041a082c006840d02d224fc0ff838f128e170c2da80c700f207dc2e385bd002a04c42ba93492dae56dc201908b248211b491e41ff81a605a44a385c30b6a08342e385bd002a07fc9a495b70806499c028909683ff041403c416980f203dc0b48251020a082c833871682d305a403c820d0416003420689950c86041438b827904fe41e20b4c079020a034c03c81691376041c3458645128d05a6063807903ee00342e1813103fe15dc0b441ff81a60834105800d081a11aa0b4c3fb0b8e16f42da85c3001a031c03c81f701a604c42ba96d7002a4d248dd81070412082c345907b1f6625044a783552aa104c60d981b1264e2374a23875681a71aec03cc079001a1c643d080c701ee0a4c10580d30262260c10b82b505224ecc4d189a902d252cc4d54169813e03dc06781f30a9203cc0b487cb0eb64f0c4694131841a082425480d3018e0034a59895e81a70834104878900f203dc149820b01a64e9441f87d31d3a027cbc940d381a60eb403c80f70526082c09881ff042e0ad4148809f1d3a07c43e587d1278620f4469875b07dd07fe07b80cf018e00344c5896f0aee51a44c2871f131904c638c80d300f2031c00685c7041a00842da801f0b8608241058015095207fc2bb849308ba4d249c284b702620e4c1c8922d2456130491441ff801a1e8406393b3026205c44e74131841a0824254813101ee0a4c15a81f101ee033c1ee820b0522027c0ff8977041a082425489c9029624620ffc0f7019e031c00683dd041a08242bb94e92b7e25da03cc3fb01a6003438c87a1018e03dc2e385b50b8616f447883ad11d64eccb6b88f511f207fc10b88ed04b223ec249807911ee0e3c22296aa84b3165c2804079841a1a2c03c88f7088a49b411b918880f3006c1048015092623ec03c85492f063eca0ffc8f5041a16d4104801503fe0e3c8f591e708ca4d248f241ff91ea16d4104820b002a475c8ef846526924752069c20d0416003420680d3133e23bc38c80f70526264415a816581ee00343d080c7041a082c2068199276626543e587d1133221ac41e8165274a266c2498ea3132d0596106820906aa0d7cbbd898081a70834105800d081a2434063820d04160034206851b2966266a063c0d303fe031a069c1651256031c069820d0416003420683e911e5031e06980c707d20d2c063c1651242082c063923881a70964069825904122564b2f425982ca24ac0ff820d041600342068165125223cc1598935020e240c496861300e20bd20ffc20d041600342068165066624aa0b2c1ff069605920ffc105191205960b281ff09321ed20ffc1ff041a082c006840d01ee007c00a88e711de02fc2e241ff84b203ac106820b001a103400f8015069602fc0ff9239127d07fe075834b0fc607fc12c87e502da162407b81e5019e0834105800d081a0f7440187b7038a) (ReplayFast.packedGroup 6 0x570a8ead701084a38bca7a51d389525c0464251d1845655c41145087a466421c1419698a10f41a413e9086a17f597c9128287051642fc7c44d999f6616d48be8d9907423e528e7c26f2af609b28e3cd1b1a422d942b291b99a3652dc670517d9f6616d48be5189a3523bc41448438a2fb17fc115517b8b5e101a8b8c1570dde0b641a94a71925e29c25dfc277177e32d41de8cfc80cb019431e516d8d421aac195516b87820f341e78b62a2d31b8c0ac4de3887a10dc6f1516589ce1e1a8b0c63b00412c8e04b8272951f17ec4e48e968bbb2c8c52c8133151d17662ec85dd2c8a473a8accfdb22b145560488490a2971df43b7870ca207498c9bf507b8bf25bf24c3c3df0f0e261c83d50ff8f02076c27950c58eea431286fc7b70e112d6e2b28b5aa19b141c6b850c58c763f32859c73121bd3d6e00b8f5aa12f267ca0247bf8f7e4daa84ac04d08553e564e48228933717fc4cd443988723e5421f9628a12716e4a02508d8f3e265a3fdc7fb2625422e2ff822e887342d485e84391f2542261a18786a0ff07f41c4834103c11b9e0da86e6a0f71cac0105079a8961bac0104a19943627841b08a189a0316fc139497d92fa143c27e8d00a0eb07bc4f3506f933e416e4c79404a0b357e48a5503da0b24184232905aa06b191ca5e4ffd9ffa136c26e92929ffb4a3426f92a09fcf13648904b93972615745c54fdb89aa135c26892ea9f9f17f42144fcd8dda1ba40104f738c6a1e1a7b0c6fd0e061e1a7adc01d02b11b5e35586d69c5342c471490aa9d8705847614f55a00210f493d4f0b890a4f1277fc5c91c5d3bc69b68f55205a10c481a4eeba4763bac9218fe69dd710c42198fea9dd3029c0528a009c9b5e4472692a69dcb1c9c750464f811e193c1364ed78c0659f2761c15f1f4d3aeeb1290009d431b2474ec79f0ea13a5e117863d0c8a078270ece971c3a2d4a74bc3c9078e2dca73ec1a703420782735c6a5283939967ed838a9c9b4ad421f90149c8f4a1418c91169c5310fc7c842e585ca008270ec3d319dd38668d1843f1f75374e18891a69b93268406142318bfe08c26e1c091018536f608c80229b5f040407c81e093f727ec4f0813313b527ee096812f13f517deac082e9029e17da28bc517049936ae131863a9b4704740ac4cb1996254cc93a45f7a5ba0d442fb861c9b2f175c2ed915e986f31445528361186d215e018885687ff1b8c1ff4d7587360a426afc6ab05d52afe55f8d5f218a09ec9224d5f84fa0a248464c898a0e35d2631c6832b6914e629c81d6980f0e841394b7984960fba59cc3a104e92b4e1ef979b0f0d163e042858e957f41bc8dc828322f52aae8be90750506471a516c17b004527f65d28c4b18c6302c61e945318c92766aaf9610860b5a1418290e693af200cac449d3a66651d4a0549d189ce14b429789cf8f0e0134710419983320aaa47ac2a111e9272602f805b03c1271e2979260824b04943588e5c938b42b425949c3803a05024e0c19d03c126fe04b81e0937b26ec5ee8bd30c7e2f824ddd1551a3a191c6a349078dc61c42026c04d120d24ae026892a8bfb01342fe49b7809a53824d8c04d2a3526be02695ca852b013414a49ad809a36aa4d5c04d1dc926a6026942a934f0134ba342c9809a0b224d2c04d2bd913d602684f4934701346d749a1809a57424cfc04d2de51a8602686a0933b0134b65499b809a4c624ccc04d28ad265e0269702932b01347234993809a4fca389c04d0e251aae02686aa93230134a46471f809a1c7a4c7c04d299926360268b38931701349e548db809a236a2ffc04d0bfd1c5e0268716931301349eb46dd809a1b720a2c04d0289261e026939e930b01349b34983809a4d7a3c3c04d0f0d078602681e09303079c1d8972b287125f656b84f715a525b6026819d26cd253e02689070851211e3d39714805f00c401790e48eff085cb5447718a1e31e2026d757009916560c58593850a2e7a2c7d38f006254ea0eec5b90b621882026c04d06aa1dc42c785930efe2ddc2ca8710809b07744a788471ba625b4382804c908f1dc42c785930efe1acc5bb85950e1101367268847009925d61508290929f253c2c7859312af596c4a8c4f70a1e2b8a2cac58f0b2a3a824a7c58f0b2a11047508e4c83bb1dc42c785930efe368c0ee8b77086e1c444ab8eea83bb25d46d18e650b26253c4a8956712fa2b8c778895703b925d64ba8e2892fb090c7264975aad23bc43b8858f0b261dfc5bb87112a8612ec774494f8ee2163c2c9877f129d25ce55384f715490b1e34982c692e328cc4fe8a4a92df16e4369496d8b1e164c5bb496b803a09ca4b4c5df116616e4bda496793c60d5c4f3496586e20dac56749638bf618824afcd4312aa2bb24acc2a1051e0ae24abc5930b2a5d0a498c93116e5255628185191a69254e007971292a305740af8da2908f0854423823d1b2d253e3868b76929b372467d8ad106ea31324a4c947129235724a5c4f70a1e2bc24a4c5511ac9251e2ae85471abd25062af854716f124fe007955a927b0a3c790493b896a1a943a9c7210ea524e62048407001e16b421449378ac2227249ac66b0b2a0f8c77f4933848208fc9f145b59b7a16d2498d5fb16a524beaa08a5f07662982496c50b0a262bd2495c03b28ad24a66578c84924f04641908140924b1194b318e708dcf)))) (q (q (ReplayFast.packedGroup 6 0x56cc77f472b8f365142170c72b05c150e629585af08be00742d884b4a857003401045ff842a17fa9fcc3772dbd3a660f28e9898b31e4462c4c39805a30e245fc62d117d081632b9518810f081404349238caa248a9f9c5d52e654f561e3977ea7470fd49ea51bf8dde46fa223c20d088d4e662b38b8ca2b30c4c18a912685cb05ec1724fdb899a456276acfdb1da945860069160a2b3134c8ac41278d4e049a94dd39925354d060b59340a7434e849d183c507962cd29eed3dd15ae0dc462a49518a1625429eec36b06ee2a9a9ecc37715414f5e67e856516a94f2e1a795a90c894ef62a48b2d06e62d829d3c01727752a661bc837715314e8e62a83d116b94e865c68d0d0786321a3c4d5a90f114e7e21b9286a70b267c278529788ca4a5a172c00d05ca0ea29b6c12103c12e0e1bb892f17050b8617083a4a5372b441af8ab4997700343ac4c43a00611cc8074b8386ee4a6c5664b4b96962e0c62a83b719752e0e5c183c318852d2e5ae8b8316954d9e16f83a287d707b41e2879107d51e2e3ab882f0af51be63c586b70df12e16535850717094d862838d568287050c8b642e584c60b941d350d3af3230ea069c0d321a54d7e6268c5b07d2314a99ec5c909e14cee1d88ccaa2c3196c8b0458f88da163a81fc1ef15a13e5e81f8f9708ca3e7281fc47308ce40fa99cc09704e92e062ad8b80a66f2cbc62583cb18d54cce4c78294a5370ec45384b818aba157c5c04b638ac2158c5b1478f8f1e4a6c2cc4fadad4a3eb25e7c6e3277d2a2eaa58a8b2b5a2f3a991d7010bf242b42125079a0f21e1a98cc7e313114b7e9c28bf685672ecc1598ba2993f2f0c64f4a7994f229ea590cb212b3e2f42954c7a10ea9049e3528126a5434a845e652478132116a921c9c927753d26352832a97e732144854bd98a5a15e2589c37706be29da543d5b91e912a0e0f383ee911f0efc5de481d8d4222ca2a4c36b06f2093224cc3b110390ace1e58b12815f1a2c05782b30932152453d8bc50a322f322a4c68d0932223c05782b30a922a0c9368bdb16322f4c2b196a68a931a3424c888f015e0acc54393b3150649b45ed8bd317b21524b534a878d1a126444782b3015e4aa4541ca83120e491a541ca832486141c5f94a8395062a1a954d26d17b62f8449b8bd294f32a341d98a78a543551c6004bc187662f0294ec1370272008a541ca8309fe29f293ecbe107962c62590c3c507862c82447c2b3015e12644478f4997b6144c543488f86aa0acc0578f490f3a4e940fa883f111e1664287927c9e933d245e25243a48613fc28c8a82a4fb156c53f52759f7652c48094fd19fa208fc11c91669fa33eec1198fd0a4db2f141bb8a7ca3d347a4931d1ff24af468c11f901ca3ff09041228fbaa3fb47f48c791670476468a8fed1fd048208cc8ff5247815e12645ff50f99f4e43e411a90e6963f2a2c0968b1ea48b407421a9014a48729f45ed850317ad36861038da1047208cc6ca4da1840e368411a8e62a47b4d84109523b842a08ac2ffc2070bfd48ce7179232a47332bc2fc958f085548ce65794f5084948b60388a7aa4571b94914d72f0e11488e53f921b8a1e2f9a903c7a50d061bfc5694929925212a26cccd99159e0de45755201a3e208f480151fda3de08dc94051f5a342406c12192c2a3e745ac59683c9167547ae31e89ac87770eec59651e9a002463c121928096570ebc1e38b2aa3cf0ea40bd8d5f074947961f08645004607840908352a327402c94e8243232515f62e7857d0c2d47864c1813c842f085ca1651df928235742a98b7a9283156c4a0454d8aae153468d51dd812202a2651cca3184113d627a96fd0041476e91890a704f646528e7ce31239e0dac1b98adaa39f473c12651d78dd6181a8e7c37d06f22a7a8dec3df03c13fb600683fb0ea13cd679a8fc89713151c5c44f359e6a3fb28c0d1811f6a0a047dd518184fa0a1c7f1517f9306565a8bec2f10da13f0632283889f1b46f47e04d5ba472356c13f828523013cd613c901e9da30df41bb8b609b330df41bb8cec9947085c65149fd892a10921d0c6370f0d0ac67c78fb90512403a138c285215109be1438289213902be082826f05621a2c8eb80af0932041c34287a5132e09dc6cc827124725ae4393872513fa0ed41e08cb284e33e3483384412ca109be082868b23ae02bc37283e10f4a09dc158810701f61a1408489970c6e09bc13887130e560e8400b81e11b3242fc9dd83410b5a1b54a204d998dca0dfc38840af820a02ba24bd1db1e6902be0578d99020e1a2c7c684970702421a6ccc0af23ae1e9413b81070d160ac408483811b312afe8339650892f091411f965120ee0a0c8bf40af892e1a2c08382b1015e475c3d28499157e3b4419186c924725a940d98e1c9da31e9438486e10456592255fd3f722f9125e34581070562125c8e890be892f09dc24c91d70f4a02bc24b93650562041c34581091b322afc19186c92d4a06cc46e8e1d238d2afe3d287090dc208ac85f40af892e3b440838f8d087a10dc0578939157d3b468eb84970562041c07d868b02121e9413b91dd23be473cb9783df0e125c5c3ba8ed106560e6c0f08da31eb6003cabc82709da3473c205831d0b5e3b428efd1892e0242fa8eec7110e1e4fdc3c086e32e5e26748c451db88da4c8a8ecd283213a11cc93d51d78932) (q (ReplayFast.packedGroup 6 0x4d9422e8459180a005c29894e093fb2f4c5e38be914fe2f8c649872a8fd7144c53f427f84fe3e2c387972f2bf61fac13f82710f4e3e2c38886e30dc23afca9882bf13fa4622afdc7eb04fe09c43d38f8b0e221b8c3708ebf092610948c49531956609ba3f5d5fb04fe09c43d38f8b27ee1fac75f80af018a07e4a7d81a12ca23eca560cac12a61441e31b8732a20706a4062427fa20609c424a827f11963664580c601190a2c02300d7010c0109fe15a965d220e09fcb31c2a11f6559760829102a20f440c0578624a20709c488395ad057e0ad43d4866129e615ccb2e826f119634cc9b59103052959768838271057e1ea4ad682b50cc253cc2b98d9d052a1a2c69986031f6544c68568d32a20f031415a8d5b04de0a844658d99215a2c0282bd10720ae0a0c89850238882408a84ac5f92129596e8a585df2b69594eb298f8eacab08cc7e9426b84d60aaab29d0a7048641a2b28c9c9211509c61388a86ac4b589488c84d7252559164ca80209c5f1784a174601a15a1094717860106a151563359454ac6b1b8c21555b7815e0312a2ac0e70555476ea2a8020a0cb476cb5182450472420a138c2712b852ade15082b484e341941388f8b2a6a1b8c55b5065ab5a09c43d280af1f1656dca9a4f8b8d1609c276fc2a11dbd0d367e6834c84e357ec1388d5b2f565a7c7e88f8b05163e2411c9064ac53560c9ad4f8b846608fc1448f8aac4b134c26a9126ac472ba43088aeaac432bdc3208afaab1718cc31b8144a3b7429c7c7823d20f909c6afd826f84de562c1389196a35746ac67c517583a60aaa13fd1e923b60ac4121906904fe45d2b0ec11d05dd03e607c81011305586e1cd8182ac17588c3cf86c92ee5301615f8c0505695826aaf948b0af5301607d82aa84df562c1378c04abfb485427955fb820a0afaafcc1051ab557c62898d3eab9b09a415a4c31801a0fea54ec2a52b9927364e6867886b30d646188a9f06be2a72618c37706ca30c2af6d0f7046a3e92aefc71905715746371890aab9747e48cc55bf9392521255bc6e5156d56de3ba86e51f66422c15a82a12b6d56ae41e88b52b5556ee31c82aaab6f003c00b80c3210d38c638086fb2b6d0dce7188aeb06e62a82301d36b266213b42778603242947be11a91eeab7310f42179004ab6f1b74350890cab5b0f8c15a4aa589fe146455255ab8c8219e2169c2d3045232bc11581552df9567e7dc9001050e403a723ce47231d564e08e82ecab23557c9d6558f890a2fcaac5d09d231e0a24941557b8e1e570aabccb4d2af21844aa44cfdac620fbcac88d80971335fc2ae8b8887730ee467e555b875a0f146685549aa9232fc1df8d12856f55ec67783d116a50ad615a80af056d453646e9222a17312fc96a846d21713f6ea9f832a9e2f1b94aad4edb8d9251d4750491ba29a246c2688eda9237453478b891a98031c0c3508c009dab3f6c76a555b8e32556aac2cd2119c20f2c5b2557d99da1844675557b878a0f0c5b95509aa125b046355579969a18445a75571acaa5972ab4c4bd09ae43b26add0671ab5556ea8d86dc96ab04cc0978a6496632d546268b31079631d2600c7331ec12f06aad91b494f329e42878c0117822f32ab3c4bd2171556e25e91acaab3134c25e92aa860b577c1824b55aab233f41e88b54aab30f0cbcf494b9296355c27e8af4a257135425d912aaa97439c26a919aaa932d3c5b0428d814e0a328b5c1d122d5551e1898ddaa18b1df4862536d8b7e4ce208ec11d26d955064c18140aa771e9c3d186d09d7f1e9c75f553987160e043d392878dca1c225facbf5250d41665ef861117b940f681e905908da11cc89a4c7b99062aa42818c7aaa370894bd25519aa32546aa99cf7308b13fde72b85bf1fed14e629c9332aa372a8c1bb8c4ca82757dc35391bd824204748de82e89f0b093430a861118cd2ac6b2994128e173dcc22f4371a73a4ea49e8435986e20dac1ac8ab08c631de4a6746298c6218d44c4862889bb1e7c38544db9f0a136c26e551986e20dac5685511ab5e1a827b9c6311ee554362568c7caa0f14ac25853d983ee50824b2c96527b2312aa82c37b2b5953f68468380a9eb1d2ca3a54e1932e422aa6bc3d3078e316aa68c94b1a351dc627e8770a99b1f6cbdb54bd8c6e18cc7b0467f932e0e0227ac67f09e94a1e5eb8a7d0a122f7a840d081251e10bc94a5081886a10ec94345c7a41e171c8404df78ac62dca687c6150c26343a26dcf851bee136c98854ab8ec2531293ed27d17893bee24295491df52b061bb835f1581527ea578b76a91f5cf49a7548d8f3e437a396d5d308ba116c3968f609d5f50148a94b9787363abc1774b41972e2d029b0c5b70b5e188259ec94b26c22bd255dcb3d1a252ade4be8abb06ee0d7c27b8ab696272c4c5db836514f5520e2af855d16e551f60bb9338a8eb1dd43b58708a8af4d3cb9e9554a8a70f2c6595451839a06aaa09cd1f0c22347226ed2ef09ba4b9a6b5c565161d35a69b5961112512dfe6b58cfb07962dfa5becb7d1ad20f2c67c52598026504a889d25906260bec8895259a4b20c048975441a9ae084aa1ec79112b945ae0e481aa95a71e9456945958626165247bc3c711ed239e2aa88e69eb31c84af848bf88e622fa102c1ed04090876006821c965756ec7ac4b1596562c52590d16b16412cae1e08b2a9dff) (ReplayFast.packedGroup 6 0x2b6266fc013008a337a620c79b07de236441d81c129992da6ab491c3097e43d2534d12d23420c6496349fd920620fa281ca6913fa2da42818a62966731045998c50addf0f7c17356eb92ba2d9ab73c0cf2f59208e0068dfd104548ce25492329fe740bc1818ff2adcb017407456e382721724b6547b58f6a072a6c2c761289d2e4e5c9855f0ad636128f5c13923d5556625791528a9f153c5b285531a31153e2a7856916d54b06aac92c0a2cb267c8b24c119822397ab70c1f92dbf06c49fe9338adbb00b401b8f9ea0d752c48354fe989663fa419556d9816e02f40114acd842a081c56640f9a62603e49915453987a312c1d88b2ea7af0cec1824b6396c64f5a0e5c1d3039606aa988c9c30282191408c8352a44f557c402845ea3930cf419f931103ae07827d0cfa1244d24c649891c928a60e341df8930adaf33ac6a383cb16dd51c611b8fd2a44f0c54869d04d046a489a7d0c315170b090c11b8fde96a308dc7d040d3a1a651c45a880d294d32e1428c84ff14d1434e5a890d328e15b56588856514dd23be07088eea3f747ec11a9012968f0eb45a35209a412127a8ebc41f23ad55262919548acb7195ca4b521facb613c28c5d64d0976134c90f82352385458e8c59163047a3eda9d0c50b27415b2e0d2819f03c1270e00889c280e701cc7f956c99fa608dc8155165a82e14b48b28fe8ad830e2490bd36b1a6540e6af78513125d027604e85c89b2b08f46ca46bfa07208d490b45db8bb61afc10956b7876655cab43cadb16220f2c5375681863a58c68e98d32a6770cac4ec9152970f2e1cb5b4c339542302c6338c4b040a30ca357c6af29154c460f0839f2b254c2e3228352a60b1c94b7c51af8316435a824cfe7093d13068d784c1267541061219630a07741248d7824326093fee4948d329fd3267ca0442d7a0823fec80d8fe905ae40ea972d30b262111ae972846a84ff24bc28a827ea6775bc48da5311a5c2130c97751c9a67633ba8d7d1c92dde46ba982d31125ce131c9824971925e01c40358970ac635a1c81384c3205d31feb2882bc98db31fc636854718dd4aceb409630970f133426792b2928325045c356b987124f369b58b76a60f1e7cae144f5842a4cc410384f30eda13d2975d55f2c224f32235c46b25d612ec98356b7a58e134c95653cd874a0e8c35693ccad67184433c51df8c224eba5c3d1df0a9e15a45c356ab82f214f2ab5c31d2ad52e365c68551170d0b8600682e107461c648ba5211a36a40bc11a921098ff156c2a78c7ead475844aaf9392a2e73f2c8e6823d22e5130626c84c123855a6e7e582ff1f6d5a661ee974aad27028c0785681a8b219e2b3fc107057959f6b088e39272559ee8788317239959760059764acb71dd43be878120f146f68de82eaaca35154998935c93b32764a9f4f49ac223d2425a4c7998f213f455351c7ab0a471ab1ac09b073a09d2b17cf89048a41da97fc46708e64bfab0fccf72cf62dea9f8c6352771431e264846508e6431a280c5010c954a869f8902d08ea3e4a8e2c23f048a47121bacba717d60dd453f4c07812e301a4b5c637073a25ac4d4510fa21e4a828edd0cb08ca42f2887d10f1a1a0f4c5ae510f87920f1c5c64d659702587c6b24bbb856a1a14155431188a63f3217ccbbb06220be48874bbba2660bdc92d498d931a2eec8ed560d8d761d424dfc04d03c2253c07080228127024c4df51db931a476aa6dc1191345323e1b28b3e86d30da4647496792ce286293ec6a72ef5383621284270b6e38328c4d1891f3610ec7c95189887a110485e4e1d9c3a49f2774d18929b658ba1fecee907f957f61e49572abf7144cadcc51115f14a4e808843d252556b63709634aa9312240f05513a80a39ca557caaf06ee0d946474aaf95860d7c5575383873a441a79ad1811e694cde3d2800d15a6268a94fcf7327593f9e0aa8fe6a53318b4793529788e640a28aac08b22a93ff60d4949c9fcf0394b0642b7856e4cda621cffd22323f9c89343a1aa260e842304b6198863e3a1b1c363167e29841b48b60a3134a3cbc790028a034e0c202421b84361402854d189215211c4239929ea15342a423790a4a523522caaf96aea15f42bc85592b108ea4ab278dc2ff062e44325dfcbbf1e3549b6948926d08de4a5a948d291253e118c94c5531aaca143c2868af8a73f4a3c801824323214a36345928d00360abc9cf82d31a654e7e3d2925f27ee265c91d5385855e32ba991cdfd26254a363458fb2a51302f405b8788a4db4a342349288a4a326840605189a5224a3423a909ea0f75dec1ac4803a0f6008440193849e4f175c79382129f17404418c8fa49b7f267c2574c938d425cb25ebd25123220c0c9494bbb84c600825a7c3271b7e0cb2589d5b9273e400a566c1370e2d29c664295fc93fb2e145b6492f925e29c456e83b1159909fe5a795488037006c649918904e35cbc387401bab5a2f5c649827f04e20afc8c487a71d7e4fdc3888495020a2c4c36c86e313fa3e2c4ce95ff21022f7453e8bc5177208f45dd801b2f19300e3098c0297af09c464980af04fe174c8c48ebf2a6a2c4c371900d200610ec53e84fd17ad462613f959a9f1740348018f8f0876310c5e94c93aa8609c4b9487a704fe1a2c9b082bf2cb61254af1810519263e2c5899323190a20c49364f8ba14227f2649c7a72b5a))) (q (ReplayFast.packedGroup 6 0x430234ac6950bb5064e0f280a303252c8e11e90e08f0746ac3238bac8aef4cc47ca81d12da114169098b451f8d025e04b81f70f06041478792fd02f20e2428282b51e1e05e40d985770b36566c1958d5b067e0a949c14a2d9e1e3ac40d94783812e07dc05d82ad036648640638f0f22d605e41c4832b067e0a4485b8b390b3614167a496b8812f025c15a83890f061d5c28280db020a28b419582db067a356c08481e1248a14bcb5c4a2d812e14145ff457f945a15fc7ec47838656141404b8389067a0cfc19582d922de02bc3d5849b01ba326c08481e1180a1e1c31b8b228a0b07ec1c480fb0a0a1e0c3d188c52666485a282c389065645bc16c84db84fe597a04bc389020a5314156800d04ee0d54057832b22de52fc148804705b60cf419f80fb0212555485b81e11672025c92291e509b6126c3d5847f1fce14143ab44db815e1d242cd8bbd09b657baa62c32b055a041414880fb02120e24a5f833d03c245ec99c54539abe090c8dd4c758c3e31d491254378c26361a919ccaf246530ce0578c32997707dc0d88137027232ea0cdc19b203d43368668b06a7ff12b42c053f997fe2c5c48552f79f8e057487851b7a0be135c86e4bad8c8634425d1cbad17462e9c49b8bb287370cf41cd81e0a06b02bc81a80af2c4131ee21b92f6968b10dc8db4b178dc60fe258ac63f18f50eee58a8b45162e0eea9c1c6ab27061e1a447c88f17a143166af815d20790c4618890c4a7b35d6c4594947a372251c68d4cbb99765b2a972cc6b18ce18fc62e4e53855a4b924d5d56f1ca626aa9e7c497060e42829b8c72726db1e8c3a8518b976a559a2e0c5c11782462c11f9654a6a724343a5814498eb11b435f4bc198ea2f0298fc5fd0855333e21e843b1f8d2ef6498965e8a0b15142bd8505177a0604667850d2c3d136e3ab84da9fe7514c5a3cff307862d1a7dfc4bd204d3e5eab1940903024db26f1cf691bc63efa6afcf971abd14ee120823f2055026604c853b03ad2ce604b81d70c6e2ce297fc085089d136eabc84daa5cb4ce4148521da2024874264920c9c1338249bf52c78e9a1d2c0eb45d98bb24f3a920c2b3060a4902923c20900c6008a920c40d0775464eaeb95b4a1130a2c7dd4cb99972464a29dc53b08bd25be2d6896e9a030aa4844439b812e0e6c68095929fe758145a94fe584f20a1c9204b21ad360bec18a8ffe85672c841594fbf9ed23fcc2178fbe97573f949fa902485672eac159505984be1cca601d0590c2a300a299c533248d3a1e97f846d25b1141605780eb0a0a3a1c9f18027005a42f25ded5ef092e46e22a6d1b916ca153468c4b17977a0edc58b52b59f7a11048d851db892e3c5418a91ba9dd7230477550db98aa2eb41e38b349e4b51ec15594552bc9125e24b8f249feb3fd485e90db08de435a7facff525da11c49874ff588ea11cc9734e87a686476c74392ff25b12d165a283ba9f7f3fd47df4c8398ae22746415245812e586a81bc9890c493fd67fa8303206d1416687889d0a09343e687957ca17f0a2c83b4edf9ab63b7c85f5213888210d47df428d8c8e0a32818c43508824dc48184d818ef61d425cbc1e1023a2e5a6b8d245088210dc95a45058a0a184490945059a7e35c42828d80a427184c6a047378ce21cda5d4c2cf175128de167921303d628da91ad39b067e5cf21dcd55b0771484e1678ba915ad34261f0953308b611641a180de96b72d6c68451f384fa48d28a3d2250b8a0a04b2f507588ca3e321cad02d072a40927c9c46f08ca451a6afd02d204a11b47c946e7990a1b9a5d5d4d723e52ea60f9907497430f24a624b95adde357a2f8cba9174e2e545d585f11741481604580e8a16742cc19f939a93ab27545304d7f83b254f24d3c3fb0f6e269a669c4bb21d92e2666984fd159128b66bf8b88900b0e8c4028a2c8c0f1e1c303880aa38b1f147fe4fc59f4e44bc12190e69973471482282411f892d665ac83b7197117ae2f585e9240a12ec9095291808a59ba4b6c1d512d9208e75288228f6b00343da527fa6ca4a425cbc097172d475e334951a8b1f0a242c74bc38f3250da1e7c3cf1785199e33391d6920f18e4b1a426b8f4e241a06fc0df04d5486605d93d8a3870544a8651a18a8a23726dec20d1b7945663cc94c6951f082454745f78d4e17da74bc2091d2d3eb605d8fac9fdb079c9fc496d838e25b2479c09111e523aebd888ea98b307b462c43eb86da0faa5c6c79f1fd92e265c48b8c92d72a744b5495b85ba3f341a8871912b502760e881d9013941067238191031e415281dc63d03612d161e68b15076a2d12660c01126a50f3e1e083b5079e3302723d11724fe063484e4b1d963a0f341e18bcc963b2c741e08b5c9ba704647a286af05cd1306260903b20824b9263ac4d32ced25ae4b5878685770f8c15d4385ad5a0e12090c2eb05d204849ff43bb962a30ec1dd8ba2918b1e8c2b888c4987f01046ce814080cb4c7c9948065036130d62dc86e92b051c5e10a82070e2d303663a8c4d076630fa185cc0d061e0c2c6e990e686170c2c18490f4981b391c8ac9199062e439254cca9918390c3e1868307061e44ca51dc1d30a850be617c95dc85cb0bac17282e8946328ac05183628d7f00fc7c693710d7d2816121921893ff28ec4ff8a3107622812102caa3186a3134606820518e144b65878a6d0796) (q (ReplayFast.packedGroup 6 0x2e2217cd033039652cc81241b5a0663b240e585cb29661d5c9d58e530a8a13745bb85172c4e54c48d981b52142476458d83ad29de227466c8515159106d600680bd016e06a499e81b505f23c6caf09126a3675d045bb51ad93865092819d0331d920d628b4c7232959459e944932906a140e6372928926524b72819c5cb28c23b248e74ee389e20034471916a9da702bc81c4ec98b963b246c0d4b32b85072eb978e93039533763ab96cb264236020e5c1cb06160bc472985cb19b9072e72994b5052245ac0e5875716364eac2e594b31da60fe428b4ed39ca6569419596110936124420384090b5a003c278842a9cc74f3c8dd4419851e1062729c76d2ee5172e2e5868b296640ca547c2a7151d21b61c594a10711172e345862510da16bc2d68b8d0e4e172c8b48e531e1d172e34594b3094621b414885af0b5a2e3439385df0b624eaca0b85cb2a8609dc0c280eb055a09d404089c305e237a65e08b9f168921b634586250f3e21b400694b305224ecc8b480eb055a4d3c8b386c90d820b344e18e3f1bd20f7c13187272c8937a63828f6504ea40fcac58ed31cc63b8c17d8de8a2cf1e7c00695a52c1a17e42d9849a90db21b4083916890db550c02397290f3e459c8b581cb001a0a448b481f71e1e4864a1292fd1ca621b4ac5960ca2d31a2c7fe516783aa514289ac74d0e961a84b2250ff855e521287ed4af2ab142d6b349571046a43f2495c0af125540e603e928ca04b0a4458d90a12a6124ae0d381a112564a32231c46325753c96792935c9fcb17844b14f93adea3e4c89c84692269118e0588fe5262e09e41438463249135562c585891aa9373608281b29b1701c453a4753aa3e1d4ca0b4065801a0192669c1151b5d09b6139826d0b6e18cc1f186dc985f186ca3a4b1981461a3a544d20322ce0c0c8f14a858f2e5baa53bd40508d529ce5e68cf7014e2d72408d2870701200e083801a8d6304e40234477a39246f21fbc5b10b5a3732163c2c709aa334a163d1ad097e43a215dc3f7058d07364cb916880ef01dc10f81cc83b713b487f849d0f0d07360e682bb00ee566c54387a7106248242ce81db0f0a1dec23b96d118fa27440b986b10b011deeb979543108d11de37187a7241216743c2877703a2273c2768151093e11dc2c084b50d63077412844778a56041c19bd2d31abe10dc21e92cd08da42d20edc8312b362a1c03b82bb039a1e9c904859d0dc60cdc0ec81db0f0e1274276893908ed1276296933288ef05543d386e309d24dec3bd849d0b010cde418959b150e01dc15d81cd0f4e48242ce96d112720cdcb6889392b6631f44e886b10b01073615d80772b362a1c41880af001a031423b87a7039a15c434286e310065b4427690ff02a20a52401c6e32d9e101c358877b98fa0ffc0ed85f929ea17f2358c6e32d9e13a4b6684590a5230bc00245298dc61e1c40194f4839b1e9c371859f03920734b6889390d0a1e1c39286b088ef01dc05780c50576566c54387a710621b8c23b859f03920734b688c7d12721dec34285288ef724e4358d53311b914a63d3859f039a1e1c29b88dc88ef20c4acd8a8700ee0aec3d386e30b0211dc27683ff127258dc2fc849da736510c81c44778f4e1b8c29686850f0e43fc49c83378806001215dc07714ae2a1c24a851313ba0cdc2498a8d0146079415d8a88866f01dcacd8a871062125406283370ba611da19bd59b10622a1c3d3849500ee031452b851313ba028c20185d30dc60cdc3c38d8b144a001219bc00d0dc61c943908723295e107c24283fb066d11de00686e30ef2121c19bc3f92a862c6215dc63f0d1d01de2898a872b361e9c86094fb296620c43718a8d150a100c38d807708ee124c24a8a8913ba18fc3c6849d066e0aec3c34337950a1624335848b0cf629cca5784ed190a22bc1ee88110b621ac453b889b080e0cdc9334477950a151454096cf088a101c00287870ca611dc3428a8880ef100c543959b0f4e430454294b3151a53ec41886e300ee2a04b679761088a101c96d85290c7e4094544819b815e01f203bd59b106201dc0ec848d2da101de418959b0dc62a1c3d381f92182518ca598a8d09262a2431f849513ba1dec3bb84032666124421080770336241642395432c95066e0088831150e07e43bb877b2b361e9c860933326d62414a7d972f2b4200f4b71932b2366066c53a82fb24cd01de2018077081201bc81654638ef61ddc3e08485266613b224ec6530cae1e1c1f18a728937127424d4529888214a454480af0ba551662229462a88b0ddc1f753d18cde0afa7afc78d0c7e4f4258cc07d1abd246632a891894af295c2898b1881e7568c41f87d310e23d7c079486991721f4c43444778c7e1e3433d962d08ed50063ac80af020e21b4b4a50859abe46ec24b8235050a0a1c8425245835203e290bd4b3027d484e6ad8bfea0f71a9c0104c93828a324a81fd07b239d3d46019959529a93bde829906104fa4142776d4451ce90e4e1c99459280107d60fa8cf703da2bd20fac1f5207d37e667b8af506da31ba617cf51185e37e26f4cde91cc63bdcaab858f1dd9479603e801aa35717e4b35518b8d0e1a048b250e1931e3fe2860c57329e51276057849ca067041425149c5938a27627f3c43d1fcd3ff6a5984a29fcf10bc8194bb5868608aa5d6d49d1ffa53ca5a2cbb52316) (ReplayFast.packedGroup 6 0x52d486b4e319a2211948d88d1108da52d483b4d119a22432c7438e931a22432c74391492e5e135c9804ddf8b361d342c14d978d0a128a688d4b525b211bc97d8d1109aa4522688cf4f0082334e0d48ba9827a045e08b8cd31bf91b5e082893c8a7340d405794c883ab075429c41ff83fe1b5a336c6330cd91c7e0738f24851b0f4c14641df83be1c7a19fc77d067d016e02d930288ab0d5481940e181c211520bdc17b26cd28de51b85971751037e33280de817f010405f89c18346077c4e041f383e645624adc20d12b533f69d28cfc9893177c7184c0d87c23c5a2fbc5df0bed13d610484f4802b005498845018baa14024c6c00d13190f7e1ef91e68a73071c29c48fb801a40ea45bd363244d03e60ef80f887730ee460643b5876a52423eec57311f5064e068816d088a064c3ee886b10f612043b088b683c7078c0f281e713cd30f6688856516bd2ed68208e47214a062c8904795976a1e543cb8ce8976b35043ce8cec880b377c29585bf0f8212d4081898e860b43d4202830522b9101672a915f21ea2ed489f8d9720c611cc14494b10486090411b8fb1224e441420293d72a1d10165da913f1caa30f48af85d51b2e418c2398405108a4d5c6244e55976a44fc21e8eb29b2f43d46cb8305a8860c147d84d97a2ba3dac7d890f5046e37648824c3d976a44fc01c90f4860b08d411f9105060a449a5dad543176a28947d84bb59ed64572344c03b27290c16182868b0d110c162fd822b06760144a42801722661a2c1828963176a0e3c2d7827522151a26182838d1caa0a84154910b0d123c6c0284305a2be17eca218fb11b2e32bc115914306762ed44b185e1227e10cc3128df3060a30f25dac5fb195e19445da86212286510c7d885e12bae44fc21986252da20af424a8956976b17ec6578bb512c618942f085b10e0e4e6c87e4d97a8863ec414982a1221618b487a802b1b2e09f412a93570fde084c178896307ee0c12344c33b2a5239dc00c89a90e0e1a24a174f1b871e44ca75ac2f107153acea218fb09cb752cc0624df79312006a64fc03b1b85312615082931cb6442a5ddcbbb0ada15845b64bbb9bee350a3c2ceb51c22014c02a8e7c8f0308541038ea500b6017c73e477383521d5a2dac66522d10b163d2870c83bf041479f868b03be1e143b982c50b691dce3b987810e120f841c483268f0b07fc2da41df9d6616d41f0954503be041c6d041df87c6077c3829443251a0af20efd44329be081c10a878503be006c946841897672eec15f43cfa9664b7a1dec1fb093a578a1d7c3cf077a316c5d983af18910ef639a8c9f077a0f2461d4ee19a4233841e28c5c8c2f4f4430b466d854a19b2764d01106063fba355d1eb23c111de355847699b3078c0f38a7a87b70f6c1eb8bb695972b2c1bb837d197d2b2e5658379158531e62b38f30986b470425f90ee85bb0b7461a4c398efa1dd43b6800f002607325cacf5b01252e263ba876d0bfe2ed219fc76d067e2e52564ca6515920ec44b64ac9958e29944b683b10a26330a125c07103da1e6c309824b288929965b2851314c92a3e364879f0f1525b6670851315a1201e1478ab6900344ac25f92aa8f870e34aaa40ab855a006a041d28d0c49014602891ed231a08d43e1405780c646aa028d18d015625b493b8057055e49e40418fff00a2426c4008fe524d2201c020843d1ce22b2425d8acd26a249c2403c4d52229200602b896d24ee02ac156927901063ffc028909b231a00ac150922f0c5a175c13b82931dc2211442693570ff222f412b821324de020418280412f4e068c0ce8a8e810702ac02b82ad00f9015e3e1896d24ee015c312896d0d1649da02bc96d24ee1a2c4b6927726c202ac4b6927700ae1944154927900a2426c40387070dfe4634150922f04fa0a4c04185e124d210f404c926f117a20047bb48079dc236bc15f408392da258c93b4057a4aa02ac150922f0526020c7ff805724f2201c9be408380ce006a028c96d24ee0144041496da31a510cb384807a31a00ec01e909b222a0c3446040ab81561f0ea218ffe815702ac93b8243231902ae15a87c30156426ca42801906562b34acb47c3a31a02ac84d92790bae32bc935948500b6017c024800f29123ffc2fd822b04125ca477082c3056a10dc13b925b0f860af43419319240e54223e1d18d1dc203ac6d7896d222a0c14b4e40aba9123ffc041805124f1020e8c680830f8608fc92a4083a31a49e4144802b05422e24917880701061f1c42580ab0d1601bc7388fe524d11f0ea908651231a49e414485d7041200ac3e182ad290a32bc935843718720214041926f28ae48ba61cc019002e003c0758c39280249a23e1c0eb231a0a2463c80ab0f864d5c15a8b8985260a845c44c79810a020c93788f5245d2f3e2fc93469713396c9174ac99dc20144237909b248a49ca495c52b269d145e83c931e89bb1c741df8c8085cb1c2c00e8294836b172ca5981b5179e570a0dac4dd296653a43c082e5017606d449584a0836b13743be81b529662ddc36382e5001a1dd43db90330396172c28b828f0c75145e242908112ad13762e594b3277e2dda17cd46711c90b9681981cb0b9652cc17294e9277e42a4a9842e5836a40cc76481cb0b9652cc2a2874b05f24efc36386c124be423437186e105ca252c4be93eb23b2227463c897d075a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1446d4989800a262236ec0050db905160028144930b00144c24983800a260a3c3c0050f0d078600281e089f3255c28984f915fd368e002906e974f00140ce929d034601325cbc0052b5e267a049c005012609d24d5c1eb2971223e090840c8463001417495f70e4e00643c3871904611b9e11282b481e707c432a80d101e6239224cd55f0e9225ec52b8499111d1a0e56083bf155d0bfe17e82ff060918ce770965e87d700146fb4267800a3952105c00503a60a8c4d541df800a0cfc1059443056a0a8c150838b07021c1437f8707131212a41a987150c6e07440e4815303be1a2c319940704ce4254322804519a64d741f584971abe3c548ed96bb00e24b4439e8aac87d748242a283eb1d0a4b4c7b48de3050e2e9a1f5cadf1a42317467089bd07d518ce4e18272867f37bc792833f054a0ad219fc0051bde3c9408c831d067e1a0c33687071e3618cc0e381c9057a364c09f4633800a37bc7928119063a0cfc341866d0c661c1c78d9691091e1b9c7988b97063a0b346d14f25800a1c1c18e898929b61c9c7924f31867a0ceca1890b69e4b001418e8119067e07fca6d923527051a0e0028683266d3c6e002825b054a536a256c4ad2e9d3c5e0f38ad09df71b14366802096ab06140968b5515453b769ff84f09d67004c17193ca8b7b10ac2de80229c1b12147064eb189a613541824eab85164f7a1eac313006a0f52746c2fb1f013a167428437085e404a742d2a7087a405272cc68b1fc90c2618491291cb2550c8974e598c12373e7e28309144a44a26e2c5d508ca396445e43098612439c0338dc51f892076002881c9b8b019c11f90f9222e17ec2009755230d368653f807117a5365696b84870ae2126a184d4431f4d0bce18382f30612438a6bcc005008649424ead59105210f8e6428caf22e1081e0b292ec800b081caa1800487c313f46bc41e383c657d44ea4005800a081ea2183e11b8a081c11a8e8487c3510c10382371b2900160028ed307c63682002c0051b9e0f841c4870509a63a326e7c3e11b9e5514a918da09b9f3aac002952309a6373a755c235040d0f8e1f1967e9c37386cadf4e87a58e3ac2735c74b0e9a17fa72ec5fb2c511c464ca871095071e6c5414897912e593a703cd1b0a1e2b7a688d04708824c3a351c6a300de01c44f548ab88da22aa669d48f27f52ffe24293b8812f02bc3128096975311b49c64abf9dba025a455c28b0c5602149ef88ab2ec9063e55f818f031a42c255fd1af2585276617a9152938b079c5cc498badee2802172c52b25ae0b924bbc10726ee3bea140d05705020a2c82948cd86823e5244bc897050e47ca44bd35522f120a6a29816482b742846af815b20791ef6127955e8be73e248448fc88bdf041c2d3c355003513966a28ae889c7160c82344e1aba22ffa23cc657053d114613b82b488370dfc96e43398d761d52043c08708ea059420d94470672114497a840f00263fe425f92f288a338540b2441b82ca106c26b8e930671106e70a92f8867338548a04087810e41da0c4d439269200440098ff6812b0254477845c810f11440b28a251f3600d42eb823f214e021c42c87f90c3e106c13b88f5157d021e2eb81651c2a430c5128f9b009e10dc11f84010886021c2f385a70be617bc0c4841709c2138c27290d109664264180810f0f7a206c16a83391052219c26884788f7b00d409487ef042646dc55f85e31cd5062670a90c30be6420c5128f9b047e429c01a844308fe4d9455f96a903121fbc20dc8910426437417883010bc642649a486a7002639720c4d365212216949ab8257010245ec22e4087886e0574027803507e6175c7038e0b0312106c23f84e109c613949b290d1157e4244259862d21320c0408782130f7a1fbc3fb80d1010e1f5c4bb81e502690626027818882cb3444232846d021642f40b284519d26417a0b2c4d72e5e4372085c10b1a221194a5a80412276225c0b28d1108ca38c4a5a810b008244ec01d902b0c5608fc11a928f241a4abc18f880724ca585491f4165820a52d47188d1108ca059414392ae82cb34442328e31296a042c01280412276114401d902b0bae18ac10987f70fae2334932810f02ba04d40c28649247e02240b292ae919b042c0128e310bae344423294b50026010489d845104261fbc9ab803b20561a9cac0838d27ea48fc466928f02b60a3c53a48cda96a3444232810b1c62004c01d902b1cba08d49064649851e0312085cd1108ca52d40028e471c62042c17892452276114618992ae821734442328e31296a11440028e47021619240d081a713164dca324c0ff1d55114613e86d7247d042e6888465296a00140858451175244ea228c10b1c62175c6888465296a40ac01582130fe622943f7884f0f5e4d5c6888465296a40ac32492ef1c8e38c42eb84bf25c204146ef80050c5603046fe8081011a023c762926108a248fc270852d0b3a095c928829302ae13a44cd92cf241a10dc466410b9c62175c6888465296a40ac01582130fee1f5c32492ef1c8e18ac0c281a9034e44ec9578105127a48fc044816524ca00140ae84bf026a4b8408584b32d46276418f8157190a27144d092468c93344423294b519a6135c89d44518c56160c2bd87350a421924228866f2f15334e6888465296a00146698e469cab045cacb4e479a22119423492e708da) (ReplayFast.packedGroup 6 0x1ab426994c11d263c8a356cb4100ae247c2698bf71d26046c6fb8f190a5636c4a8392d70b7e1ab457f8e570b36270cae18ea10af137de2c6862b08da398442788a31d563c025fbc4d309ae38ccaa18e17144a5c74121971e923f2fdc269891e97ef3a4c26b8bf69ba7162c2c38d569ba316342c593da991710cca584c7188da11cc78c4bf78f6239025d7c4cf00ad2d063678f2f00ae135c7498e509577510c6e54aa59b763d8c1218e7a946b090c73745c18b820d3a4d8cec12e323c624acc4cf1e452496367891f897a3c7a367c4d300ad1aa62c685890b0e2fbc2498bf68b834e4420a45a78f4e247a1e7c5890b0e0f3a297c4310829015e02b8f8289d71cc4a40405780ae3a3a22ac033069f175471d405788aa13ac799834f1c2611cc02b8f4308661aa40274057869e384c2758f3308aa175c2978391046a090c7ab8eb700ae3dfa297c45509d610f4799434f89d63ccc22a843d09d63ccc1a787ef020a213c2608f570fee212c738846f1eea1014bd49152809f16342c5804f0866105a260c4652e190d3e2608f7f09d63ccc22a8589020a1a2c1a78ddb046a08fc1788eb71dfa25647678f11087a551c17d8925060a01447ab97a70676374a275c4c12a863dfa260c24308ab510c6e8434f850e3c42161c32b065a0dfc83b42458d1a1a144cf80af0b3a091416482af0586076427484eb03b50b266ce80c521820a52161c9a105860a54a768f4e858715cc2978ea51361091625794050ae637f2115c7670eba09141158cf8848b16346788587092633da115c22b0b1a33c42c3849519ed08ae67081bb0386506451a417586b20b0c8e7409b820e07dc082809b0b4e0ab4164935b1bee08ac0ba81790b6e474494d845f04890b262d3809b157a11545608355253618fcb4f4265a5923ce4926409b8136473c37285a7055a099408281f706aa03ec16484c10bf60d3a260c1f7206e07440bb8e6d01260a421a7c10504ca169c156809b2a3203ec0fb85ad0b6e0a44a3e90bd08160784122834528ad0b761b58aa4813707dc08285a7055a099405782910136386c0bb93612671026e08285a705220d5415682dd001a1f9422a826503ee130404d817726720d3c2d786e50d9d026e1aa81f7020a09942d382ad001a0a448f482f1195e03ac0c289c9206e3c3c94e85ad0816020404d925d048a17048d496588b8308fc12085931f3509164998244869f0ab40e881772bd62ce41a78f650366166c74344c1995e45bc193976b02720d140f080931fee05e42d78e092ac64d2426042459abe0914718426586aa42b40fb85a708aa2d0455d92dd2ef6076413285b10bbe17845d78fb1243250242e04baf86aa04142d38b4104ca5a7c22a8abb0bc2177c37282ad21aa0a44aaa8baf29fe24b4b2c426586aa003408285a716825a7c22a8abb25ba5dec156903922d60a44a8e82652a322ebc49596a1120e05142e04baf9e5608fc6af4265a5ba054c372977b05ba4354190929d2aaa099401085f50bf216cca7f849a95770d5455d969e96830d547d94abb815e2d044e5863f2c022aea595cb2b175e31c43238c8a993b2bb41bb8cee991f24bc5c18c8e957b02bc64e80af06ee0d7c55e4e319c624d0a861d19108e6465a83fd07f0da1123e4d28dbf091e127c330963929ee12c285ec28f28fa06aa85bd099084a26740bb93eea14f3c542368473097a4b52852c1f12d7d26664c496fa834300ec0d08998a13734546708d21147a2f4c06887910792526a811d767057d3f9e811843b1fcd408e8118437086a40aa811d023259d42660268426a12f56ac4b050958d66211a162c1dd0dbe0b12848c04d26f5422e32a88fea1131e1c3928f6898e71e346395083876e4d02840c641289d27163cb88c9138941fe9ec87a1103941e634587050c4930d661a84b909a243b2172ca5703ce07945054005800a0b92466c0051199025e00280968e2300143884405800a101208bc005022d41de002961c877b00141de4d93800a364a837c0052a811aae00286aaa0c700148f04b95800a2e523c2c0050f091276002849ca0bf001489a4529800a14a228bc0050a2d324e0028c92a0b700148c54cbb800a32ea82bc005263d0e6e002839a88ef001423b4577800a15da829c00521c14106002917ea07700149a94d01800a340281bc005248540d600290368c0f0014303496b800a25aa819c00524a1409600296e29fd300147f44fff800a45927fbc0052d953fbe00295489fcb001499b4dbf800a36fa7e7c005253d39f60028e7c9b9300146e449bf800a26fa600c005180131260028c489f8b001484b4fb1800a564a7d3c00521293e56002958a8e170014385411d800a0472314c0050c513e0600294bc9ee7001482d4f6b800a3dca7b4c0052a653d8600295108e5b00143964f5b800a53827a7c00526653cfe00290789e6300148b64f25800a41fa78dc0051f9d266e002899a9d2f00148454e55800a3d826fbc0051f29274600289d0939300144e449cf800a273a6f7c0051d2d36be0028dae929f00144a7404d800a01322fec0050bf926de00289b6936300144d849af800a26ba14ac005052926b600289ac935300144d44aff800a512a4d2c0051349268e00289a2934300144d0499f800a267a350c0050d412676002899c933300144cc4995800a26524c9c0051325263e002898e91b7)) (q (ReplayFast.packedGroup 6 0x6fc2c384f395ea144c68d43d19a6e100c6ae41bf807a063435681bf0457119c2398f52837f015c35987630b1206fc1e88d1915be13cc2b9857116ca08ac69044f387a2163468a8495147a162468c803d031a1ab4a37897b027e2d9417880a1159252c473443d18b1a0f4424a851315dd0f461e8818d00ae10f429f8573027e0c84b9e84f28a7f00f4a37897b09e7254c56494291b4d08ae62c822a87a31624582403d8b120f44343803d15e6144c68c403d807a25ec1e88687007a14fc242849509e60634356813f12a650a4178973d15923c0c7348f0d1b4e0a24645453f807a17044bd853e8b8316342c4934f1ab60a445f7453f89e6015cb9e803d0e9204a435987630b1a06fc0dd875d0b8214fc5ab8cff196e524a2e0c0570d661d8c2c681bf03761d745338afd125e524a29fc03d07a21a1c3a4858d1aa6015c1e886870d661d8c2c681bf18b22dd201ec3d10d0e16342c3803d1a9d13be2668ef2807b121424383d10d0e374c0c6840100ae161c277951f0a6e03844dc95310dc60514ac4803d1fce346a277c48507a21a1c6e985890b0e13b4ba484ef0eea074429f889e8adf003479f43d180ae37542e08487090a15bc3e486ad031a11cc2cd80570976247c79b85310ae20f446498f628f93015c6ea87c88adf06342c58587110615bc69748838b82121402b8dd5031a1ab4ba487c908e654c22e0c0571baa20cc2e093650b1a5d246ad829117e214545404833893614ccbb0859d0b36013478d47c9831a12ec7b345c1831a16342c58d4b0806348a2b7c58b0b0e100c6ab44f380ae4cac190856f09e6015c6ea858d0b1617049b58d228b83015c6ea85890b16161c2428e1f1a5a34bc2b9813e89e7015c9958f650ade16242c584f32a021f242e08d2c89e713cc02b4687831a1ab423984711ee115be2b78057031a10047b283210d4e4cac493800f002200f434386e510661b54393879f211a3dac243845c9067015c2ef8f7b087e372a343c3210d4e22cc4b7966b1de115be02b818d080215bc35684730d0d1f262c685890b164dac6b6468780ae3d94995868709e713cc008892689e70c84353932b28121bbc0ab87c9090a13ca3e4c49b08ba54ec7b546878b1a1624a808d551a9a17062428e1e8adf0c84353932b1baa4d6401e856f1fce4dac706456f921a22cc6ca903a87a31ab40c68033086217020c6c41d031a1ab41e88f230ece06ec0e1875d1e02064479784750ade0a2c3a0888511061f2445380ad283219321e8cf2f031a1ab41e880af11462bfc6d693770d0e121cae94687815e4ddc05489771e26015c41985df0d0e0514311c9950c452bfe220868b1e51228e337858d1e3231c4730862b109e228c3458f290b9a3c04145864a87a3063435683d115fe4de46d64aff9cde11047948aff1e3231c442b4aff8a665d8424d859d0b3610dc4ca894f1e250f460c686ad07a22bfc78c8c7110ae39ba57fc4851e2610dc0838dac87a3128c0c686ad15fe2ebc1e88f0090af1634730884f114621843e487670376070c3ae85d70512215ca0c938c975f15c42cd8057090a121c2988f13192620ce21a8f2887a3163478c8e6110c21fe4638828b1cde00c42eb8213175e0f444194aff8d5a06342c48b0518e21214789843715fd2c162898af2913f35f428a8b04835b15cc0bc81f90359063644f841d1c661ab45e78cd51e4606345fb8b6499ab2f3c44f841d1c661ab42c68d931b6233547198d8d16c936c624a8b67025a2b8266ac5891b62028c66a8b6a9b63162466a8a429b272f3c2c3841d113e38cc3568b6d1b1b062c7804bcf913e107471986ad0b12161c5e78d8d1a6e346c66ac4bf1e3e14ac66a4d8d8b1a16242b98d2515ca12540ae973499ab31c47974bcf883a3c8c44f86ad0b122f3c0fc81ad02f234645fbc4751e5d2f3e44f8e250b1a16240e1875d0b0e34dc69381791b262b9c52288d919d12ebeb8593692a6d13462688f709683177c5e749c1a88e3c4a2b7c5890b0e06443a0856e913f270444f40498b1a162c0b784171b5a0124a0149c18d9e270457fd4431b59270636780570d1639bc11f82351dce3a6c2fd93b6913f1b3c794889f12b328d46d6489f9e5239bc11b956d1d351b3ea238056882b10540b78dc68d5b015c3568dd70d9e511c6f846cf913e37d43568dd700ae16342c384cd0976380c6ff86b90d4a547c2748db11bf6256409f8e0f1fee15cc3674959899a380c25d8dff113e37d43568dd700ae0c8c6f58ddd0482382c2ef85f920b6188244fc6ad1bae015c44f885310ba133425d8e031bfe1a946d88dfb0982383a44fc6ad1bae37440278de12ada3632367c465091a353a255c69f022612aa356c05709aa37c444f95430d9d1076b9780578d5a015c20e9543144a1b3e6ee8e0b0486363220ed4b500ad05be2c6858b02dd015e02b841d0d9e25624d8c05500a6270220ec0570d9e107426b8e32924b024404789b0883b2494b0b841c924b249402b492b851e087a3c2c1a904cd131e6c88e511c7a013c232800281ff03fc3c2441d8d5a015c6f8841d09be375a20ec6ad1c1e37742638dff083a37ec31584650982213c4518afe898f131c02b441d8d5a37b42c485870a5624ac20e8db125ae37949758de7133e0e3c2cd8cd495ff1ab47078057271237b248fc58d0b1234646a6842f090a3cda356c057175e) (q (ReplayFast.packedGroup 6 0xe02000c00109aa000a000c001007a015c02795031e25013e20e803d009e1fd46d6404f883a015c03d8f291cde013c382823f1dcd013e02b868b009d01ee20e8a34800700f402b80030322000c01e807b0346207c01e81a30226015a03dc003007a027c02b85890376045c048808d011e207c0d480b300f602dc29e94471cde249478c8ec11e02218413c88090d522f941e78a1317f62fe42d188bc822f015c0ae8113a88e015c01e804126a2058478f82f106420c8c76c8ee7023600f402081130d3e12ac43b882105aa0cc408b92471d35058607c803c82bb046c01e8041035200345d385ab0d9e3c7c25c8f22823700044e0805680f7015c3529409000200f44d084e91381000e001807b007a010408d816103464d4208dc03d001a046c02080010116008c02e815c82c300f40208161033a4d420b0c03d00ae1a94a04800103c213a40aed617099a3cea03dc03d020a0574ae1807b1b2210f40b080011c6e000c2c6858902de34940eb859d0b3627420b7c0011c6e121471e8e511eee216c2604161800238dc2c6858b1a46121471e8d1708ca39420aec07b1b2210f40ae816102de000471b80570b1a16242c38d271a6e122c0c68e5482df01ec6c8843d02ba058402b8703000238dc001803d0b12162c0b781bf1a5a43046fe8ec4837f01ec6c8843d02ba058402b8703000238dc001858d0b1206fc69281d70b3a27420dfc07b1b2210f40ae8161000238dc02b8589091639540c6806b14850636001852d03ad05be02b858d0b12162c5728ae315c2430424587c903ad05867258d910b16161c71381610dee2b8c573826b15d5057603d8d91087a00340008e3700ae16342c485870bbe17e40ae8e2702c22b945738ae11016122c2498145009d057683c805680f7000471b86890079000e00184bb1c81013e2ef85f90c3901260308019008206740d189be80774dd4b0c89b12851000e01e84bb099a1e147ae4001809200ec0008aa50006013c01d807b0b9e13ca03dc00300f6000402784d502dd01ee0eb804e8007000402b86a5007a0104a04951f0b560034b0b93510646067400185c91b5e01ea001c03d033a00ec000841d08223f9c20a804f0b0e024404787c50a821daca79800308c62f6a03dc11b008214fc011928d2091000601d803d0002057472580491ec6013cb0b84cd1edd0006027815d009200f402b80011c8239ec12084cd1dde36cc7ae4001809e05740008e17007a585c2668e80800300f4027852f10b21fe42e7842f02ba00e4266807b270e09dc10982f11c9e0634000803d2e223dc20aec4d5009f107401d8f2912b2107401d8f29009e3a6c11b8e6e809f376401e4003809e214c42e858d0b12000c2d08448809f13347a5403b837e057401e822b009e070c062803b1b9508ae082803c809f057455d841d02ba3cbc0df804f10b21fe4115827700ae226477c8e892a5a3c320e1c41d1e5e013c429885d007a36740e18f532e323b2c79080410457135472841c3807a015c6e18ff90082134472841bf82ba01247b3415d8c121074024803d02ba070c78f842f037e11bc07f8f5c83870574083803d1c2200ee083805700764964762403b820e4ddc006803d0076015c2ef8411270e56244eb85cb0dc63df20c6c03d1c7a1014722415d831a1824024803d00ae06fc0ae846508de175411581c3082e3d7475384d5047239046d98eee882f012411581c300ae13540b78e451d5a226411c84ee845700f46dd8dc1080a36da0e1c0570bbe08ac024803d03863d1c7ae84d52f5239020e1c03d09aa05bc7a58e45012214fa0b7c18d007a1014b0b84c682bb063402b85df083a012401e858b0b0e3c7c6d6816f10aa214c43c885d124a070c20b853f1c66057428f86f1286514fe020811b293a1c5c061441780ae177c115c0af12c5070e20e8dad083a3a6c11a8e6e837f00f404f87670b1a06ec0e1875d0b0e346c68a8493092a347451e94a70cf9063620e842f086e36b2000c58d0b16175423284c10006213c20b88450001012625d803d00ae12e425f81bf009212aca238f23031a3b62024c87510a212ec02b94471ba23a6c024803d086e37646d641bf807a015c0c8d5031c6506361909516807b00f425d818c807b015c0df822b032216741c8803d031a135472043918a561f04829422b807a06340ebc4d5099a39120dfc18d037e1354356818d08ce00f472881d710ae385a0dfc03d031a135471e4191832206fa0ebc03d031a1ab471e8e510baa0e420c8c057045606442c585870b82355c3b1858d1a9e122c3e486871a36160c6ef85430e4a14fc0eb47c98a5a139c6ef87868ec716342c385c11a9e26e40c8822b00ae1d8c29685831bbe1f243bc95648f93161c68d858b1aae1e1c29fc6e30a7d1d8e343858d0b0e17046a7858b1aae08acab08a3b09211a1e2c385c10b1a353c2c58d57032214ac24297492ac9170635685c1031a11cc34386ad031a119c01e8e3d03163c12343c191007a0634200852b2b4117062c3822b16f6063411585870b810646115858703221a1c5bd4191832200f40c684011c5917062018b6c832300f4356818b03223912279c4d51c9508ae01e81b30b0e06fc11584f287a31a343c3422b807a063420086ad08ce11cc7a98e510a565cda0dfc18d0b12161c1e8403d807a06fc356822b031914fe2888d62837f) (ReplayFast.packedGroup 6 0x340478023017a1e9471084490f0e0e8438495350e4e1cc4796829507024dac215405d8d161e9402c844908c60bc4a5a86f1015e003404f87092a6a595c18f87f506fe4cc402e84930852109c2f3807b048a31f40e8814311c607645d9841f004a24f220fd25d083e426cb2f82c72b42059414394410c2d107eaf784b909560a1c03b87ea828724ac1d18bbd2bde12e42558ac90982059203dd4f3226e03140e3828f07462ef4af784b909562b242608e4680bb01643d284492a6a0dfc99887f50e121b2c71096570f0e003424d842f083e202c2bc84ee80b301840578ea500ba39f43d28059296a4a3403d94f304560dfc49f800d013e365c24d8143084610bc19589a902ee2ec44c6861b0bc910be94687050dfa1b2c223895680f702bc3d2806100ba01640318ea5127e39f494694f3045610bc76287050dfa118cb55807a885f1e940578d9707024a1c157842e89df5dbc70244d1856e597a263c6850f0d118e7b58bfe888f3834ae19503015e1a243d28447001a12ac001865b08c6130425c810b1679130621d844128e112e625c843d0876412a25cd2ed088240b2255cccf2569118ea9a87a5001a18149989385130e0dfc1d795ee88931dd43719056888f1a84352865f2c6d10be372800d15a618648df9239085600647f240bf9f3a3e241438f9080ab0b4c7d94053a6ee0154a148053017d1086afd9640883b060c0f04417a0a243cc23690ea805700acb23441580820f3e08c87172c550cc636386c10e324232136d61111a5048618f839b2825036618f838b063e036435386c70dfa149c090420d9a2e13f456f40d9863e1a9c36386fd02420e0419d82ad002a04fc3cf972f288608347c0828f0042011c13695810e4e111c2fe80d884db0074171827482431e7c106812106760ad40ba80db132e0aac39395e704d904861758121003a25aa16ad31505210a2eba9801a84f3000c37289b6834f177c4ca8620834317fc9dd4075802a52cc35380750b5e1b342f181a127260bb42c8801d034e06d4139845f1b3a356c54590a12445069e03a86cd002a0e2a0d0c17729de01d436680150d4e21b4a5981b516ee0afc15a82a1251a42b492c82ea80eb0054a5986a704f21e840d081a71c861b4c03a94ef05b22c6c0da88cb04de4e2c8508a25003501d600a86a704f2390c03a82ef0f424ecc00a94b3236501d6009801900ea4a320d3c8191eca06ca0d0c2790f4206849548819034e54bca1f831f036a496400d41a7834209e43d088191eca5da4353820d29d20ce400a86d3063e0d440da86e6834309e400a8e43034e06849464279802a1a9c13c86d28437288410d8c0e84f30c7c0da82be8473301408b82b48457108424d420b801a196a0bac29301ee1c62045c2a52b79005600a94ef0e4e022c147808f270e2a7472a801a811700549f58727001a52cc045932b04564232045c0150d8205dc393800d0d8e52cc787808b1caa1de432d84a0811700540bb8f0f0f3e1b24360881929de1c9c00686c7036a05d49df95cd0f6d005600a81b50116006a0bac6fb1326577c81d408b847200543cf86c90116082c8b593b324b24984ac08175144a4a2a11cc015020e075a105c20b0472022c3cf93b3001a1b1c36494b3138609b46ad82790d92270c3cf94470e16453213cc08b0d8e003410582390d92270c1368d5b002a1e7c9d986c1296615143a5840b0e161e1c3bc87192446398c2f8420b84723d943cf93b3001a1b1c36487750efa1b8c3db94e90dca067c0d282cd135a076410587c10c7508e600a81b48117022c6ec801503ad022e00a808b03af06d400d408b83ae00540da80fd270e022c5d941d7802a0a3c04793870035005638286fd0f3e4ecc00686c70d9252cc0eb96bd04721ddc3a586bb04f2510c1c082250516072c16a80bd002a23cc03d42d583664ca47b2835285171c1437e879f121648947ec965f228e12e41458287074241ca13cc2390e0a1d2c36482b504f20af400181b31386539a13cc6c903ee02ec8d694e684730034a598e5504571de424d41d78dfa1e7c9d9800d0d821b1c3648381295e055c8df936b0e3258443c3891706a500060008736838b0004b4c41c38002189a0dfc0010fcd06ee00087e8832300040e2418d8002226a0b7c6c50d9a198a0b0c145103905769d6870b0dfa25e202ac0552851046e4e4822e822f34041c4411391ee06f49ea4057a906350c2b58b6c809f0ebc95d95ef128d000e05786c900ae30fc05786c7001a1b0432d804f00ae3954a7a80032d6a0312001c6c70d82013c37e80570d9202bc006865b0f4a1b7438983a1000618145d9408da28e2a1a001c0030db9015e363800d0d820abc32d804f0dfa3954392871329ea1b24a218381237e4c5402b8fe7011a52cc4ab408d9fe6153c8fa40578d8e1e94057800d0d82196c98a804f0d921bf438982af070246fca218e550e4a3f3ca7a8caf011a015c2498ea5084d015e36486c70f4a0034360804f0dfa196c72a94f50e4a3f3ca2183810e260abc8df9315195e015c046d4b3017a005403dd65f1fb2252c6368f93062602c202bc9411fb1013e9fb87a50d8e02bc00686c10cb61e1c3db804f00ae18ec147808f272e4a3202bc0af10464a32027c7a5001a196c3c386e1009e45840da80af193e006a027c28f011e4e1c946403d84863e92001c2b523ae)))) (q (q (ReplayFast.packedGroup 6 0x3ee2268c2f100be521415484d10bf608bc1a28651263913462fd8209189241fa260d3c503f25d349e381aa8217042c8ad403780725b72014c037006a00a225cc13f0611121e9f7899488ef2c0c27f8b0a88c71e5c3c88d8685030a0477b90f304f64422224ca0d055e285a223c1232afd0b9e17386af05d510ce1a08c04823b0cb4195811d067a0bba218c313062a0c12217c27d2531108ea7e838a817302e4273939a86d30da42114429955218fc55643d989e213b40aa937a869f14b429a909109d9097e642936b13a25844494893523a503fe15f825f0579019ea95955c807b4a941219198805f439401e802f2a864462017d1250852019c7d2802f20aa04143514067869e00bc07f9054805f118c21e84730802019c04f802e869f118c1ec911b089241541a790e5176a06cc52b823521ee5c8c148403da246510c01e43d9a1ca0f6488c912108924154238834f085e19bc3459125224610c47388849114a111c326442f889241541a783d92242446423884632232439421994b1048608d489190f712c6177c18543d9a1ca10bc34585e112c65494af6434fa1ca0a24892402f8036439482a8289005e44641a794b1001a090c11a884d0616448c87b87f90d16177ca17911705223e541ec4463a8863e92224d121296a133488c44478e82445a1ecc2890bae009c11a83d91d1a43dc182910d0bf641ea214c429088e4464239846508de415488e9121080a4a2a223c305081e439401f8fa52a86090c89144298d6610a487284bd223e133c8908189223a11b482a9449085f289401e9122885344647398c4308e6119482a840522390c3e35e8304805b00cc01680391f110916122830f1f1509167dc8e351f3d04f609e824514c50dee5da8a6486d3581c1bd83688847325465f441f82f20782171c74b0e9a1e1a164c641174109e612d82be848b04b40998aa080f701ec25f84d5204d04f6096812f165d01ee7d484bb1f5501de7358f2c80b3016424a807680b3016403d80af0cda03960828d5b150d01ee64d8059820a0164b94848709161df43b780af0eee069c38685f52d2e0ab432981070c1201ec49680af1a3a2b7c47f8ce080f70d548dd8f152342357c19b91db046a5e8c6f984d30b8d01de02c8105015e19b46ad849b00ee02bc3bb876f034e56d4b4b81dd01f60424a59876f0efa02bc86096cf2c66592c41889bc80ef02bc3bb876f034e5a5cb94849b284e04140848653020e182403b807b14ae336489b914b06aa55dc5e38bc5245a357cae992d700220074295813d216901ee057866d2bf101de057866d020a356c057805d97d201dc5ee4059815e0ab48c9403ba44a09f42e24025ae921a94a5740038f4a00943458ed310221a2c00180251e5a540c76986fd0d16000c02c8685055e009401d87a5001a01742499155048a01ec9c08fe709a202f4b6c83812cbe4c2c171950880f7455472a86fd001a003c00c80e509221c2c9b7807a848b540c37e948714e2054202ec059055e02bc24d805d04f24eea02ec68b00763b4ca8180af00fa3f9c3428e5527e2126c3d2800300b2009431984d1016e53cc5d68245244a01740b242798f0253ec75240598d1609e402c80af1b3a24fc01d87a52702126c00d91550186010c0208fe705921a8437e8e5512ae5d24b6894af0a6e5e221d0c64724490b263d287092e2e1b7c757427980b202bc6cb4059815e3674062893f004a1e94a5990c1270209e434094cf24c2016213cc025015e031449f93810f4a52cc164868b00b300ec0578c3f296a3f9cb5d88011b9d00967698025008210240128267064606a409b868b0f4a1c24b8b86df14ed0096012868b055e510c1bf803b0f4a02bc00686851e62016436586fd262a3f9c13c8229001e005c3c08ea52b1253cc4ab427980764c547f387a5001a181c7e794af095e568402e81651946487202cc68b00b252d45c841519fce255a0a1d4752915016698a8025051e0dfc99d40258d161e940578d9d018a24fca21837f05e200ec378809f00b2124ca5981f9296a050c84d94f32182440c12282b5278e5d24ad0810b02b2372473e8025054e17ac20f4143a96a510c01d8fe680b31e94057893f0076126c6cb9155056a030c9ae80e700862e4400680590e12437c76b95ba80b30c7c72a8cd301522a1c91b84cd112d013e372923a809b1a2ca9a4049a0ea598201dc68b0f4a02bc02c804908c600ec0a18041001a1c24a9a80030646366c99181a3033a53ec0268d970936123449e898308ee5b64bbc85ab2d56013a024c00d0dc201220a1c00d28924c54a2385ad0e12012622480491d4903a64d4832a80f74c2c1c0405980b200643d2868b00f60236224870880f752d402c801d0fea02bc6ce9385251a02346fe80130d163b6c157868500321e9437e831f1caa118c0a1868b0fea1e94057849300f603a477f8e7c82871fd4a5a849b1c0a1234bb78e7d17b20544912894b00ba042a046c0af00321fd46ce87a5001a1a2c9c2928d07024a1c13c931b1e5a10aa02cc68b00b101761638243046e3f5c25d8fd280b3003402c83a12db201740a194b50f4a3884224878708c61c240018f2d085610a424980af0fea000c046860317b24984a3783af2576488c3518f348743016402e94b50f4a02bc06284490e124e1434480031e5a10a424984d1274257ba0a1c0af0c92) (ReplayFast.packedGroup 6 0x118e3cd8462805700e40154681803a3aca33ec6ab20dd14a63cf85288833106415f41cd839a1e1a33bc243164519d6b458d08800319cc000466d83da31020c9c557032512763bb849c8cb7177c82f464f86aa40fa324ccbb1e1d18ce81d88b28c5f0034402462789d2424cb694619ae5e1d5a2fac63f0ace1366a55968e882757144a286ed0dd223aa1a5c2a504e61c8c3c341f58aba52da0f9d68d2c450336b7f97048143028457d80cd15ea2b440f98a65292a24420f9c0a115f62b4426c83c914fe104c1d98ac704b62a5430c80cd03ea2bd41a58af7113a4f840f9809b13d5136630c8ad1019a52dc57a4413819a2bd40508afb0aba17d420980cd03ea2b4457a80a115f60d2c57b89eb0c323a2ca27889d078a0f2432b8aa314fe2a5426c929a8c33028457d80cd0aba2bd2209c0a115f6033457a855d082617d656880cd15ea026c44e441381422bec56880cd15ea104c1e283b30e822a8c563889d02ee0e8c16c929a882703344f580a115f62b442098af48b0b02f456681a320dd104e2ae8e8a83d30f4c0f485650c8242043b08c80837322e49a6417f8d661e340bf40cd819a2b7a0bfc60908260002066cad1019a028457d891303720ab454a8585078a0ecc1e58aa3158e29943f28177243202ecba2849515de49fc30c817f11724094438891d15e116161a58af7019a06e41568a950cae2b442c2849515dd1616309872b28be22ec5328841013655d20dccad1019a0d2c0dc807d0d460af4a8c929b09b2150c7dd44d981422bec1d983cb158e2994261c17705b223820dcc0cd13d60d2c57b8ad111ca20dc41588fd15de07c40508afb0f1a1a8c15e861329f22de4073866b2aee06f410a82ab0ec2093c12d9599158d0336adc834b15ee184c0508afb14fe19040668a6507a615ac5688f170cee1d8416440cd819a2b420dbd4c3036e274a066c0a115f629fc1e4834b15ee190406689eb092a2bbc32a84c30b0a5a3caa18107117206e4438848308224b4a261c0a115f60f241a58af70c8219542c2968f292e22e40dc835510e2516c1358af0819b1e9c0fc80a115f629fc1e4834b15ee19043c681f112c222c484b96c510722bbc30487610ca6195c45682c90e8a2a542a285510d66136426180e715e6211c0bc8da32cca4b8a034c069019a53e2209c6d90e11028656f892d082652cc53280a10aa6231457940a18c4e29fc568834b15ee52cc5328e83107e0f1c2fa89eb01424ed22fac62714fe2b441a58af729662994741883d116a17d2209c4130d921082209cad10c4e29fc55183c1082652cc2d0c5a114c9189e31786b306962bdc3138af90c22272c56895312966299478b89c50eca0e5a317c62713962b443ab85450c5e227457a462f8c5e1d5c2a2862713960d2c57b8ad10f3652cc462937114ca2bcc5638ac91506260441b81291056571c195462f8c4e272c1c586328c4f189ca8c862f0c6706d4303ca65027e181a317c62706962bdc56f8613288618bc00a87052e5e299409f8b55227610f47d7462f8c4e5464551834b15ee2b7c309879f04ee2b443cd8e9d0eae20bc393854515e62b1c1d69575107e20dc41e8835105622d440794910e560224aa7862f10c220249d782568c4f2b7c3cf86c91d4251a441787270a8a2bcc563960b06aa0dfc3138ac9296624b2313cad106962bdcaba883f106e20f441a882b116a203ca48872b0886093c5778291020a31fa30ec79323bd168609f85a08c330d2c57b85f5892a2b7c3958aee86970d2c209c92d15bd0d2e05789eb15a207c42098af913962e6441f87d30695104e05789eb15a22b7c2498aef0c321b8c3728af1156a104c2fa4619815e124c57786190d162b444f580d10d4626cc30e8afb2cae2a8a30ec0d103e24e744d987d115f620f4a5983e70786299230cc68b06aa3afc94d434b95be0d2c2498aee8c2f01ac474460796aa00ba2f9d54304e102fe05f85f305120a1480f408f803a023c0cc45f581a201bc1af834b29f21f2c3ad941a8be3121441945eb8c7e31ca2f3c4d5005d17867df902e86df4adca828aa906de2c322edd34f0521173e2b4939884f7436413d924a8b931b1c4d345c184b60a422d5cecd227a135c97845a984c60e92016c02d19423ef4013906c8b47198432e865f274e574a2d0cb55061116460f885868b1b1c3c9fb972f09363f9c13587a71339162e9d8825b22e9162637287888b0f1e44b9c978086731b3419c42a38c7e1e3435b8587118e19d43af82a28b0f1adc3b2876111861be2151d3e50e8906766c58ba480ff11d45324023801a01fc047819d034636f4011864f0546260a2a7c6a12ccd0bde184924f061a0bdc8c2429d850e42fa0ddc1bb102a0a722a1cfd106aa47a42a1868b0bbe258a2a1c23f1fa20d548f48e592026150626990208a7f06cc7c38a648a7b3f448f790008a6b19e49d496928a5f4b741ac451f827e35bc01744ff913a13e2279d4cb09e304fc01744ef827e532c545802e89a31db43ba877d2916268a194c5a90bb508263418c8e822b017cb76814f02ae082419484d109de04543288e2f2eb6544a268c05f21fd0ca6277811500be19442fd822f06920d14a7f83290bf6017c117815709a21dc44b944ef8bbe082402f9485055e258a104c6512886006a08ac6512ada006c02f8e3f022a07640e4820905225b6482044e79d92)) (q (ReplayFast.packedGroup 6 0x45e083972f0b9202ac3b687750dfa045a2e4c105020e0ab4057805d042a075424a970105de025c0558fe706aa2f1453e81ed0eca26f441487a3211107560508bc703aa2f4a277c2ef015e01740fd80ab0b3e3f9c1aa874b178a2f5453e8be117a607b448c409783f6041c08284950ede1ddc02c82a90cd20a9404b964909de3c6c4a780190b3e271cb1b44ef855a1ddc3348665012e1c0414980f729663bec2e4838b09dd1c06083809700b20ab405782a9244a26f4b978fe68df7041c37d4097820e0a9402c82ad092a02aca9c94cf0712025c18e95f923a62fd237dc09707151ba6ba18b410b4d0c5e18b88268dcf175c10946dd9d6243a426b91b48d7315b426c45398a72028232dc309207a2b22310d443162517e683e91f708e647c22fbc1090b3a128a2c4c68b26c1040e081909f087a3e3a081d0a902064c92259c6e72ca50c3e097830e862f1ae4259832685ff461c17f8eb100a20c5c88845318056084a243d6832b9510a60599312883310a4050439d873a0c1418a8f9e873b0c4c18b8fca86af0d5c5968a5b06c22ca21abc39d14c20d5c52e439d86da0d6c59f4383a18641a21a8c76315d90bbeb94868b016909e63bc86dc841b2bb45728587159d0826860813e83b3254427c41a7ab9204b40978b3481c3041485040b581c200340ec82bd020e02d438085df18c618840d393610bf20bbc392820d15665cbc742809b0411083638081a7016a076415e800d01c2177c631862126c20bbc2fc81070df641e413c972f06a214c429684ed020a08321a8d5e312ae5d248e189af0b750bbe2fc81070df61c0483c84870cb61b24af180252a860d64145cb1312ad038638085df0c42069c39380e11e5909e683c95431625038638081a70bbe18842fc86fb18c64e6c0ec82bd020e02d40709079004a09e4147839d064a511ca2b820d066e4a6c589420d95664284106427983b20af429380e1a0f20a2a05ad0790df656a40ec87010bbe510c63189630c42069c9b081dd00365dec1a885f903a2054c0a7827907061b2416c83210e660af405a8f0f008e1624070907924125d84177892f218a2b221c1d0790bbe258c310977b0e02069c2fb87271e590bbe3748497014109e637d90790bbe258c1a8814f02a65deca21801b0e02069cad481d904f217dc1ce8383057909e6a2390792886006c38081a703b2584c9a5801129a6152a0ecc6fb20f2177c13c82ef2886258c00d80ab2ef60d440ec82ab0832097412d87891eca550c02342ef82ea0aa493e4279a0f2510c2ef80ab12c60bbc13c849e85df41e4a2185df0c4217e405581dd12c61c043e485f726560bbca9f86c90026121c9a587e30e8a2aca3f1d07925151f2683c94430bbe18842fc80ab26c21c040d3896318c60a4c07b86fb0f92020c3f187370cb61b243928025019a04fc98282f7005e0c4c61a47e3a0f2510c04185df0c4202ac4b18487094643044b896788f93177c31085f90e0241e4559864f064a1b24a2384870e8b3a1410490c1094519463fb82128423240c10845fb897e563220ec5d724790e0e05a829086f719549e0947e805300a48744347a1520dea176c34706490b6ea7488da8107550c04187010df6400c26685e70976402c804951f0a5a264c0d341038be22c4a060c0c10d160b6a060c0c10eae0e0c2d785cb1cee0cac328868b02060ab41508291008210748194103a90a57642a540c1870616bc08180c1290a005c34582750a95040e2d883830bf6016c3ab874505da3ec400c8e3f02060a423a2ce531cba0abc16d40c1855a1d5c2e580c1083b16740fe40c18ca20a8414883830bf6016c2e580c113420784ad281830e4a108a060c013003a0064a428e3f055a030414843838bf61c9c2d78b8d258a189216dc7450c4903a60748382823b0cac08e82db134210723e2c00d0fc605123ddc13f166e00ba3c9c7a70dc60f641de878688ef11dc4af476b819e26ca23bc47712aa32223b3c0b30ff51d965ea894317891d8e5678eed15891d7e059813e85670eec39382b2847330147ad82388ebb1de4ad24745aeee3a7239bc7111ff91c6600a85cb0f751c4634580150f3e1c2400a8e528e0b04fc4fd802e84f309e4a2a46f98c26243a1e8c4a31b2e0f4225bd32d096d1bde12f859e8447003c00b82230f1118de31b8c068ddb505400d414182823aba374cec31d750ba65a782e88dcf58bc120823f1f351b6608c94648d9f1c74b5b46b78ada240a2e7cb810b9e3592357d0d322e517ae0f280a30bd516fe1bc8611072e0fbc3b288c88b732104a3544f58b6216fc2dc921509e91ab673a932d28f1197646d87270e2619745c646aba86e3522354d7ab1ab51a961c48fb28a5f14bc8e741a3a5421aa2061d46d0d4902ce08281a90d5a02ccbb3838b07121aac5bb40b38d5a02cc00681a90346010406184a30b3e0e2c1c4876d10fe2b3498546ad800606a4a7d84a2816702dc05981a90d5a408cae146ad816653ec00184a28d5700340d18c8502ae26845d345e1ac9a1782354cf99252e411a13ec0750da109ee555827b04fa0a2484746a598ae0ecc6224689ac220caa343c3c30782295a2e4c79f0b9119b61bb866c853b0a74b1d46838e5e36aa313c1d111991276370871084971dac24e41d586ee092a04ccf6b0131074e0e981d4823f047c313408f8022023a2d4c72f0b51) (q (ReplayFast.packedGroup 6 0x11dc49b84f881b7007c4be8937015e576c28181170ada0f2c26c80da816b035404b837f020e550c00f8141016a5b442c193310b9e3f6205ac1410212035404b837f2a8651d4a678107003e126c06e80af03a2052c74984e90b6606242e78fd9016a13d4bd583a90585052eba48603090a528c2bf4141820a050408480972a860354a3a81051e9a0dfc63e8e931fb50506749916a822f007c057863f2f3a036e8668d3e81ab025caa181072e5e0e2c7498abe816b3f6415691d0812f041caa18803003e17cc5bb8089855a015200fc01f012e022494d89cb1d7e007c94d80af01a9022604b80db06b202bc05a8107092a007c31295430dd20224b058ac125a618fc55e40db815e02d400f80d58192189205ac0970112007c24a8107016a3f9c300858d119502d604b8089003e125405a8b01119502d600f8270812f025c0838105003e0224055849501aa110421b80b5252903568068435200a02d6b808fb28157550c08140978112007c04b8495020e02bc05080ab19f233c40388613201a189437480b5200a169c67940ab83da02ac6158d510a0e356406a8817278621c441b94a9173210446b385f30c410356a168217042a42b465640ab83da5e3441e88b50df21cac6134089803e025c0828495020e02bc05580a1184234546708d1d01aa07b406d8277022e5964bba86090c1a2ac441d883f106e09ac2f987db10e24f0c68b947f285a53640a58215047a0224754920120ca058c0c38f5081b7041400f80970156308424a8d150cb2036c0578d1d19c22f4c4de94b314ca3a0c41b93c329b2093cb2c908681b702bc68e8ce1014207b4b2c95a2815702bc05586250156007c04b810700aa34ca055c0ab003e2acc064cebf0dca0bbca7f40ab8f4e007c04b810503f6125408380af015642a48508b6107065d84299849d019208d44cb899b0bf102ae2f9801f812e07ec24a80ab003e036c02c898902820e048df8c8524660e7c848414183f602ac89b80af01b6077400f86e3092a0f6402c8989069e505c83c868881b702ac0fd9137003e1dec06d86e30f4e025c0828495020e02bc4238fe71ec256cc2f8814113a213a40b99261282e5b34b67852903a63c3c76e41419fce56cc8c486e301d64dac1ff8c7d070217f40e8965706463c3c023925d095657bc2c0933d0e6202042ca865a81b702ac00f86e303f644dc3d38097020a125408380af01b6211c7b0814126d6180cba48c7d070217c40e8965706463c3c07b95852cbd0506371839104be15dc1c09657064603dcb2f9585088e06aa06dc0970156007c37181fb226e041424a8107015e182402c81dd13120f6408b834f2ec2505c8628acf15c22ba45498ae50f360354222837a803f02bc24a809701561e9c00f8b9703f6036a07bd45301af05949a1401f83f602ac04b8105092a041c07b8011002e007400f80d70812109c15a81411fce05644e1801700220874148813d26ca098432d415986fe2e541484141815e41e40ee915302820dfc33e40f7812e041424a80af01ee182483c93612a86117409080a10a26045a090cb45214e592a08bc0af02b2028207bc0ab012e041424a810701ee045c3968107092a041404b80ab022e07ec89b80af02425684163807b1052090c050807102b330846708d1d0cae23fa090c323027e0b34a59819f084e3cb481b8fe7244a597c4148ee0822f1e9c075953928ea1c24b258b4522a617845e082f1133a2e242c781d5052208d49b28a0481ef02ac3d38097020a1254b978e93080e1024a9c94750b5e003c17881a108ba041c075861f244a2da42c786be81b703ec7b940ab87160e2404b80ab063a3fea055c09707160e2437d831f1ff5025e08382ad0036025c1c58389092a02ac18f96308157025c1c58389092a5a0437d409781ee025c0fd8107020a12540559137022e036c08d81590e96395206dc107012e07ec06d80ab0f4e368c1de8e55024105661aa811b05de395438a976102361acc2a280af03be05648dd84ab1a4257f467041dfa31226ec7484159850a0a2495884bb257d046eb258b4505122f0208bc1fb2e5e550ca3a8e93020e041406d80ab0f4e025c15680af0812046c007823881ef041c156801b055a566c04b8105020e07ec05782ad01b603dc6028117092a1e9c0908da302b251d44ce81d50236454a0ead475015e3a4cb258fe71d3a26f20acc7a703f6036c04b81170242368c24a8105020e02bc15680f7180a4d9407590352a865d0c31b802d0bb2454c5e08b452c9607844c181df05e20dfc10981590fee254c3e38185296602b419b89bc8243025c06d84950f26211a08dd1370f4e550c203840928ea1c242d78011187209cc0f0942103023a742c040f7822e07ec08380ab01ee046c89b8e930df5046e08380ab022e03dcaa1859b1d261bec94394752aa63a5a07bc10703f6041405582ad015e017410a81d5092a5c0404b812101ee182481a9761066e2f145ea908b14f903de05781fb020a041c156805d042a0754055812106aa1254b808117052603dc2f28fe7178a2f5453e81ed0caa1d941cb89bd10522f7ca468251181a14cc2db811a824344dc3128c031fe9045eb978495012e041c08b81fb015e0ab406d8c0505de02ac09085c90f4e44dc72a94f509de18dc0f0909909d2055c1c0832300f656844de80710a7117261c484a917e9) (ReplayFast.packedGroup 6 0x576c08d8cfd113a20f445a811f0a3616fcb59861d0e762a6a08fc01f1725046e3cc801f2bb62d8c2cc888d116a046c09b851b183a195c4168cfa8237344c30e8c1e822b015c032802d02362d8c016806501d6015c02c811b003e576c3cc82770b32223445a81371da20df454c8d13022a047c56541379522187456d411b86f20ddcb4396d5296d015e032802d00ae046c1bb81371536529452c413780ae046c1bb80eb005a007caed80650cae0284a4a882d289a184c64e411b80ae00b400f95db01d6019408d8657026e05044168cb514ca0454050414195ba146464e41378236015c1aa80eb00ca016413b802d003e041c09b8ac10dca240416c90d516b639742bd8cb8826f007caed8b63023f195c416838d0f321664a26888904764f0c43d8479285a0a6c0de824f0f72557ca3b8cf48237015c1aa802d00ca2c9460f8a9106ca304c08a8c1529c613dc60c4115a67e222c3ef83bf02d605a202bc02d003e019408a850b00ad045603280eb0f3200b400f95db0b32223445a889d022a33bc3cc801f2bb6166444688b5113a045460b8657105a471a08acbc30a322a42075c065005a045428780ea822b0194057802d022a046c08f850f15b1047e05794b706ee44b208dc0af187a046c1bb8d6b14d9046e28c80ea822b02bc6a38b6f15d233ac1bb979c81d702bc5368b0f2f3a2b62032c02d003e041c03280eb1a1a33dc31f8ad719d201c46868b5d19ee15b427140eb80b20ab400f80eb00ca2c2c01695db06ee30b437c8d4281d70194016801f2bb60164075811506ee29ac05083cb0d71045600f95a32566195c30982ad184903ae032802d003e576c02c863f01420ddc68d86f9055a30a205dc63f0141019605780ba80b302bc03280590177007caf88b0680cb0164016801f221e576c08380af17fa019456b8a7319d201c40828f9c80cb1e6c1f6968f107a1d8445a966d017501667008115005a007c05795db00ca07a41e9933f0aca03ac44588ed197a203402c8cf91d8e0a343de8d0680cb007caed80af00ca2d7c3208a6511f2223445a966d16a501961e48065296d04560168a57022a2f445468377113a158c5f64115805a295c99f8893108239d45e38a57267e223445a80af00ba31a431f966d1c3903ae26e933f11161f7c2b2945d0506149205dcd1b17b6350c5dd82c880cb15845324059815e1e0a016c02d100600b40328107020a07dc97e8f0f02f23d2402c8dcd012e007cb529153058e568403d9079002a090c14e938a80cb016401681f7012e02cc19180650eae4ff45df8b8680cb04e400681370eb2007c7fb806506fe055c5bb40658272003409b8759005a041c05982b5064607dc04b838900ca02ec08d95f904960a941f5406581660e24032802d020e0c8c0fb801f2cbe3b7ca3a93f91e9a29e2032c02d003e2adc072405980b2041c059802d063a025c03280f719a657e405dc01f150d019602c80af005a041c05982b5012e0c8c2ec8139001a04dc3ac831d013607dc0c282f101d601943148cd3264e57e40d88649022a515422e8459010214ac6f4406591ba357c8dd8f151fee08d426981150b8d016601681f7012e016483c8105284203ec15a8065015b40f426b8f1480cb41e404b8ed5013607dc08380af27f618a499381e1022a515422c852b21690166082802d03ee0bc404b810701ee50849fd809b012e007c08381b31e1e57e42a28f0b056a5a9c8d482931de23bac21c402d812e041c05d802d1e1e05e402c80650bb603da049cac107662aba044c50f1a7d019600f80a1017600b47878179020e07dc06380971c0e3d24038807a80b300b400f85cb1f5900b608380bb055a025c075806500b200b404d8092805b09dc0c282f1063a0a4492e802d01aa590c08f80ad01121f1c32891a2823f42ac714906a811302b43e387f70dce466c0448fba81ab515c24b409380b2019408380bb04ee061404b80eb2502400484e927b011211cc9414089982202b202cc065012e026c02c927b05de134c9424059815e4d84312805905de019407d80bb03ee0ab404b829113125b7c12592c080cb02ec032829103ee4ff407d801f001a098481281d880cb02bc032936105de016405d82ad04ee06141788097003e03ac04497bf2aaa09d42ec80810b76047c6f44089815e4d840fb82ad0126152a032c089063a0c8c04b81072f7e497400680bb0d6203ec0fb82ad04ee0614178801f01d60504494838928ea15dc7a680652aaa4094040814b01ee187c5cf80d4829712ac2c9918882830c8c04b810724ba02ec35880fb03ee031c1568277030a0bc400f80eb02823fdc4ab84ab1fce46240308b9f010216f20a0d7451f2e11aa044c089020e025c00f8141020e3eca044c1070111019647d822b00c90506b908150822f42844a540dd8a964894aaa882881b7383446e40d59ea2598205ac01f2b85025eb9780972a860354a3a94cf016a108c00f810501ba036c06a8097020e02d4aa19475299e108c00f82b7238e2eec2c191f481b7035404b8107016a0e04aa19475299e108c1aa801f015e045c06d8c850b063a4c2e78d111fb20cecb919721248229a459540db803e252c06d8476822f007c04b80b52a860354a3a94cf0846041406ece93145902d606a80972a8651d41aa801f016a2c5c3a7897d0a8a13fa05ac09706aa007c05a894b12fa))))) (q (q (q (ReplayFast.packedGroup 6 0x26601680ad01560bbc0848105014e007c0838099018615e49fe83b923e9030e04c80a7003e252204cc08b005a0e2c05586fd0e0602b4061854501d64b5c04c974481870d5405586b301160ab4016801f015e030c44e80d501ba320c58396b11af5037644e863f01ba2a5c55383c52cb50376bc681ed1072568c45687612f0d035604582ad014e007c0578d83185a2c2c32b89091a85030e053801f0186343456e851919dd030e05680ab0d66022c1568109020a029c016801f015e03546838ad91a161c6c10c81ef0b32222c4568747018615e49fe40d58c7e1e3406e80e51836035468240e583de034a06ec78d15aa2a4406ac71b0cae4f9c3a140d39b0a1e3a056c0ab05de022c08280a7005a025c08380ad03a203540698d7501ba5c847f382b681bb3ecc1c583810dfa0d4a06ac0d501560bbc0b340d5812e02ac17781072bde02b404582ad020a00b400f852723d20e2c1c08f8106764ce406a81810a9902d609e8308815b02ac177808b055a042407d80a7005a025c08381e1015a5c843138fe7056e47a2056c10901f60784045852701560bbc08280a7005a025c0838fb32cbe0e0419e80d32e7a4d3c07b8b308157037408480fb01160ab405a8627005a0e04b908c85020e025c0558fe7015a55ac1c594cf020a029c00f80af0a4e039415b80d529a103964c895550b750376083802d016a0e2c04583810dca02ac156810901f604140538097015e03940f083531aea0374b2f40e5805a022c08282ad016a0e040558107012e0e2ca3a80a7015e074419e965f074e037606e83b8816b02ac00f957a8157022c156802d015e189405a80ab06aa0d6432786e51cb902ae05a808b005a0ab404b8107015624a41c080e52526040c5eb843d09cd040e04b8107020a040c045802d055a02bc08d811f0e7a081208fc0a7005a007c5568519190d046e04b81071ea90396016808b055a02d40558929070202bc30480a7003e4c746198c672f4631946258c6b18161d041c940ab81c2029c00f8477016a02bc0458625005a0ab40828097020e252c05583810dfe48e46f18b1525a5038600f8956816b02bc04581dd005a02b408480fb020a025c00f81071e8a3ec46ba81e102ae0cf47d3828b0212022c01680ad020a02bc0ee80fb1f6235d47a281e102ae007c4b293dd05ba25f2056c0971daa0414053801f2d49029e01680a70716022c15680a7015a1bf43cf808b016a03843aa87272aaa149a070cd9505c502d60568015005a04fc05380d906aa007c070854501ca02d4184857b2e7a2b22072c1a7113a35ba070c0ad002a00b43cf80970eaa1c9c08288dd15921682053c02d01c2473c04581b5005a007c053851f01ca22742a2811a81cb00b430340e1815a022c0da802d012e03ec08482ef277e04fc36086e50dc60d647b9928a815b02b400f93070f1502d604b8105207902b6045802d036a1c641c5408b8bde007c05695310bde02b4050850f023e02d404585450ead022e2f7808b015a0284057801f1ac25e3441b882b005a31bc5f383c1023e1e7c05a80e11cce041407d8ccd01ca1d3c3928d5d076a093c13d40e58aea357409784fd191a355c6558157028103862f7808b015a0284057801f1ac25e3441f87e1005a31bc5f383c1023e1e7c05a8a65025606544178d5c815b02d408f8757015a038405a80972c4a02d408f802d012e0e041c5879f0dca00148a940ad81c202d404b8105015903860a580b5023e00b404b801f027e1dcc07d8cdd02a2039407091db07022a9c0ab877081cb047c00f8b1b01c9054605a811f005a04fc07d8cdd0ee607dc04b80af085a42a446e869b27f610cc1c0414baaa2022a05ac08b02b2052caa8811f016a0054016813f0116007c0a8414b803e047c05a8015005a04fc045814b02a3069c0a883088297056408f80b5002a022c0a586870ab652da0a5c159003e047c05a8015005a022c04b810702960ddc52d414b802a00341aa813f0f3e5f142b183c707760acc0a587552c1250344cb83312d42569c0ad4159805a007c05081590a1e37e20acc11f016a0054532808b005a007ca9385a102a31a1c86d414b94ea23b452d40a7827e069c017408b823e029c00f8bcd0296054407d802d03ee022a0a8c0af003e342c67b8643005a315456b812f012e44f42018ce8829700b409f801f014e315456b812f163a0c22053c50f0142143c53d811f005a007c053813f03ee03ec045d5f90116589a053c50f014e29ec0578ad90c86047c0168097003e35bcb1380150b55029e53d80af15b2190c08f8097227a0414830903d014e11c4530915716360a020a0ccdd0611022e00a879f1cce022c4c18cdd13860b3472981cd0696534a08fc01f023e0284496850f1a35047e401814b003e00b41c0811f06aa2e8c082809720f205048ed414b82a2041404b814b01ad05460828097020e514c0a5c11f005a0e0400f8141ab1e126a09bc5f11fcd047e0168381023e04dc0828097020e1b940a083411ab6334c8424141815e1aa41a94137821203ec0168381073657e208fc02d0715015e050812d14c900b602b802d0d9202d208dc097020a42a2016c057005a007c057811b151e189208dc0571ca60fe405a4115abd20e22075c097020a468202cc6431399015e02c82ad00ad0196af98d1280af0194016801f015e03ac3cc8057022a) (ReplayFast.packedGroup 6 0x34d420896d08157124c055801f019a257462f40ab803e52cc08d83c50926159c35e95730e2a096405588d8816b013400f94b314961e441aa89e903da0fbc41b93c3107e21c42498a3f147a07e403e868b016a285ca168ea3042a04ec52140b5949628f41aa82af141a02d4473922514860d04153841e809b04ac00f804d0de21e5c6cc816b0926052c4f48a3f03da2e640b98169142d05ce41b93c3003e50b410a8509215a29020a5c01f0f2e124c3788d9902e653e435187970de23664a7c801f214a02942e981f117321a2c15794f911b22b840a58a9282e7124c068851515c105ae00f8a4515ce23640678c2502d30abc8f24167855e2f6a0afcb6d2d26346a0add39d1a29052e41b93c3107e21c4a1694dd047a110c0b292a2823f03740358ae0809b04ac00f804d14920324522404d829604ac08f804d1a81047e08f8493296603240a8cd9902a1047e0f8814b0256056c6cc8d4116e2124c08f81510d0a1f44389883d19920ec41f3415b829601320accae1297629f20a8c01f14923524a0f943d1a51052e37281418dde34ca095c1410b2e41c409589568283165cae186e502820d540264141803e1e7408d855d1139046e08d8a4a82571c4434586e307f254d434283551caa2274392855f0a8e2daa08fcb711a3e0374694411b95da3274035895d1a56124c70240d983d62b3a05aca3d141a191c5254089827e02d2010cae9023e33ac0958d4700420f2413b80d9137a4a0a010cceb0256351c0108c670d7a2ba404484e501b20db41e284fd1a624a14080c2ef04d5008602e812b1a8e03640448ceb15d213940068d1d0ace04040fc81410d661b0c365814b0d9e331c0bb8bb100421edc08d8ca521aa1a04b0182272db24a74a10411b95d2022427281490235052e08f8ae882832ba406c808902821392095cae90112139406c812b0d9205062d384fd1a6104ae675808929662ba406c8c6706da1eea08fc37719d5046ea598d4715d21e9ca798545023503665748d45023e351c04494b316de1d2469c816d0aa62ba409680d90d923a7467587271fda0ec4663408981122ba208fcae9011233ac5748d4515d2347408083550ace03641bf8ca50292046e3d381ed0f220fbc41f883510761f6c860801f1a72291cbdb88d9097e06f4a0540d982362dbc6338ae901b233ac0958d47061e02cc08f412ba966022208fc1ed0d7a0f1408f40d995d233ac633812f02362dbc06c8309016604aa06cc3ad078a331c6a393eb01b201d2095c1ed0d66046c5b7811f811225eca598d391a8e15442c3411b98ce046c1e18cea8237319c09981850971045e00f84a2820f079c4da86ad079611b4a61410196de07b43c887352dae0fb441f801f148e1adc68e40ef803e127a076d291065902161a88a6280ff01fc749830880ff5cbc26b91a680b7016c2398033013e02fc04280ed1fc62adc9c2807e81db11cc01984010c5a57bc280408588e6027c05f821517d20a4412782a11856007c52680cf0532205c3e980f503d6028203fc68d0d0a1004726850123d218ac31690171fc622049a782a117124e6a02dc473004e173421f8e5f117e211442487af114a090c8bb97230542467473c847f26ca467c2288ba8804f510c80e81072592009c95784730097007c3514027804e511c9658045144a0404940965f081616b426784bd00b63db496192bd1fee4d42013c107144a4074013809f25923c24184807f257205941fa80850c56468c14e82012e5e4b2c18c88910b1e3c9ca3987ef0fee03bc076884f00961f1c227844d2a6e05b432a8191037101fe03f8309031212fc95e407f8612041c04f92c900fe4b0a083c1072161043605997a6820f0404940801f020e4abc08683090166207cba8410d820e4abca8184d72595041e083810989aa0c22083c1012502041605982668203041c0808309020a4abc96484732162059423792c3080a132495e410782020c240af80a080ff063c0d9807e820b289492b4101a4c60d54080410382660c2207ec2a10579014e07e8052820355b48fe40238082008a07dd1cf06b24fdc4cb40eb85220ad2072c8e91a3d012e025810d0f59038639e869481bb028c3b440d58f460ce43ab40c387ba06ea056c2af178902ae06780d11845029e1b094f081370bdc179802f06260bf48c14097803a00440cc825d057d022e519837713d1018e00f82bc80c3510c03086dd21f60264121808b00c6025c04d935b05424cea04dd16f012f026c0538343012e0aa400f9520814f026c8a9935b2dda0aa400c80971e823f12031d3310dba0264121808b00c645bc04dc7070715018e302805b2e4608b40318ed726624f24657809922a63b543c3824b22de0bfc2d580cd02020ab4833819c81333ac4b44902e812f454c76a899f0f0e14b487e408b9d6231da030c2150dba08d475894432d124842016c2331fbd007e08480fb015a01840bc81e1011600b404c838102ae0ab431380ab05de041404b801f020e489430f809b01ee11cc23a920b026e255a04dc10901f602b4030817903c20264016838102ae007c4a54099815a02ac177808b055a041404b801f020e026c02a84b31296430caff824316c1018604c808b055a018405582ef020e0152030c09901560bbc04b810701c23f9c045972101560414053802d012e007c796842b084a0184242852f022d)) (q (ReplayFast.packedGroup 6 0x124c9f8803b045247443c08d8924e9039605f88072301001e4839456800347a480f80271f761744b2f91ff003e19bc305861101fa3cd47f180e501d20a4c154811d049a0494000811f2746001c80b83f107e6404c70a90148003407c33986710ba236940c687151caa408474e8691000225fc0034125803e1f2c41b80f12aea286a08fc6990d2e3fc40929018823b47a401391ff2cbe3eec2e8866f0c26407c33886730c1618440748293003e03f40728f911fc63cd408e837f266240541f980070286047c34c8ff0800f18b410088950fda1fbc40480070dcd047e013901f0ce619c46d281431fe21a7c34e811f2032063416592eb106e55d4659414386fe3f8c18e831f0612408426f84c50d26404c80b9019052e050ca9f411f86fe009c80f86730ce2369434e818d106e55d464c411d8526007c80f866f01fa03947c88fe31b4a0e24197833b1fe2047408f869d0d32063208fd3a3202e04341848035021e363c109411d803e1f2c41b80f12aea28e2074c01f01fa152c15c40e5813e3f8c1018293118102d642f8ff0815f003439186c707f6245c333849a809f1e9400d953527ee0abc02740ad85c6422446e40ab8d1602bc05580b5238a1a1405a828f01ca02ac2ce8493000602b40578ea527021e8415792050ae24f1ca5a8dfd04ee1cd4337811f05e2508c0a0928d01d24db418f840d244a1714b2f862d15920124015841c81d31c9c3a5811d01d105060d082290e9645ba08fc38b2519039605680af1d4a02b4055857b01ca02d405787a1051e000c24d9381001a1c9441783d10d9a4a34188838881cb1e8400180af2702039408f8725296a0f4494683870dde415c7f3411f8006047c0a0836b2c4d050612683792c4d047e05a80af00060abc0558545013e047c1269627113a1e5c10d411f815e027c05680e5000602d40558545055e589c44e811f164e280c5c5806f2dcd047e44e979707860f9c41f87e1276a065c0b68a5281cb02b40578ea5270202d4157803b000608a435240b5ab6e02b60018d80815702ac056819b03ad02b60578ea501564e0494640ab8eae02bc34580ab018a36e415780ad0d9a0c7c98a80b50926039401d92331fcd03960018388816b1d5c05680af015637f495487250f4224ec18f82f10d16031414782af04ee36e4752800305b64eb44a082d7279a08a491040ad80060e2a055c757015e58f405580b32ed201d4a59800325521c943d086a129d20e241a99385293d02ae3ab92a90e4e0b6c23080af00ea000c00682b500fb0e2c1c493ed1df5013628e824c80771a2c00f804d015601f42498ce314662b3c03580d101b203d43e593c3015a03943e687df10d633843d48685023e02d4677803b178a0abc60b8ea329b2339c12790b3196624548608b52807700ec3238fc8816b2b3ca5980b4807708dc912803b26ca059208fcce11fba50b460b82af178a191c05f8e5b19dd039610a942d182e0abc5e282a11e6902b600f804d146602ac2498ce301a20364567806b01ea1f2c9e187cf0ffa01f4072896518961a2c7d98215285a091c60b820f0159039600f804d146602ac2498ce301a20364567806b01ea1f343ef87cb10f621ac670807d01ca52cc677811f178a04ac67385551d463a7c60b84c3196504ae0fc81790ae604ac86481ae823f191c052811e825706c40d797090e2e459a08fd00f1f3a000c6cc40e5946633845a980b519de0fa448a8ce7120232ca05acb53025a064c3a48ce681570134567850f19d1013600f812b009a0d5405581e3016a29145738b6d00d6057c3e8883d07ce0fbc1e1879506fe319205ac01f0156078c0268355092602d4072814b023e1f4441e83e717320adc1bf8150823f007c08f898b273a2d9a08fc11f2d25039605a8493003e02ac0f1804d06aa0394372837f0282059c1f3883f0fa6056c08f86a282b75a4c0ad41678cba3fca0a0c01f03c6262c5b38b2f273a1f4441e83e70cba2d1a072c0b5092602ac0268355003e03945b8898b150903960268355092602d407287490282155c5728d250c2e34ea072c01f0d46039468a4141809a0e2c05a801f0156078c1aa814104220ec46648515158905063d494a110de071c12f8d32816b124c00f80ab03c601341aa8a01147a28fc05a814114921e5c5cc883f10e21d2452190cf1d4611220a0c9e906aa1b941bf8a1d07860f9c41f87e10d0a108c3898725145e290c2ab9082816b28f44f48a010f52292c73a856d107e041c3f08a43016a1b941bf8a1d210628bc342939a816b27a428a8a48815704ac0558d1b025602ac00f8a4515ce01ac167804d06aa05041c58c650e22350c4d980b52a15050609580ab003e2914573806b059e01341aa837f1a822e64bd680b5907e033c3e98c2501e202940b340ab809a0d5400f87a9092652cc0fc80b5029602ac0a88797023605a4a7c90a529ca027c2e9897b05221a1415786b502823da459c81ab29be3a4c78a4169816a07c40268355092652cc0558151173220fc3e9883b0fb607e43d481c101a22b84bdb806b0a1204a40788d23013e097c0d940ab809a0d5424994b3016a052c372837f0155052e00f86a302773454a1e8d208157000c0f894b301562bb455083c50d7a159c4bd820c815707c4a59849301561d6c3c88d2b18d601ac068812f273a1f3c3e587db10d6058c27e8483028e) (q (ReplayFast.packedGroup 6 0x1e3437182c90d6600943a1848b091a23543c386a11e9e22d49b58c7d1242074454895a12656238482c82908593510c2d5964b25a6122c7ff42b7828e430456a81f9014252cc56e863f0f1a219443388d511725ba449086b30d6a2a4456d89351209051e0508acf056e1e8c56780a1056e051c30c80a101d229840518569080642ec97495970a2244e476a8adb0d9235ba15bca6103c60adc56e4147959e051c0e2c51115b5051e2ce8a610ae22b540b680a101d2028c0f186e30ef60b0c37180e909da5b4449a8147038a2a42161c5f1091612341718f4f22a6410409042b781d218fc58c429983f60aca10dc22500c5042610d82c306da0d6c084427980fe466a10cc6e303cd077e3cf875482bb0aac031415793960d1a081caed01f301ac0c840918eae1d243d187550e4603e422f8011081e21bc9d694b31fe642bc04840f98eae5cbca598103012203e446e409190de52cc0488088820721bca59815714ca3174048810282af21bca598ff3257502465328c5d076e330a006c5710f46055c006809102b9003601b80ab001a055c3a586c70d8239540c1c1df01dd055ea5994b525d24c4c2b887a32b4a0a548a9400da96652d497493130ae200342d384b122a500363a594b31b7252d40f787a301561274618815701de1b04363800d04f218ccad68fe682af52cc10f80ab011203bc7f9800d0d05050615b808881ab0aa4031407d8d9200de6998037296656c414c40378532055c3d181ef063e1b24191807d0e96170c0a0802b9a023a5a014c037005600a203ec29902ae1e8c49580ab01aa1d542db831f0d9201f403141578532087c16492e9063e1b2436286cd0156018c16784a902ae0734153822513420864a158183059616d2167c2990d920e22165c45301c90b2614c831f05910a6614c82c900ea4ba435382eb043e0a3caaf926126d50b2639383a527d624aa14cc0ab0532018a03dc07b058e090c11a921c85330e0416492e92b02055c1c28c7d1eb20a62164c01500ea0e1207ec16518f6412a006c00d0eb9007e00f80fc80fb003403e411b803e046a086c01f0219025e00f80968117007c04540d5801a0352161c01f12cd09e60068278857f007cba842bd801a18c215cc01f2dc9033600f80cc8567007c38242ad803e1cda14ec00d1df50a6e00f86ec81ff007c07f4299801a0cc203ac01f00e90a5e00696d8851b007c172428b803e123a0b7c00d02dd078e00f81e2850b003494e4281803e35e204ac00d012909f600f898a84f7007c5d94273801a4c2a138c00d0a2d09ae0068c2e84b3007c51b4257803e25c204ec00d0139091e006834c847b007c518423b801a23ba11cc00d243d08ce00f83fc8463007cbd3422d803e507a115c01f13fd089e006933c843b00347e0421b803e286210cc01f1e49085e0068fcc842700344714211803e5272107c01f2f2d083600f8296840b003431e4203801a1eda100c00d0ef107f6006861a83f7007cb0741f7803e28aa0f7c01f1d49079e006958883bf003433141d7801a1aea0eac00d0c89073600f81fc8383007c4fa41bb803e289a0dcc01f143506d600f8a1c8367007c4f041b1803e27720d7c01f141506ae00f8a148353007c50441a7803e28ba0d0c01f13c9067e00f8a06833b007c508419b803e27b20cbc01f13f1064e00f8a328323007c525418f803e27a20c3c01f1419060600f8a3c82e7007c522416b803e29420b4c01f149d057e00f8a2282b7007c4ef4151803e287a0a5c01f13e5050e00f89ee824b007c4f1411f803e27da08ec01f14a9042600f8a288203007c4ed40e9803e279a072c01f0941031600f8a0e8183007c4f840b58002009c121807e80b73874b9f89308073258c17780c0805b13ec1f08b1080473ecc1778023202200b47e54023a3f2121a004c1010b4d000600090131d265cbc184811d204100060008f9101ca597c80f805b01ca597c0008f91003e19bc00480fd1fc5000601190131f7603948f4800105e2540c05a4023a03e008c1478fe30c5a09dc07280271f7603a401c843b023e405c062901b08de042208fc027087600e43168465021314043378ab0818b007cbd4810880473eec074801f023e0bc40628125003e24fc062811f05e2407c074804103521d9c0118dc32036400479a901708d20dd2092c30906320c04810827d1fe1047e0728000823b3eec0728319000103a607480e5001a3eecb2f800105e21d7c1848319060240847f887030dfa1a9c19d83f704621b5205ad02106320c0c18480b3008202d2074c11d1f75039607480e4823b150c80040e985de1502072d543202500d600f82be8013007c337809f049e0a4415f4001803e3eec8f4965f203e000407280e905260a847f188c11f2204740048035020a0c22004d01f11823e4431680270ba2084c3f787f726ae1ebc3eb8257117a00240058081202e5d440868e15030a0c2480a8d71026a17a46da411da03e23047c8901300724fcc217901708de043480d83090992101480c40e9a03e03940138fbb0ba2007c5c480e91f224e3c3f988a51752405c08e868d0d0a1e1c15a8007800e0a4208ec0fd040503a600f82bd195e35c45c4901f01ca1a3434280030f0e03a408e8caf1712047c00b88a1045224a45bb411f80860034ac48b76823b404c93a846f08ca406c8ee901681d332bc6b8901f003e) (ReplayFast.packedGroup 6 0x222001d4b500064a341c4803b1fce02acaf780fb0926570a07dc38b0712126c07d87a9063a0b6413f81f92e9a5d9c12f90b681f7474c8ea40498092059412182371faa11947e940ed8002090c01340ddae02573c155407783161f5c3e3965d02690156a218033a01e3ee4019900300aa03ec02a86b3004603b41508033200604a406e900b081e003c00893bb045216dc03b961304e90376094812301ba3e3a076c1230522006a02ac1231f1e00c4acf85d70066400c8088055005e091444887ef0fee1fcc42787c7114a03b4806813102663f844608f3d0526402c65790050bd20aec80481891cfe401a099d59f01da04c402a802f2022048c7c785d705420004455873d0316401c3e183d480ab00cc80190112a3a048c0988033200612f400d900912ea015418b41238066400ca24801b201a04c4000812320221c3c3798315049a0cb420a8326824700cca81900281f7511c01740ed8066550c80140dd8a8a11d429f408388da4bfa019d00f0066133480540338066134c808403388021acc04180330045020e3c285e7200500ce019866f003e019e148803480672d847c782b120063ee40338fe100661754b91800101ba1934325844b0e6a16948088083201a3ba42be94b10de245f206ed0031152212c5898e7080cf00cc2ea8067085e0614178813309e1036e4e4828481af2c8400040cf84864832061c5231fde3c1c0f040af8f363a62048c0150e1d01b609180d6809b0134625809118ae184c54f81b9189601b404880390a32315462680af0122315c0dc803918b618fc3d3853521822cb2048c0c30122312a061c1b9153e07ac3d48c4b00da124c342868b189e3134283939d18a21f2c3e6887b0fbe013401c884700121b8c62d86a11caa030c59680a326be15b4a8a87311875030e3d490c12d9e1b52026ca9f009a312a057cc4d18ae316c0dc8a9f015e30240678869124102be6268c5718b618fc06180af189a315c62d863f006a036c9a7809f03722a7c625806d189a510c3098d5f2a864f8a06dcc5728aa030c04f8974818706e454f81eb0d1e312a057cc4d0372315c6298c4f28b221ac45780af1ebe316a057c1b918a6315c6268c4f28b221ac44481cf18aa21cc3ea94b301ba2cb2048cc550a322a7a044ccc104e501ee00a879f22a63abc6cf8dbf02fa526408b4039802a1d5c74e87230e4201ec77295a51ca61e7c4178089055a51d41358063006a00e404b8091265e03bc05780a90bee012c1618490815f022403d9443002a3a743ab8ee5055a1c84391826b00c65694a3a80350072025c048828f000202a46af8ac8814b012c0004091a8aa03ba044c07b002a022415680ec811301ec00a837f1d3a3b943908cdf269651d203dc0151d3a1c8c3908727055a04fcbbb947504d6550c01a838100725b6c052401585de0534048944301121b1c364879f002a02bc9fb859f0392075c3ba8407006a018c1c0822506a659f403d40af8112077a056cb5514c9005600a809101c90056044879f0eaa02443638727015a02bc98a803529ce1b1c98a897528861b2400a965f059e2d2a057c011081d02b6392814d0122022400a879f039a018c49a891a81231b1c2038091002a02243cf87550e4a2504a7480ab0d92030c044879f0eaa1c9c04886c10d8e082c3e280ab28860054af78fe7159202bc06d40918d821b1c10587c50156510c04486c9002a1e7c249886f29d202440568ac92bdd030e0b390af2371022636086c70f3e1d2c061808904161f144cb87871caa1b8407d940f23f903ee027965e81131d2c0778201028a5cbc06186c9002a0224a2195ee81871b0436380c30416060a061c74b0f3e1e1c37180fb0d8e1b244cb82630186395400a816d06ae30dc0df83c7281a29d20dfc4fd153d05b610f826f09e503ee061874b0f3e1e1c37186c9002a2ccc07d84f7169503ee364874b0f3e1e1c37180c3002a2ccc0a686c7028a39542b88ac92d7a03ec945802f056613f498a84bf14b6028c851414d8d92005409f40c38d8e1d2c3cf87870dc61b2400a80c30d0e0eb41e18263169213f416540c38e961e7c3c386e31caa265c36386c9002a030c1318b590a3e0d5c1db84fd1585030e363874b0f3e1e1c10186e31caa265c36086c9002a0eec447824f0c7209a4b9d80c3079a0d5c28f40c394ae2e6c1ed81af051a2edc5e48bcb019e05340b681bf018621f42534263932e1e1c1ef826304050b3e36480150a163fca165c3ad0786297a164c07f2a95079670c8278820f155c08340dd83ca0372162c0bd0d6103660f880d8810741e404142b9a886413a15bc2771dbd0a0e14796e080cf0a0c033403f807e40c2123c95b048d07161628e48814b276476a40258d1a131a00cc025038a211c050972f0806510c00c94fb14c215a4052902880330714423972f0dc61e9c050840328863f9c2ce8137040e006463e81d1139e1d2c56e81230f0a000cad081478c7e2b62091c4411abd006637189d124c2584400e80190246263c71089cf091a573c15c82e327de1cbc07797012d9e3cb4157943505c1029603780e8804b1a2c56c80ef159e00943d381c4804b02840a394b315ba18fc56790c1004a1ec4aa1877b080e102456d85b10026183c25a9308804b2b3c0e280a101d22b3c0a394b315ba18fc15b847d014a29ec04f90c115aa1c6c0fc94f30ace)))) (q (q (ReplayFast.packedGroup 6 0x4da03dc03701220034068859d0f4601ec01c8d3302ae40f403a85f11b2a122472981da82af00dc2b884070f6210242d785b10022004c22f84b5228a4174236915080f700dc06885710b3a1e8c0508421002a0af44238251051601ec51287b11f56453c27e84411a2d02460488157005e25340ab802f006e02442a294b30322093414c93bd02ce06643cd83c313fa5b0a0ccc3730a262b6a0c8c157005e02440cc972f06e656740b34157812252cc0b48511027900de0318749006e1e8ca5987570eaa1c8c0c886cd053a055c0cf92e904ce0c94a1f8225048d067e00181578eae1e8c4378037006a00e4a59934f051e5cbc46e81571592272c3a988f082af23740ab4191833e4d3c3ab80390f461d5439086d30bc600dc01a94b3051e23740c8419f8eae00e43d187550e421b4c2f194e9006e00d4a5982911f9e473c9368606806f1d5c01a8039033e00dc148419f8f461d5ca74803905420e2c18f859f06360e220b4cd7304990316a598190815f0284532812d12da2b2428a80c502d2335c057419d88064ab20ccc02f0dea0c120c8c94d0c0d06263a0873f0571061e13b803482db065c3208114825f03e430a816c81f32bb464e818719de03e40c8802103120dfc635812f0cd906260c8802119de2394081883b0fb632a40a481892f6d062e4988000831304a47008d430f4e064401088e5107e20d417c8d21013e028c5b981f9218253eca108d3d0a8a17ec66541878a2a352207cc0f900a9019e2ef86228007000c033407b800601ea06ac00301a9060e001821a803f000c00f40218006008204bc003012d05f6001841882db000c355405d800601720b3c00306dd057e001846282bb000c59b415980064b920a6c0030f5503fe00180fe828f000c6874145800607ca09fc0032af104ee0018f84826b000c0ee413380065752091c00316f9046e0018cb0822f000c5a641158006070207dc00319b503be0018b0c81d7000c0af40e580062aa206fc0031aed03760018ad881b7000c5c740c58006359a061c003161d02fe0018d8680eb000c6ca8075014a15c43e0934f02b901d6001874d0e9617fc05f829d1b2a1a841718e2b283a005406280752966039422b80db064a01f406140dbaeba069406d40c58e9a1d2c2ff80bf053a034422b8d950d420b8c715941d018a0a440f7821100fa0bb411740d1800603ba062c74d0e9617fc6ca86a1017e0b8c715941d043e356c00a959a817f000c05f8116806b000c01a40c38522484a05fc01512f23654171874d0e9617fc2ce80c30692485205cc60f0545018e00180628157072c15f40a58006045a028c1d70c7650aa027c003028e2b7201dc1cd1309007617d8050802f489439e8007a2e62e143574003802e1a2c3d28ed300060074003944301ee5cbc38486df2e2e102400780131dae501463a4017a886570c01d80170d16000cacd8d33190a0ada01dc68b092600740038003127203da00bcd332b861ea4769838928860abc00b868b07c632146b493850e92430426d401d807654c401d801d0142486c00b8ed312da00ec025868b06aa0abc76d892d1a4206043b58c208077012c05080170d163b4c1aa8493084225b476d85130276060200ec04b0006510c05f40179da60e041c587a50d164a1c00a801d002e19842a7401d9da61a2c1c09443000e000c01d806d0a26028200bc0171da60e2c3d28381000e00746428d690d0a02e200eced307161e943458381250e005479680a52886013c249842500390296769838107161e94345922a809f1a2c003800301ee252a00bced307020ad41c587a50d164a1c00182911f0209d40088ed307161e943458381250e0054a2180070006103c07b83b90149001e345800728863ecca21800700360abc00b9443000e013c24982d316ed001e06280070dc6005c24981d8800f031405582af0f4a005c32f8003000e1e1a055c0c501a2005c34584850f4a124c1aa9443023603745ed8bd32d4e15842709657015503767f384e12451034608d8017092612140688bf30701034600b865f018a1e9400182af0702001c4cb40c5802e12142498114804b01c4074401d9fce00ea00bc00326ca0a4407583550236110c00b8da1014203145f180d117a626ac3e5886b09021d6ca7c896c802f03ac1aa80250236110c00b8187033a00740cf94dd0efe21cc0d4884106fe06bc0d58c970361005e08d80dd002e2f5206ec2b5003b510c07593650cc2007422e85b70b5e18d406e8999080e3f9a00ec66128864d94008801d03321a2cb8084091fcd005e24d87a926ca046c221803b17721dfc5ce80df01f65abc22d80171d2d03ee5e280d1000612643a48be10f2223640ac40df89364d94345866128860094001827b1d72037c30f87c101c608cc14281ac81d7510c0754025804a3b4a075c0fb003500969b2812301d6198475c8635004a1db433f838a81d74d9400180ea824703ec2d193650236000c15a944307160e043d286e50cea265c8598f6b21125d8439481fd075e00046d080b5215d03ee9b280fa8237000c6ad811b26ca510c13b93fb269e1cc424996a11d2a1a2c47a80250246045472a86e3258a04cca6883a1015504cea21850505124892091d4431f65046ea21827700061a2c47a861e81f70a44001d4430d16000a015c02b055502ae6778d430f3a046a044c0b310be) (q (ReplayFast.packedGroup 6 0x83c2af80570142016401c8611023d015e0078101029600dc0d8811503d2065a01bc11500ae065c01b815b001e040407483cb01763af202bc03702b6003c0808115000a052c10780a10ac64f8444688b50072187408f4037814200dc0cb8e39034203a40078101000a083c0a58563022a4f842dc889280a303a40f184d8806f028471c81a1001e04041df811501d2078c2fa400f806e00e40cb800f00bd00de00780750295003e0028197001e013407483c500a200dc03386bd00ae03042a8957306aa1efc08440578ae600140cb800f29f601b2028c005032e1c7402b400f801e052c028819700f700e403ac50d023d0146050800f0296158408a863f01d2014444588ad0756015e01b81a0801f00d40508115000a065c31f80750f4e019c2b3800f006e1b8c0d090c10e3a31e406088d7119e015c0b88835105612941cc880f18fa3b8c1278443042604e404e4075823e14440c7406d823e003c08a804d03f6063c05c80a080cf050c01b81a1001e07e408a80a10ace31e446b883511be03042b98179031e59940ce4037806a003c07480671c7203042a88037296e052a01bc17727621c5400c804d0d7a00dcab94067801e04540ad865700be028403393e90181019e0bb8bb10ae60a0caaf405f801e03a40fa814a801f019c007814b0aba017c07483b303420f240d880a10296096408a882d0ca6195c0ad825b12ea0aaa033c00f0296157412c80e9079206c41e2804d022a02f4050863f105a554406989230cae0d54359819b0dae056c1968acd28a9017e0a580e9076606841e481b1078a045403380bd014218fc491805f0476066a033c0cb04b2052c07483b303420f1402683d7022a1e343da815b0cae1664a27889d11121ce41aa93c3031a0a7c10a833521aa0492007c0e9076606841e481b1078a013408a81f9014218fc00c815b001e019ca10897b018e04e4060823b1e3a066a033c0a102ee2ec408a80bd00be08ec04a819b1e3a13ac060405f817a013436b817a801f04541e2804d079206c41d981a10032056c32b80a10c7e07e41eb878d1322003c05e80b7042607540a187dd024a1b6c060871b0385003e0fc83b30342264408a8657079206c4050863f078a01341eb878d12f6030438d805f02aa054c0a1800f0249017e0fc9421050a0984148401983f205dc47093b104b60b7c3bb806713220aac02f801880cf038c14b87b480af04543c681b701d1014608a814b04b223e2026c04d00a2008428980e480a30144052800503e2015c126813b0a924acc0ac851d02f9015e02880a5000a019c472883d116a033417c80750146015c0368b3a80af0294002805702fa144c0ac4057814a07e4033805707020144472883d116a1e9cb368aa10dee13f463040758142144c62e406d80a2210c31f966d165d019e1aa80a501920d6202bc0cd00a90146052804d036603acbba883d116a00140dd81510c7e59b40da403fa7ee0bbcbbb403786aa388c12d83590eea1a041118019852e0a42008c4732961003e36d81c2801b4caca6781fe800b00dc00780050f4615c400680392d81003e3d18037000a485ca59829b0072254c3c28e932e5258fc00780d100ea1d2c0b7829101fe018c138935c801f00dc0028e930f4615c400694b3103e1e149b88e5325822b243858120801b505ca8f87210ea10016a5987a3006e00140068011003215c4136803f00fa01d4b97800e807f0c7ca0381d10d9a0054b97803f0b5208e4443403fab420b1c02b80a1061214541438bea80330064002800d002200dc03e907900ea00fca2180f6807f5cbc008400fa07a003cad04019806e52cc00880150ae215140574011806e004400680050b3a1e8ca59832b26e2569400c92e905020cf44d44019801a1e8c3a8872326e200141958039006e15c42ce94b3006a0a441c49335265e0cf40f04011800a00dc2b88010802758449bf89a51afe12ba008c68922a50036002832d000a1b34203800c801f431c85c400d801a001436286cd006e1d2c03a80150f4652cc068862302de0b8c02b8d330dde1bac2b78051001e24ac850400fa96600dc02b854502360d8c65381f7047a04b42018019040e1e6c5a1860f02260da43418b1e801b00dc1778309005e01d400a800d001e2894a818933082d003e00a802f006e0c2400682ef00ea40f408582412b0d003600294b314ca25b456483c706ce104c4094005806e1e8c0068005002a1d2c03340058026003c008802f006e0034aa187a322a61c34002803f207a253201fc0370ae252cc974937109621efc1ae40138022003c01b800d2a8615c42ce87a329661dd43be816122a636fc7a782950b4e1f04974903d0189004601b800d2a8615c43d1907922a600443be8f411b7d004601b8571001a550c83c91530b3a1e8caa187512b4a1c8412581d321fa1234848400fa96605740068609006e15c42ce87a301a2003c49a85dd0cae00441aa81e32aee35ba008d4b302ba00dc068859d0ae21e8c00789350bba195cb08828b001a18249bf815d03c635bc01c835d2aed003e0069543007225a48a9400d806e15c43d194b30122003403d80ad027a01b451284070f621024b9785af0b62003c008801308be12d4043803f01f9021e09e815d082202340b4860f010e4c22036d4b300f604f401b80ad0122003409b813d288601b209bc0372886) (ReplayFast.packedGroup 6 0x6cb42803d20f2090c889402f81360e22011d443096600bc0118032807f08fc01f4077a8860904121803280bb0174115866d125d00c6a21806f00020bc4378861f244a00c49c787f70fe622940518323010e144c03b40a3a8864894003801706524f7a04ec581000a15ea028c4d51f25013ea218001060e00ca01fc2fb24a500f600d944300020c4c17d8fa2803b006c18a801c8037006c353803d007d006e01e801b0db2006caa1803d009a10c4065403f8036599c00a94ea807b013c18f831d007a00d4031801b2a8600fc732947500a2388c042ce772629014618f954328ea018c15382a9279200d4147820d26ba126c3d381ef005500fea21803e809f00f400d80352a06510c00d95431f66010c1e78050807b00d4a21803d063a0c7c00d954300da00fe00384d7010d00f6031801b2a86510c4ba8fb2805f510c120823f1fd623048254023a88612cc12192a3118248c200dc01b005e008c01e802f006a018c00d8975054e0bbc02881190b0a4c4a011c01b005e01341778023007e0cfc3d98002807f510c218830906325eca011d4430a7a0c54011403d87ee5b1a00dc01b005e0bbc18e8060803700f40319443003600bc177832d2e5207148a5803f05d2388c05189532dd900f616c80632886006c006802f05de0cb416097290072452c37280c90446013c01e806f010a143c05f404f82320274027841a807b00045c18032805f00d401e80b5005d032ea2180ec816b0134031944307020cecb2f83131f42021c08c8f6508521702043d443016900f6017831d063e0182017d4430036018c065802f023200f47b2825b0522021c989403d809a0034a21836b006647a418a803c8197032c19080912886179c26a8241047e3eba065c32d00c6510cb318131082a0a42063c0c7046a033a063d4432d9102d605a824316a10316a21902d046a483a02fd44323f500bea21804d00be00bc18991e88123510c048405f860e017a00cc01900c5030616c833303a20e8a027c04f068a025414240bfa8862b9c0b9806b06ee00ca05ec4b711bd02ee35e8590814f0d84053882511c902e61d98e8a816b43c488082351f5d02be1528062815b096c03140a380c6162c01a409d8e2e25d204dc21704e5026673a883f106a1f841e5856b0e36161c0ca84cb188d025e31f804a812b025c0314017802e597a046c6110459021e147829705ce13441114065834e2b140328cc280d301bc2888095288602940028063006a0034043837700660e240348613025e00041e583b301b6130c07d4069a886144400680a5010e0ddc0198389065e02540f6800502be018c14982f12e522de48258fc7042a026404680bf00d2047204cc50702d601a406f408da09612a418f80010e7a4132034c1ed06ee2de447f806905f217b49c787f10441021e0068597028a003c01b80ef03e20284043863f14de02349594095a88601bc8e7838b006501c6218967a80df01bc038800e812314ec9cf405d80ba096c08b408d806a00341b5804d06aa232c6cc9131011a4dfc9b596110256570a046d4432e5251ec7f38063296a25d203dc25b2ca1019603581a2801b0034052404f829e054c14b916a804b38e4031400d801a00940c9806b159d00960378024801b01ec027861312da001407c863f03261e3403280d906e2338c0c38bc50c12159c0068b5301465a4c9e985eb0f9a1f4c60b8cb310c622b445c825b08f619ec22187610e3e42543a1400d92da001403d804f0c2603e42b3863f03261e3403280d906e2338c304800d08021e9c0fc9443011a22e446b89210cf6305c3b0865301ce1d0c35988471b461782046c19301b2001407c84010fa620d4078808d01e9013e03d896d00ca00342008005009e064c07c80d90c7e021c33c8b5311721f4c41a944301e203d42b3808d813e119c0de947719ce15cc0d1406580ca33b4027c96d0806013a043c63f0a69019628a8511159d013e03d9443001a5ca40a3896d010e25b4002904b00ca14740274087800a03e431f904a801b01eca21800d010e02340fc800512da1674aa1972f108e024407c8acf16a618fc2b680788123184c825863f009e141c681408d810e00343d394432a865cbc068877b299e018c0738da30f623eac26b9042810f510c03d8005010e40ac30980f9205a18fc4b64087a88600341778098801b1e9c0068135011a44dc03180912812505c29589d1010d024600694432a860bbc2f0408d801a5474a21859d03f240a44b692a104620e52006c08d03f2071c3d3944300f600142ce8091012a511c3879475108e003405a83a7126224bc30990450a0e06246814095a88601ec002902b2052184c01a806301f22d4c2ac8ce71c72062a048c7a7250e3bd475f408d8f4e510c03d8e932056184c0468acf0dee13f4672408d80f6510c749902b0c26064c06c800501f236a409487a719322b3c55981490066058c1c087d9205a0c8c0bf902e810f4d74068407b8042144c06e406180c2014203ace65065901b64ba806280cf0c9c98e804c80bf0c341844059864a026c0264053ab8202cc029801a80af184c7e3405186160cb4026403796220014584400f801e065c01b807b029500de0028197001f028401b80c1001e040408380e8806f015c0028197001e0404050856d006e06c40b683d300a2045202bc0370362003c08081150296))) (q (ReplayFast.packedGroup 6 0x12a40ec40118076003c013803b000a5ca401c800f0e0e04d400180af015a26240179106801f029401d80052e5200e409a858900220344059897b0032003c39989888023001401d82ef2a86005c02093510021005e01d8129000a5ca401c800d05de09dc00180ad0066005a01dc00505de550c030403785e200ea019c05d00c500c6060804c8027004c026402f85e2082200cc019009900b61788088805704ac026402980c6130c026402785e21d7a008c0111781008e1788372803f00448ca401d8022463a00dc0111f7900560089196801f19ac031400b80223f0a003c36b00190016a21800b000e0014008850509560bc400d972f001d001600580072b86004417884ab000a1b44749800e80170294008800b002a0ab407c8021000e1e9ca7d90c10a8a007431f91a5078a003200ec0f905e23b840c08ce10176346200dc9c3059a102c02288272b5a16b4113842a802b00440058039000e00540f28011001a01bc02b8132802b002c01c800705e20502007c01103ca0e74220807080173ad4003c03528860044026800b0646003c00f800709a63a4cb30400f809a002c1918291001e001c26787851fb1003e008800b009a0a44059809f06460c741aa8063002a00e4a3a88d1001e006c006401580c60a9c005804d052201040598323063a00f43178017002a00140e69062802f0044007c27909a6469a005c011002e0134007828f003e187c912806301fe096c12e82a5003a12acb308455108a213c00580391802395429080831f1a14dc163400b80220134255861f244a598422a8845103611cc023925d063e002cb1f802e80170044006804d063e458c30f965f04ee00540c28f510712002c19784a905a20ecc016401d863e007200bc00f003e005c01180050149008e008806304b60134195802306fe00aa011c06901f1006e12b822b05f2045a00ac01104ae04fc7e3400f8022013400780150036008c0138f9f09aa3ef2013c0110e061b0c0318b9102ea1bf43c3837f063e0a4403e8293001a00a42558277004e0b1405b977900624cc4b3096730b8a51546e2872d1f1900c600884ab03ce00840258103058e0ecc31f856705ea01e456240278022095cb9e88b7013a02c4025402380220134007831f002a018c149801b04ee0e2419780231f923edc7cf8fb5021e0e3c3168255268a0b42011c011063e0a4403e84ab04ee008c16280b7014a00440318293005207e401396612ce61714a2a8dc509823e32013c38900c60a9c01e81831bdd008e008800d0d66078c12b80652e7a22dc04e80b0803700441644015801e178c16a400f80c2013400780111f3e135c7e5400f80220a44021807f06560d540068023002a006c3ff883d001e009c1bf9475291600aea9f8b68801f00448e591cd0e7a4bdc06188e5001d008e01c95a5015601d404a401b80220d54031800d0036008c148804300fe0cac00a802728ea522c24d808528a9009e03a8017000e19dc3798b108037004403f82910492006c10a95a5011e02aa011c01100c6003403f83550b2e001400d80230f4e211ca678fe916d1008e03a8017000e19dc3798036803700448e58249239a085439e92f728aa030c57e80a101e6003a00acf7904ae52fca0894750711004600a80110036008c177931c80470054008801b00ee013c01f8026802b0054008801b05de019a00ac02b0022510c7d98015056a2adc14980530045005600a802b030e0044a2380911bb61fbc9ab944323d23ecc03b806300360a4c4ba82a1054e01042c28231042207bc3178081159205941328253249900ae008801b00b10056008801b00cd004601a8015009a00cc008828f0056018c018945501a100c6006803900c60dfc14783550036510c10a9331006202cc16280b72ef20cac10c90791fce032c01080f90766324456281a7014e3312018c00d288607bc0f1822f2dda16dc0658fe7004203e4ac2805b12620f2c48c93ad00f62d9a015c011006600540268277003601a4015803120f204141954031a886489406394b109aa012408680868057510c0198015002200c4059804d00360cac03e828f2ef202dc162806301aa00f41c4821d054e0a5c10281831bde049c0fc814d00563df439984ad16ed00c60088015009a006c028907900610146a218033002a497413b804d0022032c02f83230a621fbc9ab807d0d660a3c00d800d03c601940398f7d04fe5cf44ea809d00a101ce06582770036510c039838d0b5227545d58243040d01cea21813f04ae40aa032c15f024616fc5bf405f809a006c018c26706550046019801504ee510c1488ca1003e026c37880630072097412d82a50146004483c898900be00c4039806500de068c0548d5e80cb26243839079001a510c09a802101f2441c1d9863f218201945ec930c80e7028428994b08063006ca218073018a03849084011809a510c912861f018e0044239803081470034026801b014641e4195812900ba017a051d4430196489430f80c708e62b2204dc291003e09dc03497290021017ea21805f09a65eca008d443244a187c00880c680670054019403dacea018a019c04d1d26006c00ed72f0655005600d944305e200cc3af801520f2007406b823500da2a2200ac03301960074a2382f10ebe0a44006806307160eb41e2897504b6005466880c728864894239861e8067) (q (ReplayFast.packedGroup 3 0x3400080f9000a002402a801d07660f2c13e8019158a01ac0d34009800600140048039000203e40068ab301160ddc571800b003200ac56280bd15c9002e0068377011603e40108a6310865962002c039000203e4010800d000602fc0028055012e0052002c03901f20034559808b06ee00140148ac50aba02e2000c0a5001a000c037805506ee510c0008039001e00640fc80930056004c00587b10142100c00d400f801a0f941bb835f007224bc056802500622ae45608099287500160068377294a298a001c0052e521bfc007954d0076004400180b3008200b408880368007004401d8005001e55340368003067e) (ReplayFast.packedGroup 1 0xd40018001000e01a40118004800f0004001800d000e01540378039003a0f1407c4001800600040348d99000b0084b948055011a007a000c0390006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35852 : (runProg 6 (evenMask 217) (s35852,get4 s35852 0) p35852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h42 h44 h76 h82 h84 h88 h94 h96 h100 h102 h104 h106 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35852 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R Z6818 u94 94),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4758 u100 100),(R (R Z7351 u94 94) u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1712,Z5414,Z1712,Z1712⟩,⟨(R u113 Z2634 113),Z6080,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z194,Z3741,Z6922,Z194⟩,⟨Z1085,(R Z4944 u76 76),(R Z7640 u94 94),Z1085⟩,⟨(R Z2001 u40 40),Z5579,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2891 104),(R Z6219 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u88 Z393 88),Z4046,Z7065,(R u88 Z393 88)⟩,⟨Z1296,(R Z5045 u76 76),Z7816,Z1296⟩,⟨(R u44 Z2248 44),(R Z5739 u96 96),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3108,(R Z6495 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z660 79),Z4422,(R (R Z7200 u82 82) u118 118),(R u79 Z660 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5164 u102 102),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2399 u102 102) u106 106),Z5869,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3259 127),Z6708,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3561,(R Z6838 u94 94),(R u65 Z31 65)⟩,⟨Z943,Z4822,Z7392,Z943⟩,⟨Z1809,(R (R Z5464 u100 100) u102 102),Z1809,Z1809⟩,⟨(R (R Z2696 u84 84) u100 100),Z6112,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z261,Z3794,Z6974,Z261⟩,⟨(R u88 Z1156 88),(R (R Z4969 u76 76) u100 100),Z7684,(R u88 Z1156 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5607 u96 96),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2940 113),Z6262,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4126,Z7114,(R u65 Z449 65)⟩,⟨Z1324,Z5087,Z1324,Z1324⟩,⟨Z2295,(R (R Z5760 u100 100) u102 102),Z2295,Z2295⟩,⟨(R u127 Z3151 127),Z6548,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z706,Z4510,(R (R Z7244 u82 82) u94 94),Z706⟩,⟨Z1493,Z5328,Z1493,Z1493⟩,⟨(R u49 Z2510 49),Z5982,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3292 127),Z6732,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,Z6870,(R u65 Z66 65)⟩,⟨(R u20 Z985 20),(R Z4862 u100 100),(R Z7451 u118 118),(R u20 Z985 20)⟩,⟨(R u44 Z1838 44),Z5526,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2768,Z6147,Z2768,Z2768⟩⟩,⟨⟨(R Z295 u102 102),Z3855,Z7000,(R Z295 u102 102)⟩,⟨Z1235,(R Z4990 u76 76),(R Z7722 u94 94),Z1235⟩,⟨(R u42 Z2141 42),(R Z5662 u96 96),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2992,Z6311,Z2992,Z2992⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4270 u96 96),Z7142,(R (R Z509 u76 76) u106 106)⟩,⟨Z1375,(R Z5118 u102 102),Z1375,Z1375⟩,⟨Z2345,(R Z5784 u100 100),Z2345,Z2345⟩,⟨Z3197,(R Z6596 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z735 15),Z4638,(R Z7279 u82 82),(R u15 Z735 15)⟩,⟨Z1511,Z5359,Z1511,Z1511⟩,⟨(R u113 Z2535 113),Z6015,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,(R Z6756 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,(R Z6899 u118 118),(R u65 Z129 65)⟩,⟨Z1057,(R (R Z4910 u76 76) u96 96),Z7591,Z1057⟩,⟨Z1923,(R Z5545 u100 100),Z1923,Z1923⟩,⟨(R u127 Z2841 127),(R Z6182 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3884,(R Z7037 u82 82),(R u79 Z341 79)⟩,⟨Z1268,(R (R Z5013 u76 76) u100 100),Z7756,Z1268⟩,⟨Z2189,(R (R (R Z5708 u96 96) u100 100) u102 102),Z2189,Z2189⟩,⟨(R u127 Z3049 127),Z6446,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4330 u100 100),(R Z7173 u82 82),(R u44 Z585 44)⟩,⟨Z1400,(R Z5146 u96 96),Z1400,Z1400⟩,⟨Z2362,(R Z5811 u102 102),Z2362,Z2362⟩,⟨(R u63 Z3238 63),Z6662,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4737 u76 76),Z7306,(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5381 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),Z6039,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3456,Z6781,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3525,Z6823,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4786,Z7356,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5420 u96 96),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2647,Z6090,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z213 1),Z3758,(R Z6935 u94 94),(R u1 Z213 1)⟩,⟨Z1095,(R Z4949 u76 76),Z7644,Z1095⟩,⟨(R u104 Z2007 104),Z5584,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u88 Z2903 88),(R (R Z6227 u82 82) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4062 u76 76),(R Z7080 u118 118),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1300,(R Z5052 u76 76),(R Z7840 u118 118),Z1300⟩,⟨(R u44 Z2252 44),(R Z5746 u96 96),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3118 u108 108),(R Z6521 u94 94),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z682,Z4450,(R Z7219 u82 82),Z682⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5186,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5882,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,(R Z6714 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,Z6844,(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R Z4827 u96 96),Z7413,(R Z964 u84 84)⟩,⟨(R Z1814 u100 100),(R Z5477 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2700,Z6124,Z2700,Z2700⟩⟩,⟨⟨Z268,Z3816,(R Z6980 u118 118),Z268⟩,⟨(R u88 Z1162 88),(R Z4976 u76 76),(R Z7689 u94 94),(R u88 Z1162 88)⟩,⟨Z2099,(R Z5616 u100 100),Z2099,Z2099⟩,⟨(R u113 Z2952 113),Z6272,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z459,Z4142,(R Z7118 u94 94),Z459⟩,⟨(R Z1337 u94 94),Z5102,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2319,(R Z5766 u100 100),Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z6559,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z715,(R Z4534 u96 96),(R Z7248 u82 82),Z715⟩,⟨(R Z1497 u94 94),Z5332,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2518 49),Z5989,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3298 127),Z6738,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z6880,Z88⟩,⟨(R (R u20 Z992 20) u24 24),(R Z4866 u100 100),(R Z7466 u118 118),(R (R u20 Z992 20) u24 24)⟩,⟨Z1892,Z5531,Z1892,Z1892⟩,⟨Z2775,Z6158,Z2775,Z2775⟩⟩,⟨⟨(R Z299 u102 102),Z3864,Z7012,(R Z299 u102 102)⟩,⟨Z1247,(R Z4998 u76 76),(R (R Z7730 u94 94) u118 118),Z1247⟩,⟨(R u42 Z2145 42),(R Z5670 u100 100),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3004,Z6338,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z518 15),Z4282,Z7149,(R u15 Z518 15)⟩,⟨Z1387,Z5132,Z1387,Z1387⟩,⟨Z2350,(R Z5788 u100 100),Z2350,Z2350⟩,⟨Z3201,Z6608,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z743 79),Z4678,(R Z7289 u82 82),(R u79 Z743 79)⟩,⟨Z1515,(R Z5367 u96 96),Z1515,Z1515⟩,⟨(R u113 Z2540 113),(R Z6022 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,(R (R Z6762 u82 82) u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z148,Z3679,(R Z6905 u82 82),Z148⟩,⟨Z1064,(R Z4915 u76 76),Z7596,Z1064⟩,⟨Z1932,(R Z5549 u100 100),Z1932,Z1932⟩,⟨(R u127 Z2850 127),(R (R Z6191 u82 82) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z349,Z3990,(R Z7043 u82 82),Z349⟩,⟨Z1283,(R (R Z5018 u76 76) u100 100),(R Z7764 u118 118),Z1283⟩,⟨Z2230,(R (R Z5713 u96 96) u100 100),Z2230,Z2230⟩,⟨(R u127 Z3057 127),Z6456,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4354,(R Z7178 u82 82),(R u15 Z620 15)⟩,⟨Z1404,(R Z5151 u100 100),Z1404,Z1404⟩,⟨(R u42 Z2366 42),(R Z5815 u102 102),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 Z3247 63),(R Z6668 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4741 u76 76) u100 100),Z7328,(R u15 Z762 15)⟩,⟨(R Z1628 u24 24),(R Z5387 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2597 49),Z6054,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,Z6789,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,Z6828,(R u65 Z20 65)⟩,⟨(R u20 Z878 20),Z4791,Z7361,(R u20 Z878 20)⟩,⟨Z1765,Z5429,Z1765,Z1765⟩,⟨(R u20 Z2665 20),Z6098,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,Z6943,(R u65 Z227 65)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z4955 u76 76) u96 96),(R Z7650 u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z2029,(R Z5588 u100 100),Z2029,Z2029⟩,⟨(R u49 Z2917 49),Z6234,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4084 u76 76) u100 100),Z7097,(R u1 Z415 1)⟩,⟨Z1304,(R Z5056 u76 76),Z7850,Z1304⟩,⟨(R u44 (R u42 Z2256 42) 44),(R Z5751 u96 96),(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨(R Z3122 u108 108),(R Z6531 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z691,(R Z4470 u96 96),(R Z7228 u82 82),Z691⟩,⟨Z1453,Z5191,Z1453,Z1453⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5959,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),(R Z6720 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,Z6850,(R u1 Z41 1)⟩,⟨Z969,Z4848,Z7431,Z969⟩,⟨Z1821,(R Z5510 u96 96),Z1821,Z1821⟩,⟨(R u113 Z2738 113),Z6130,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z273,Z3827,(R Z6989 u94 94),Z273⟩,⟨(R u88 Z1218 88),(R (R Z4980 u76 76) u96 96),(R (R Z7695 u94 94) u118 118),(R u88 Z1218 88)⟩,⟨(R Z2131 u106 106),Z5650,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2958 113),(R Z6286 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z476,Z4170,(R (R Z7126 u94 94) u118 118),Z476⟩,⟨Z1343,(R Z5106 u102 102),Z1343,Z1343⟩,⟨Z2329,(R Z5776 u100 100),Z2329,Z2329⟩,⟨(R u127 Z3166 127),Z6566,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4554 u100 100) u102 102),(R Z7254 u82 82),(R Z721 u94 94)⟩,⟨Z1503,Z5338,Z1503,Z1503⟩,⟨(R u113 Z2527 113),Z5994,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,Z6747,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R Z6884 u82 82),(R u1 Z104 1)⟩,⟨Z1025,Z4892,Z7568,Z1025⟩,⟨Z1897,(R Z5536 u96 96),Z1897,Z1897⟩,⟨Z2779,(R Z6163 u118 118),Z2779,Z2779⟩⟩,⟨⟨(R u15 Z309 15),Z3874,Z7024,(R u15 Z309 15)⟩,⟨Z1256,(R (R (R Z5003 u76 76) u96 96) u102 102),(R Z7739 u118 118),Z1256⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z5679 u102 102),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R Z3014 u106 106),Z6348,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4300,(R Z7161 u118 118),(R u79 Z551 79)⟩,⟨Z1392,Z5137,Z1392,Z1392⟩,⟨(R u42 Z2354 42),(R Z5793 u102 102),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6622 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4698,Z7294,(R u79 Z747 79)⟩,⟨Z1519,(R Z5372 u96 96),Z1519,Z1519⟩,⟨(R u49 Z2545 49),Z6027,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3395,(R Z6768 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3686,(R Z6909 u82 82),(R u20 Z161 20)⟩,⟨Z1072,(R Z4920 u76 76),Z7622,Z1072⟩,⟨Z1942,(R Z5556 u102 102),Z1942,Z1942⟩,⟨Z2860,(R Z6196 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4006 u96 96),(R Z7050 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨Z1288,(R (R Z5023 u76 76) u102 102),(R Z7768 u118 118),Z1288⟩,⟨(R Z2238 u108 108),(R (R Z5717 u96 96) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3071,Z6472,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z634 15),Z4374,(R (R Z7186 u82 82) u118 118),(R u15 Z634 15)⟩,⟨(R u20 Z1408 20),(R Z5155 u100 100),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2377,Z5857,Z2377,Z2377⟩,⟨(R u127 Z3251 127),(R Z6695 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4746 u76 76),Z7333,(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5395,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2609 49),Z6063,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3489,(R Z6807 u94 94),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,(R Z6833 u94 94),(R u65 Z25 65)⟩,⟨(R u20 Z923 20),Z4813,Z7374,(R u20 Z923 20)⟩,⟨Z1788,(R Z5458 u96 96),Z1788,Z1788⟩,⟨Z2678,(R Z6104 u82 82),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z238 65),Z3769,Z6968,(R u65 Z238 65)⟩,⟨(R Z1150 u24 24),(R Z4964 u76 76),(R Z7665 u118 118),(R Z1150 u24 24)⟩,⟨(R u104 Z2076 104),(R (R Z5598 u96 96) u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2927 49),Z6254,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4106 u76 76),Z7108,(R u65 Z440 65)⟩,⟨Z1308,(R Z5078 u100 100),Z1308,Z1308⟩,⟨(R u44 Z2260 44),(R (R Z5756 u100 100) u102 102),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u63 Z3126 63),Z6539,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z696,Z4494,(R Z7237 u82 82),Z696⟩,⟨Z1471,Z5315,Z1471,Z1471⟩,⟨(R Z2478 u40 40),Z5966,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3272 63),Z6727,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,Z6857,(R u1 Z45 1)⟩,⟨(R u20 Z978 20),(R Z4857 u96 96),(R (R Z7442 u94 94) u118 118),(R u20 Z978 20)⟩,⟨Z1828,Z5519,Z1828,Z1828⟩,⟨(R u113 Z2745 113),Z6136,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z285,Z3831,Z6995,Z285⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z4986 u76 76),(R Z7709 u94 94),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u44 (R u42 Z2137 42) 44),(R Z5657 u96 96),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u42 Z2982 42),Z6292,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨Z502,Z4254,Z7133,Z502⟩,⟨Z1366,Z5113,Z1366,Z1366⟩,⟨Z2340,(R Z5780 u100 100),Z2340,Z2340⟩,⟨Z3186,Z6580,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z728 15),(R Z4606 u102 102),(R (R Z7263 u82 82) u118 118),(R u15 Z728 15)⟩,⟨Z1507,(R Z5342 u100 100),Z1507,Z1507⟩,⟨(R u113 Z2531 113),Z6006,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,(R Z6752 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,Z6891,(R u65 Z118 65)⟩,⟨Z1048,(R Z4906 u76 76),(R Z7585 u94 94),Z1048⟩,⟨(R Z1918 u102 102),(R Z5540 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2826 63),(R Z6170 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3879,(R Z7032 u118 118),(R u79 Z331 79)⟩,⟨Z1262,(R (R Z5009 u76 76) u96 96),Z7745,Z1262⟩,⟨(R u42 Z2153 42),Z5703,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3018,Z6411,Z3018,Z3018⟩⟩,⟨⟨(R Z562 u76 76),Z4314,Z7169,(R Z562 u76 76)⟩,⟨(R u20 Z1396 20),(R Z5142 u96 96),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2358,(R Z5804 u102 102),Z2358,Z2358⟩,⟨(R (R Z3229 u94 94) u118 118),Z6628,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z751 79),Z4726,Z7301,(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5377 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z6032,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,Z6775,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3729,(R (R Z6915 u82 82) u118 118),(R (R Z190 u84 84) u100 100)⟩,⟨Z1081,(R Z4940 u76 76),(R Z7632 u118 118),Z1081⟩,⟨(R Z1946 u40 40),Z5573,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6210 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z382 88),Z4030,(R Z7057 u94 94),(R u88 Z382 88)⟩,⟨Z1292,(R (R Z5027 u76 76) u102 102),Z7795,Z1292⟩,⟨(R u44 (R u42 Z2244 42) 44),(R (R Z5722 u96 96) u102 102),(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨Z3093,(R Z6487 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z648 79),Z4415,(R Z7192 u82 82),(R u79 Z648 79)⟩,⟨(R u20 Z1412 20),(R Z5160 u102 102),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2395 u102 102) u106 106),Z5862,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3255 127),(R Z6702 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4750 u76 76),Z7342,(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5409,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),Z6070,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3496,Z6812,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,Z6819,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4764,(R Z7352 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u42 Z1723 42),Z5415,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2635 113),Z6087,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3746,Z6929,(R u1 Z200 1)⟩,⟨Z1086,(R Z4946 u76 76),(R (R Z7641 u94 94) u118 118),Z1086⟩,⟨(R Z2002 u40 40),Z5581,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2892 88),(R Z6220 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4050 u76 76),(R Z7066 u118 118),(R u104 Z394 104)⟩,⟨Z1297,(R Z5046 u76 76),(R Z7817 u118 118),Z1297⟩,⟨(R u44 Z2249 44),(R Z5742 u96 96),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3110,(R Z6499 u94 94),Z3110,Z3110⟩⟩,⟨⟨Z669,(R Z4426 u96 96),(R Z7215 u82 82),Z669⟩,⟨(R (R Z1442 u84 84) u96 96),Z5178,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R (R Z2400 u102 102) u106 106),Z5870,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3260 127),(R Z6711 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,Z6839,(R u65 Z34 65)⟩,⟨Z960,Z4823,Z7394,Z960⟩,⟨Z1810,(R Z5465 u100 100),Z1810,Z1810⟩,⟨(R (R Z2697 u84 84) u100 100),Z6118,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨Z262,Z3810,Z6976,Z262⟩,⟨(R u88 Z1158 88),(R (R Z4970 u76 76) u102 102),(R Z7685 u118 118),(R u88 Z1158 88)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R (R Z5608 u100 100) u102 102),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u113 Z2943 113),Z6264,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4130,Z7115,(R u65 Z450 65)⟩,⟨Z1330,Z5088,Z1330,Z1330⟩,⟨Z2300,(R Z5762 u100 100),Z2300,Z2300⟩,⟨(R u127 Z3152 127),Z6555,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z708,(R (R Z4518 u96 96) u102 102),(R (R Z7245 u82 82) u94 94),Z708⟩,⟨(R Z1494 u94 94),(R Z5329 u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2511 49),Z5984,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3293 127),Z6735,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z6873,(R u65 Z68 65)⟩,⟨(R u20 Z986 20),(R Z4863 u100 100),Z7458,(R u20 Z986 20)⟩,⟨Z1871,Z5528,Z1871,Z1871⟩,⟨Z2769,Z6148,Z2769,Z2769⟩⟩,⟨⟨(R Z296 u102 102),Z3859,Z7006,(R Z296 u102 102)⟩,⟨Z1236,(R (R Z4991 u76 76) u96 96),(R Z7727 u94 94),Z1236⟩,⟨(R u42 Z2142 42),(R (R Z5663 u100 100) u102 102),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z2995,Z6312,Z2995,Z2995⟩⟩,⟨⟨(R Z510 u106 106),(R Z4274 u100 100),Z7144,(R Z510 u106 106)⟩,⟨Z1376,Z5125,Z1376,Z1376⟩,⟨Z2347,(R Z5785 u100 100),Z2347,Z2347⟩,⟨Z3198,Z6599,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z739 15),Z4642,(R Z7282 u82 82),(R u15 Z739 15)⟩,⟨Z1512,Z5362,Z1512,Z1512⟩,⟨(R u113 Z2536 113),Z6016,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3372,(R Z6758 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,Z6900,(R u65 Z130 65)⟩,⟨Z1058,(R (R Z4911 u76 76) u100 100),Z7593,Z1058⟩,⟨Z1929,(R Z5546 u100 100),Z1929,Z1929⟩,⟨(R u127 Z2846 127),(R Z6186 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3927,(R Z7040 u82 82),(R u79 Z343 79)⟩,⟨Z1273,(R (R Z5015 u76 76) u100 100),(R Z7757 u118 118),Z1273⟩,⟨(R u44 Z2191 44),(R (R Z5709 u96 96) u100 100),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3050 127),(R Z6450 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z586,(R Z4334 u102 102),(R Z7175 u82 82),Z586⟩,⟨Z1401,(R Z5147 u96 96),Z1401,Z1401⟩,⟨Z2363,(R Z5812 u102 102),Z2363,Z2363⟩,⟨(R u63 Z3239 63),Z6663,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4738 u76 76),(R Z7321 u94 94),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5382 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),Z6040,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,(R Z6782 u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3527,Z6825,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4788 u96 96),Z7358,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5421 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u20 Z2654 20),Z6091,(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,Z6936,(R u65 Z221 65)⟩,⟨Z1096,(R Z4950 u76 76),Z7646,Z1096⟩,⟨(R u104 Z2009 104),Z5585,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6228 u82 82) u118 118),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z406,(R Z4070 u76 76),Z7081,Z406⟩,⟨Z1301,(R Z5053 u76 76),Z7841,Z1301⟩,⟨(R u44 (R u42 Z2253 42) 44),(R Z5747 u96 96),(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨Z3119,(R Z6522 u94 94),Z3119,Z3119⟩⟩,⟨⟨Z688,Z4454,(R Z7224 u82 82),Z688⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5188,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5954,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),Z6715,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,Z6845,(R u1 Z38 1)⟩,⟨(R Z965 u84 84),Z4836,Z7417,(R Z965 u84 84)⟩,⟨(R Z1815 u100 100),(R Z5478 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2706 49),(R Z6126 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z270,Z3817,(R Z6982 u94 94),Z270⟩,⟨Z1181,(R Z4977 u76 76),(R Z7691 u94 94),Z1181⟩,⟨Z2109,(R Z5621 u102 102),Z2109,Z2109⟩,⟨(R u113 Z2953 113),Z6278,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z471,(R Z4146 u96 96),(R Z7122 u94 94),Z471⟩,⟨(R (R Z1339 u82 82) u94 94),Z5103,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2326,(R Z5767 u100 100),Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z6560,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4538 u96 96),(R Z7249 u82 82),(R Z718 u94 94)⟩,⟨Z1499,Z5335,Z1499,Z1499⟩,⟨(R u49 Z2524 49),Z5990,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3316 u96 96),Z6742,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R Z6881 u118 118),(R u1 Z90 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4867 u100 100),(R Z7484 u118 118),(R (R u20 Z995 20) u24 24)⟩,⟨Z1893,(R (R Z5532 u96 96) u100 100),Z1893,Z1893⟩,⟨Z2776,Z6159,Z2776,Z2776⟩⟩,⟨⟨Z300,Z3866,Z7013,Z300⟩,⟨Z1248,(R Z5000 u76 76),(R Z7731 u94 94),Z1248⟩,⟨(R u42 Z2146 42),(R Z5671 u100 100),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3006,(R Z6343 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z519 15),Z4290,(R Z7150 u118 118),(R u15 Z519 15)⟩,⟨Z1388,Z5134,Z1388,Z1388⟩,⟨Z2351,(R Z5790 u102 102),Z2351,Z2351⟩,⟨Z3209,Z6615,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z744 79),Z4686,(R (R Z7290 u82 82) u118 118),(R u79 Z744 79)⟩,⟨Z1516,(R Z5368 u96 96),Z1516,Z1516⟩,⟨Z2541,(R Z6023 u118 118),Z2541,Z2541⟩,⟨Z3392,(R Z6763 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3680,(R (R Z6906 u82 82) u94 94),(R u20 Z158 20)⟩,⟨Z1065,(R Z4917 u76 76),Z7604,Z1065⟩,⟨Z1933,(R Z5550 u100 100),Z1933,Z1933⟩,⟨(R u127 Z2852 127),(R (R Z6192 u82 82) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z353,Z3994,(R Z7045 u82 82),Z353⟩,⟨Z1285,(R (R Z5019 u76 76) u100 100),Z7765,Z1285⟩,⟨Z2231,(R (R Z5714 u96 96) u100 100),Z2231,Z2231⟩,⟨(R u127 Z3061 127),Z6460,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4358,(R Z7180 u82 82),(R u15 Z621 15)⟩,⟨(R u20 Z1405 20),(R Z5152 u100 100),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u42 Z2367 42),(R Z5816 u102 102),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3248 127),Z6670,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4742 u76 76) u102 102),(R Z7330 u118 118),(R u15 Z763 15)⟩,⟨Z1629,(R Z5388 u102 102),Z1629,Z1629⟩,⟨(R u49 Z2598 49),Z6055,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,Z6790,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3538,(R Z6829 u94 94),(R u65 Z21 65)⟩,⟨Z889,Z4794,Z7364,Z889⟩,⟨Z1770,(R Z5432 u96 96),Z1770,Z1770⟩,⟨(R u20 Z2666 20),Z6099,(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R Z6944 u118 118),(R u65 Z232 65)⟩,⟨Z1129,(R (R Z4956 u76 76) u100 100),Z7651,Z1129⟩,⟨(R u104 Z2064 104),(R Z5589 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2920 49),Z6242,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4086 u76 76) u102 102),Z7104,(R u1 Z426 1)⟩,⟨Z1305,Z5074,Z1305,Z1305⟩,⟨(R u44 (R u42 Z2257 42) 44),(R Z5752 u96 96),(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨(R Z3123 u108 108),Z6535,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z693,(R Z4474 u100 100),(R Z7234 u82 82),Z693⟩,⟨Z1455,Z5192,Z1455,Z1455⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5960,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),Z6721,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3601,Z6853,(R u1 Z42 1)⟩,⟨(R u20 Z972 20),(R (R Z4849 u96 96) u100 100),(R Z7432 u118 118),(R u20 Z972 20)⟩,⟨Z1822,(R Z5511 u100 100),Z1822,Z1822⟩,⟨(R u113 Z2739 113),Z6131,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z275,Z3828,(R (R Z6990 u94 94) u118 118),Z275⟩,⟨(R u88 Z1224 88),(R (R Z4981 u76 76) u100 100),(R Z7696 u94 94),(R u88 Z1224 88)⟩,⟨(R Z2133 u106 106),(R (R Z5653 u96 96) u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2965,(R Z6288 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u42 Z478 42),Z4174,(R Z7127 u94 94),(R u42 Z478 42)⟩,⟨Z1344,Z5109,Z1344,Z1344⟩,⟨Z2330,(R Z5777 u100 100),Z2330,Z2330⟩,⟨Z3175,Z6567,Z3175,Z3175⟩⟩,⟨⟨(R Z722 u94 94),(R Z4568 u100 100),(R (R Z7255 u82 82) u118 118),(R Z722 u94 94)⟩,⟨Z1504,Z5339,Z1504,Z1504⟩,⟨(R u113 Z2528 113),Z5996,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,(R Z6748 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,Z6886,(R u65 Z115 65)⟩,⟨Z1044,Z4894,Z7575,Z1044⟩,⟨Z1911,(R Z5537 u96 96),Z1911,Z1911⟩,⟨Z2806,(R Z6164 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z314 15),Z3875,(R Z7025 u118 118),(R u15 Z314 15)⟩,⟨Z1257,(R (R Z5006 u76 76) u96 96),Z7740,Z1257⟩,⟨(R u44 (R u42 Z2150 42) 44),Z5694,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R Z3015 u106 106),Z6402,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z555 79),Z4302,Z7162,(R u79 Z555 79)⟩,⟨Z1393,(R (R Z5138 u96 96) u100 100),Z1393,Z1393⟩,⟨(R u42 Z2355 42),(R Z5795 u102 102),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R Z3226 u94 94),(R Z6623 u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z748 79),Z4706,(R Z7296 u94 94),(R u79 Z748 79)⟩,⟨Z1520,(R (R Z5373 u100 100) u102 102),Z1520,Z1520⟩,⟨(R u49 Z2546 49),Z6028,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3397,Z6769,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z163,Z3688,(R Z6911 u82 82),Z163⟩,⟨Z1074,(R Z4937 u76 76),Z7629,Z1074⟩,⟨Z1943,(R Z5557 u102 102),Z1943,Z1943⟩,⟨Z2870,(R Z6198 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4010 u100 100),(R (R Z7051 u82 82) u118 118),(R (R Z377 u24 24) u40 40)⟩,⟨Z1289,(R (R Z5024 u76 76) u102 102),Z7784,Z1289⟩,⟨(R Z2240 u108 108),(R (R Z5719 u96 96) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3085 44),Z6479,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4378 u96 96),(R Z7187 u82 82),(R u79 Z645 79)⟩,⟨(R u20 Z1409 20),(R Z5156 u100 100),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2378,Z5858,Z2378,Z2378⟩,⟨(R u127 Z3252 127),Z6698,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4747 u76 76),Z7339,(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5404,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z6064,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,Z6808,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,(R Z6835 u94 94),(R u65 Z26 65)⟩,⟨(R u20 Z924 20),(R Z4815 u96 96),(R Z7375 u118 118),(R u20 Z924 20)⟩,⟨Z1789,(R Z5460 u96 96),Z1789,Z1789⟩,⟨Z2684,Z6106,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z239 65),Z3771,Z6970,(R u65 Z239 65)⟩,⟨(R Z1151 u24 24),(R Z4965 u76 76),Z7677,(R Z1151 u24 24)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R (R Z5599 u96 96) u102 102),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u49 Z2929 49),Z6255,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4114 u76 76),Z7109,(R u65 Z441 65)⟩,⟨Z1314,(R Z5079 u102 102),Z1314,Z1314⟩,⟨(R u44 Z2261 44),(R (R Z5757 u100 100) u102 102),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3127 63),Z6540,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z697,Z4498,(R (R Z7238 u82 82) u94 94),Z697⟩,⟨Z1490,(R Z5316 u96 96),Z1490,Z1490⟩,⟨(R u104 Z2494 104),Z5968,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3273 63),Z6728,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,Z6859,(R u65 Z62 65)⟩,⟨(R u20 Z979 20),(R Z4858 u96 96),Z7444,(R u20 Z979 20)⟩,⟨(R u44 Z1832 44),(R Z5521 u96 96),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2750 u118 118),Z6138,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z287,Z3832,Z6997,Z287⟩,⟨(R (R u88 Z1232 88) u96 96),(R Z4987 u76 76),(R (R Z7710 u94 94) u118 118),(R (R u88 Z1232 88) u96 96)⟩,⟨(R u44 (R u42 Z2138 42) 44),(R Z5659 u96 96),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨Z2983,Z6300,Z2983,Z2983⟩⟩,⟨⟨(R Z506 u76 76),Z4258,Z7134,(R Z506 u76 76)⟩,⟨Z1369,Z5114,Z1369,Z1369⟩,⟨Z2341,(R Z5781 u100 100),Z2341,Z2341⟩,⟨Z3194,Z6587,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z730 15),(R Z4610 u102 102),(R Z7268 u82 82),(R u15 Z730 15)⟩,⟨Z1508,Z5346,Z1508,Z1508⟩,⟨(R u113 Z2532 113),Z6007,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,(R (R Z6753 u82 82) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,Z6893,(R u65 Z126 65)⟩,⟨Z1051,(R Z4907 u76 76),(R Z7587 u94 94),Z1051⟩,⟨(R Z1919 u102 102),(R Z5541 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2834 127),(R Z6172 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3880,(R Z7034 u118 118),(R u79 Z334 79)⟩,⟨Z1264,(R (R Z5010 u76 76) u96 96),(R Z7746 u118 118),Z1264⟩,⟨(R u42 Z2154 42),Z5705,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3037 63),Z6412,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z579,Z4318,(R Z7170 u118 118),Z579⟩,⟨Z1397,(R Z5143 u96 96),Z1397,Z1397⟩,⟨(R u42 Z2359 42),(R Z5805 u102 102),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u63 Z3234 63),Z6658,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4733 u76 76),Z7303,(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5378 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6034 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,Z6776,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3733,Z6917,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1082,(R (R Z4941 u76 76) u96 96),(R Z7633 u94 94),Z1082⟩,⟨(R Z1948 u40 40),Z5574,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6211 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4034,Z7058,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1293,(R (R Z5028 u76 76) u102 102),Z7812,Z1293⟩,⟨(R u44 (R u42 Z2245 42) 44),(R (R Z5723 u96 96) u102 102),(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3099,(R Z6488 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z656 79),Z4416,(R Z7193 u82 82),(R u79 Z656 79)⟩,⟨Z1413,(R Z5161 u102 102),Z1413,Z1413⟩,⟨(R (R Z2396 u102 102) u106 106),Z5863,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3256 127),(R Z6703 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4754,(R Z7343 u94 94),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5411,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),Z6071,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3500,Z6814,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,Z6820,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4767,Z7353,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1735,Z5418,Z1735,Z1735⟩,⟨(R u113 Z2636 113),Z6088,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3749,(R Z6930 u118 118),(R u1 Z201 1)⟩,⟨Z1093,(R Z4947 u76 76),(R Z7642 u94 94),Z1093⟩,⟨(R u104 Z2004 104),Z5582,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6222 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4058 u76 76),Z7067,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1298,(R Z5047 u76 76),Z7837,Z1298⟩,⟨(R u44 Z2250 44),(R Z5743 u96 96),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3112,(R Z6503 u94 94),Z3112,Z3112⟩⟩,⟨⟨Z671,(R Z4430 u100 100),(R (R Z7216 u82 82) u94 94),Z671⟩,⟨(R (R Z1443 u76 76) u96 96),Z5179,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2401,Z5871,Z2401,Z2401⟩,⟨(R u127 Z3261 127),(R Z6712 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z6840,Z35⟩,⟨Z961,Z4824,(R Z7395 u118 118),Z961⟩,⟨(R Z1812 u100 100),(R Z5469 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6120,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨Z263,Z3813,Z6978,Z263⟩,⟨(R u88 Z1159 88),(R Z4973 u76 76),Z7686,(R u88 Z1159 88)⟩,⟨Z2083,(R Z5614 u100 100),Z2083,Z2083⟩,⟨(R u113 Z2946 113),Z6270,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4134,(R Z7116 u118 118),(R u65 Z452 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5091 u96 96),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2316,(R Z5763 u100 100),Z2316,Z2316⟩,⟨(R u127 Z3153 127),Z6556,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z710,(R Z4522 u96 96),(R (R (R Z7246 u82 82) u94 94) u118 118),Z710⟩,⟨(R Z1495 u94 94),(R Z5330 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2514 49),(R Z5985 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),Z6736,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,Z6878,(R u65 Z70 65)⟩,⟨(R u20 Z990 20),(R Z4864 u100 100),(R Z7459 u118 118),(R u20 Z990 20)⟩,⟨Z1873,Z5529,Z1873,Z1873⟩,⟨Z2770,Z6155,Z2770,Z2770⟩⟩,⟨⟨(R Z297 u102 102),Z3861,(R Z7007 u118 118),(R Z297 u102 102)⟩,⟨Z1239,(R (R Z4992 u76 76) u100 100),(R (R Z7728 u94 94) u118 118),Z1239⟩,⟨(R u42 Z2143 42),(R Z5666 u100 100),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z2998,Z6314,Z2998,Z2998⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4276 u100 100),Z7146,(R (R Z511 u76 76) u106 106)⟩,⟨Z1381,(R Z5127 u96 96),Z1381,Z1381⟩,⟨Z2348,(R Z5786 u100 100),Z2348,Z2348⟩,⟨Z3199,Z6600,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z741 15),Z4646,(R Z7287 u82 82),(R u15 Z741 15)⟩,⟨Z1513,(R (R Z5363 u96 96) u100 100),Z1513,Z1513⟩,⟨(R u113 Z2537 113),Z6018,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3375,(R Z6760 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3675,(R Z6901 u82 82),Z139⟩,⟨Z1059,(R (R Z4912 u76 76) u102 102),Z7594,Z1059⟩,⟨Z1930,(R Z5547 u100 100),Z1930,Z1930⟩,⟨(R u127 Z2847 127),(R Z6188 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3978,(R Z7041 u82 82),(R u79 Z344 79)⟩,⟨Z1280,(R (R Z5016 u76 76) u100 100),Z7758,Z1280⟩,⟨(R u44 Z2198 44),(R (R Z5711 u96 96) u100 100),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3051 127),Z6454,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z618,Z4338,(R Z7176 u82 82),Z618⟩,⟨(R u20 Z1402 20),(R (R Z5148 u100 100) u102 102),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2364,(R Z5813 u102 102),Z2364,Z2364⟩,⟨(R u63 Z3241 63),Z6664,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4739 u76 76),Z7322,(R u15 Z760 15)⟩,⟨Z1618,(R Z5385 u102 102),Z1618,Z1618⟩,⟨(R (R Z2593 u82 82) u118 118),Z6043,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3460,Z6783,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,Z6826,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4789 u100 100),Z7359,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5422 u102 102),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u20 Z2660 20),(R Z6094 u118 118),(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨(R u65 Z225 65),Z3761,Z6937,(R u65 Z225 65)⟩,⟨(R Z1100 u24 24),(R Z4951 u76 76),Z7648,(R Z1100 u24 24)⟩,⟨(R u104 Z2010 104),Z5586,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6230 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4074 u76 76),Z7095,(R u1 Z408 1)⟩,⟨Z1302,(R Z5054 u76 76),(R Z7842 u118 118),Z1302⟩,⟨(R u44 (R u42 Z2254 42) 44),(R Z5749 u96 96),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R Z3120 u108 108),(R (R Z6527 u94 94) u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z689,Z4462,(R Z7226 u82 82),Z689⟩,⟨Z1447,Z5189,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5955,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),Z6716,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R Z6846 u118 118),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R Z4838 u96 96),Z7419,(R Z966 u84 84)⟩,⟨Z1817,Z5505,Z1817,Z1817⟩,⟨(R u49 Z2707 49),(R Z6127 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z271,Z3823,(R Z6984 u94 94),Z271⟩,⟨(R u88 Z1211 88),(R Z4978 u76 76),(R Z7693 u94 94),(R u88 Z1211 88)⟩,⟨Z2122,(R Z5622 u102 102),Z2122,Z2122⟩,⟨(R u113 Z2955 113),Z6279,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4150 u100 100),(R Z7124 u94 94),(R u42 Z472 42)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5104 u96 96),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2327,(R Z5774 u100 100),Z2327,Z2327⟩,⟨(R u127 Z3164 127),(R Z6562 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z719,(R Z4542 u96 96),(R Z7251 u82 82),Z719⟩,⟨Z1501,Z5336,Z1501,Z1501⟩,⟨(R u113 Z2525 113),Z5991,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,Z6744,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,Z6882,(R u1 Z91 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4873 u102 102),(R Z7486 u118 118),(R (R u20 Z996 20) u24 24)⟩,⟨Z1894,(R (R Z5533 u96 96) u102 102),Z1894,Z1894⟩,⟨Z2777,Z6160,Z2777,Z2777⟩⟩,⟨⟨(R u15 Z305 15),Z3868,(R Z7014 u118 118),(R u15 Z305 15)⟩,⟨Z1251,(R Z5001 u76 76),Z7733,Z1251⟩,⟨(R u44 (R u42 Z2147 42) 44),(R Z5676 u102 102),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨Z3009,(R Z6344 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z531 15),Z4294,Z7159,(R u15 Z531 15)⟩,⟨Z1389,Z5135,Z1389,Z1389⟩,⟨Z2352,(R Z5791 u102 102),Z2352,Z2352⟩,⟨Z3215,Z6616,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z745 79),Z4688,(R Z7291 u82 82),(R u79 Z745 79)⟩,⟨Z1517,(R Z5369 u96 96),Z1517,Z1517⟩,⟨(R u49 Z2542 49),(R Z6024 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3393,Z6764,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z159,Z3682,(R Z6907 u82 82),Z159⟩,⟨Z1070,(R Z4918 u76 76),Z7609,Z1070⟩,⟨Z1934,(R Z5554 u102 102),Z1934,Z1934⟩,⟨Z2855,(R Z6194 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z354,Z3998,(R Z7047 u82 82),Z354⟩,⟨Z1286,(R (R Z5020 u76 76) u100 100),(R Z7766 u118 118),Z1286⟩,⟨(R Z2236 u108 108),(R (R Z5715 u96 96) u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3062 127),Z6462,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4366,(R Z7184 u82 82),(R u15 Z622 15)⟩,⟨Z1406,(R Z5153 u100 100),Z1406,Z1406⟩,⟨Z2368,Z5823,Z2368,Z2368⟩,⟨(R u127 Z3249 127),Z6672,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4743 u76 76),Z7331,(R u15 Z764 15)⟩,⟨(R Z1630 u24 24),(R Z5389 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2607 49),(R Z6059 u94 94),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3467,(R Z6791 u118 118),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,(R Z6830 u94 94),(R u65 Z22 65)⟩,⟨Z917,Z4797,Z7367,Z917⟩,⟨Z1786,(R Z5443 u96 96),Z1786,Z1786⟩,⟨(R u20 Z2667 20),(R Z6102 u82 82),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R Z6960 u94 94),(R u65 Z233 65)⟩,⟨Z1141,(R (R Z4957 u76 76) u102 102),Z7657,Z1141⟩,⟨(R u104 Z2065 104),Z5596,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2921 49),Z6246,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4098 u76 76),Z7106,(R u65 Z434 65)⟩,⟨Z1306,Z5076,Z1306,Z1306⟩,⟨(R u44 (R u42 Z2258 42) 44),(R (R Z5753 u100 100) u102 102),(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3124,Z6536,Z3124,Z3124⟩⟩,⟨⟨Z694,(R Z4478 u102 102),(R Z7235 u82 82),Z694⟩,⟨Z1465,Z5313,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5962 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),Z6722,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R Z6854 u118 118),(R u1 Z43 1)⟩,⟨(R u20 Z973 20),(R (R Z4850 u96 96) u102 102),(R Z7434 u94 94),(R u20 Z973 20)⟩,⟨(R u44 Z1826 44),(R Z5512 u102 102),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2743 113),Z6132,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z276,Z3829,Z6992,Z276⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R Z4982 u76 76) u102 102),(R Z7702 u94 94),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨(R Z2134 u106 106),(R (R Z5654 u96 96) u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u42 Z2977 42),Z6290,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z480,Z4178,Z7129,Z480⟩,⟨Z1350,Z5111,Z1350,Z1350⟩,⟨Z2331,(R Z5778 u100 100),Z2331,Z2331⟩,⟨Z3177,Z6568,Z3177,Z3177⟩⟩,⟨⟨(R Z723 u94 94),(R Z4584 u100 100),(R Z7256 u82 82),(R Z723 u94 94)⟩,⟨Z1505,Z5340,Z1505,Z1505⟩,⟨(R u113 Z2529 113),Z5998,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R Z6749 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,Z6889,(R u65 Z116 65)⟩,⟨Z1045,Z4903,Z7577,Z1045⟩,⟨Z1912,(R Z5538 u96 96),Z1912,Z1912⟩,⟨(R u63 Z2814 63),Z6166,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3877,Z7026,(R u15 Z320 15)⟩,⟨Z1259,(R (R Z5007 u76 76) u96 96),Z7742,Z1259⟩,⟨(R u44 (R u42 Z2151 42) 44),Z5698,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R Z3016 u106 106),Z6409,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4306,Z7167,(R u79 Z556 79)⟩,⟨Z1394,(R (R Z5139 u96 96) u102 102),Z1394,Z1394⟩,⟨Z2356,(R Z5802 u102 102),Z2356,Z2356⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6624 u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z749 79),Z4714,Z7297,(R u79 Z749 79)⟩,⟨Z1525,(R Z5374 u100 100),Z1525,Z1525⟩,⟨(R u49 Z2547 49),Z6030,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3399,Z6771,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3699,(R Z6913 u82 82),(R (R Z188 u76 76) u84 84)⟩,⟨Z1075,(R Z4938 u76 76),(R Z7630 u118 118),Z1075⟩,⟨Z1944,(R Z5558 u102 102),Z1944,Z1944⟩,⟨(R Z2880 u40 40),(R Z6200 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4014 u102 102),(R Z7052 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1290,(R (R Z5025 u76 76) u102 102),Z7791,Z1290⟩,⟨Z2241,(R (R Z5720 u96 96) u102 102),Z2241,Z2241⟩,⟨(R u44 Z3087 44),Z6482,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z646 79),Z4413,(R Z7190 u82 82),(R u79 Z646 79)⟩,⟨Z1410,(R Z5157 u102 102),Z1410,Z1410⟩,⟨Z2384,Z5859,Z2384,Z2384⟩,⟨(R u127 Z3253 127),Z6699,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4748 u76 76),Z7340,(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5406,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),Z6067,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3493,Z6809,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3557,(R Z6836 u94 94),(R u65 Z28 65)⟩,⟨Z934,(R Z4816 u100 100),Z7385,Z934⟩,⟨Z1791,(R Z5462 u96 96),Z1791,Z1791⟩,⟨(R Z2694 u100 100),Z6108,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z244,Z3773,(R Z6971 u94 94),Z244⟩,⟨(R Z1153 u24 24),(R Z4966 u76 76),Z7682,(R Z1153 u24 24)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z5605 u96 96),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u49 Z2930 49),Z6256,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4116 u76 76),Z7110,(R u65 Z446 65)⟩,⟨Z1317,Z5084,Z1317,Z1317⟩,⟨(R u44 Z2262 44),(R (R Z5758 u100 100) u102 102),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u63 Z3128 63),Z6546,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z702,Z4502,(R (R Z7239 u82 82) u94 94),Z702⟩,⟨Z1491,(R Z5317 u100 100),Z1491,Z1491⟩,⟨(R u104 Z2495 104),Z5970,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3274 63),(R Z6729 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,Z6860,(R u65 Z63 65)⟩,⟨(R u20 Z980 20),(R (R Z4859 u100 100) u102 102),Z7445,(R u20 Z980 20)⟩,⟨(R u44 Z1833 44),(R Z5522 u100 100),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2761,Z6139,Z2761,Z2761⟩⟩,⟨⟨Z290,Z3847,Z6998,Z290⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4988 u76 76),(R Z7720 u94 94),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u44 (R u42 Z2139 42) 44),(R Z5660 u96 96),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u42 Z2984 42),(R Z6308 u94 94),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4262,(R Z7135 u118 118),(R (R Z507 u76 76) u106 106)⟩,⟨Z1370,Z5115,Z1370,Z1370⟩,⟨Z2343,(R Z5782 u100 100),Z2343,Z2343⟩,⟨Z3195,Z6590,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z732 15),(R Z4618 u102 102),(R Z7269 u82 82),(R u15 Z732 15)⟩,⟨Z1509,(R Z5352 u96 96),Z1509,Z1509⟩,⟨(R u113 Z2533 113),Z6008,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,(R Z6754 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,Z6895,(R u65 Z127 65)⟩,⟨Z1052,(R Z4908 u76 76),Z7588,Z1052⟩,⟨(R Z1920 u102 102),(R (R Z5542 u100 100) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2837 127),(R Z6174 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3881,Z7035,(R u79 Z335 79)⟩,⟨Z1265,(R (R Z5011 u76 76) u96 96),Z7747,Z1265⟩,⟨(R u42 Z2155 42),Z5706,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3042,Z6438,Z3042,Z3042⟩⟩,⟨⟨(R u44 Z580 44),Z4322,Z7171,(R u44 Z580 44)⟩,⟨Z1398,(R Z5144 u96 96),Z1398,Z1398⟩,⟨(R u42 Z2360 42),(R Z5807 u102 102),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3235 63),Z6659,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4735 u76 76),Z7304,(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5379 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6035 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,(R Z6777 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3735,Z6920,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1083,(R (R Z4942 u76 76) u100 100),(R Z7637 u94 94),Z1083⟩,⟨(R Z1950 u40 40),Z5575,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6212 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z391 88),Z4038,Z7062,(R u88 Z391 88)⟩,⟨Z1294,(R Z5035 u76 76),(R Z7813 u118 118),Z1294⟩,⟨(R u44 (R u42 Z2246 42) 44),(R (R Z5724 u96 96) u102 102),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨Z3101,Z6491,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z657 79),Z4418,(R Z7198 u82 82),(R u79 Z657 79)⟩,⟨(R u20 Z1414 20),(R Z5162 u102 102),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2397 u106 106),Z5864,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3257 127),Z6706,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4756,(R Z7349 u94 94),(R (R Z810 u76 76) u96 96)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5412,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),Z6078,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3510,Z6815,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,Z6821,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4784,Z7354,(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z5419,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2645,Z6089,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z211 1),Z3756,Z6934,(R u1 Z211 1)⟩,⟨Z1094,(R Z4948 u76 76),Z7643,Z1094⟩,⟨(R u104 Z2006 104),Z5583,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2902 104),(R (R Z6226 u82 82) u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4060 u76 76),(R Z7071 u94 94),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1299,(R Z5051 u76 76),Z7839,Z1299⟩,⟨(R u44 Z2251 44),(R Z5744 u96 96),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3115,(R Z6519 u94 94),Z3115,Z3115⟩⟩,⟨⟨Z676,Z4438,(R Z7217 u82 82),Z676⟩,⟨(R (R Z1444 u76 76) u84 84),Z5183,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5872,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),Z6713,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,Z6842,(R u1 Z36 1)⟩,⟨Z963,Z4825,Z7396,Z963⟩,⟨(R Z1813 u100 100),(R Z5473 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6123,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨Z267,Z3814,Z6979,Z267⟩,⟨(R u88 Z1161 88),(R Z4975 u76 76),(R Z7688 u94 94),(R u88 Z1161 88)⟩,⟨(R u42 Z2084 42),(R Z5615 u100 100),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2947 113),Z6271,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z455,Z4138,Z7117,Z455⟩,⟨(R (R Z1336 u82 82) u94 94),Z5098,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2318,(R Z5764 u100 100),Z2318,Z2318⟩,⟨(R u127 Z3154 127),Z6558,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z712,(R Z4530 u96 96),(R (R Z7247 u82 82) u94 94),Z712⟩,⟨(R Z1496 u94 94),(R Z5331 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2515 49),(R Z5987 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),(R Z6737 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3633,(R Z6879 u118 118),(R Z87 u82 82)⟩,⟨(R (R u20 Z991 20) u24 24),(R Z4865 u100 100),Z7465,(R (R u20 Z991 20) u24 24)⟩,⟨Z1879,Z5530,Z1879,Z1879⟩,⟨Z2773,Z6156,Z2773,Z2773⟩⟩,⟨⟨(R Z298 u102 102),Z3862,Z7010,(R Z298 u102 102)⟩,⟨Z1242,(R (R Z4993 u76 76) u102 102),(R Z7729 u94 94),Z1242⟩,⟨(R u42 Z2144 42),(R Z5669 u100 100),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3002,Z6336,Z3002,Z3002⟩⟩,⟨⟨Z512,(R Z4278 u102 102),Z7148,Z512⟩,⟨Z1382,(R Z5128 u100 100),Z1382,Z1382⟩,⟨(R u42 Z2349 42),(R Z5787 u100 100),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3200,Z6607,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z742 79),Z4674,(R (R Z7288 u82 82) u118 118),(R u79 Z742 79)⟩,⟨Z1514,(R (R Z5364 u96 96) u102 102),Z1514,Z1514⟩,⟨(R u113 Z2538 113),Z6019,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R Z6761 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3677,(R Z6902 u82 82),Z141⟩,⟨Z1063,(R Z4913 u76 76),(R Z7595 u118 118),Z1063⟩,⟨Z1931,(R Z5548 u100 100),Z1931,Z1931⟩,⟨(R u127 Z2849 127),(R (R Z6190 u82 82) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3986,(R (R Z7042 u82 82) u94 94),(R u79 Z346 79)⟩,⟨Z1282,(R (R Z5017 u76 76) u100 100),Z7763,Z1282⟩,⟨Z2229,(R (R Z5712 u96 96) u100 100),Z2229,Z2229⟩,⟨(R u127 Z3056 127),Z6455,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4350,(R (R Z7177 u82 82) u94 94),(R u15 Z619 15)⟩,⟨(R u20 Z1403 20),(R Z5149 u100 100),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u42 Z2365 42),(R Z5814 u102 102),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 Z3244 63),(R Z6667 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4740 u76 76) u96 96),Z7324,(R u15 Z761 15)⟩,⟨(R Z1627 u24 24),(R Z5386 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2594,Z6051,Z2594,Z2594⟩,⟨Z3462,Z6784,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,(R Z6827 u118 118),(R u65 Z19 65)⟩,⟨(R u20 Z875 20),(R Z4790 u102 102),(R Z7360 u118 118),(R u20 Z875 20)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5427,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2664,(R Z6095 u118 118),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z226 65),Z3762,Z6942,(R u65 Z226 65)⟩,⟨(R u88 Z1105 88),(R Z4952 u76 76),Z7649,(R u88 Z1105 88)⟩,⟨(R u104 Z2013 104),(R Z5587 u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2914 49),(R Z6231 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4078 u76 76) u96 96),(R Z7096 u94 94),(R u1 Z414 1)⟩,⟨Z1303,(R Z5055 u76 76),(R Z7849 u118 118),Z1303⟩,⟨(R u44 (R u42 Z2255 42) 44),(R Z5750 u96 96),(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R Z3121 u108 108),(R (R Z6528 u94 94) u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z690,Z4466,(R (R Z7227 u82 82) u94 94),Z690⟩,⟨Z1452,Z5190,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5958,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),Z6719,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,Z6847,(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R Z4839 u100 100),Z7422,(R Z967 u84 84)⟩,⟨(R u44 Z1820 44),Z5509,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2719 49),(R Z6128 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z272,Z3826,(R Z6988 u94 94),Z272⟩,⟨(R u88 Z1212 88),(R Z4979 u76 76),(R Z7694 u94 94),(R u88 Z1212 88)⟩,⟨(R Z2130 u106 106),(R Z5623 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2956 113),Z6282,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u42 Z475 42),Z4158,(R Z7125 u94 94),(R u42 Z475 42)⟩,⟨Z1341,(R Z5105 u100 100),Z1341,Z1341⟩,⟨Z2328,(R Z5775 u100 100),Z2328,Z2328⟩,⟨(R u127 Z3165 127),(R Z6563 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4550 u96 96),(R Z7253 u82 82),(R Z720 u94 94)⟩,⟨Z1502,Z5337,Z1502,Z1502⟩,⟨(R u113 Z2526 113),Z5992,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,Z6745,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R Z6883 u118 118),(R u1 Z92 1)⟩,⟨Z1023,(R Z4874 u102 102),(R Z7567 u94 94),Z1023⟩,⟨Z1896,(R Z5534 u96 96),Z1896,Z1896⟩,⟨Z2778,(R Z6162 u118 118),Z2778,Z2778⟩⟩,⟨⟨(R u15 Z308 15),Z3873,Z7015,(R u15 Z308 15)⟩,⟨Z1254,(R (R (R Z5002 u76 76) u96 96) u100 100),Z7738,Z1254⟩,⟨(R u44 (R u42 Z2148 42) 44),(R Z5678 u102 102),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨(R Z3012 u106 106),Z6347,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z550 79),Z4298,Z7160,(R u79 Z550 79)⟩,⟨Z1390,Z5136,Z1390,Z1390⟩,⟨(R u42 Z2353 42),(R Z5792 u102 102),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R Z3224 u118 118),Z6618,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z746 79),Z4694,(R (R Z7292 u82 82) u118 118),(R u79 Z746 79)⟩,⟨Z1518,(R Z5371 u96 96),Z1518,Z1518⟩,⟨(R u49 Z2544 49),Z6026,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3394,Z6767,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3684,(R Z6908 u82 82),(R u20 Z160 20)⟩,⟨Z1071,(R Z4919 u76 76),Z7611,Z1071⟩,⟨Z1941,(R Z5555 u102 102),Z1941,Z1941⟩,⟨Z2859,(R Z6195 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z364,Z4002,(R Z7049 u82 82),Z364⟩,⟨Z1287,(R (R Z5021 u76 76) u102 102),Z7767,Z1287⟩,⟨(R Z2237 u108 108),(R (R Z5716 u96 96) u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3063 127),Z6471,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4370,(R Z7185 u82 82),(R u15 Z630 15)⟩,⟨Z1407,(R Z5154 u100 100),Z1407,Z1407⟩,⟨Z2372,Z5853,Z2372,Z2372⟩,⟨(R u127 Z3250 127),Z6691,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4745 u76 76),(R Z7332 u94 94),(R u15 Z765 15)⟩,⟨(R Z1631 u24 24),Z5392,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2608 49),Z6062,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3488,Z6806,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,(R Z6831 u94 94),(R u65 Z24 65)⟩,⟨(R u20 Z922 20),(R Z4803 u100 100),Z7371,(R u20 Z922 20)⟩,⟨Z1787,(R (R Z5454 u96 96) u100 100),Z1787,Z1787⟩,⟨Z2668,(R Z6103 u82 82),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z237 65),Z3767,Z6961,(R u65 Z237 65)⟩,⟨Z1142,(R Z4962 u76 76),Z7663,Z1142⟩,⟨(R u104 Z2066 104),Z5597,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2926 49),(R Z6250 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4100 u76 76),(R Z7107 u94 94),(R u65 Z437 65)⟩,⟨Z1307,(R Z5077 u96 96),Z1307,Z1307⟩,⟨(R u44 Z2259 44),(R (R Z5755 u100 100) u102 102),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u63 Z3125 63),Z6538,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z695,Z4482,(R (R Z7236 u82 82) u118 118),Z695⟩,⟨Z1470,Z5314,Z1470,Z1470⟩,⟨Z2454,(R Z5964 u82 82),Z2454,Z2454⟩,⟨(R u63 Z3271 63),Z6723,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,Z6855,(R u1 Z44 1)⟩,⟨(R u20 Z974 20),(R Z4855 u96 96),(R Z7440 u94 94),(R u20 Z974 20)⟩,⟨(R u44 Z1827 44),Z5515,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2744 113),Z6135,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z281,Z3830,Z6993,Z281⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R Z4985 u76 76),(R Z7708 u94 94),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2135,(R Z5655 u96 96),Z2135,Z2135⟩,⟨Z2978,Z6291,Z2978,Z2978⟩⟩,⟨⟨Z491,Z4186,Z7131,Z491⟩,⟨Z1356,Z5112,Z1356,Z1356⟩,⟨Z2338,(R Z5779 u100 100),Z2338,Z2338⟩,⟨Z3182,Z6579,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z726 15),(R Z4586 u100 100),(R Z7262 u82 82),(R u15 Z726 15)⟩,⟨Z1506,(R Z5341 u96 96),Z1506,Z1506⟩,⟨(R u113 Z2530 113),Z5999,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,(R Z6751 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R Z6890 u94 94),(R u65 Z117 65)⟩,⟨Z1046,(R Z4905 u76 76),(R Z7578 u94 94),Z1046⟩,⟨Z1913,(R Z5539 u96 96),Z1913,Z1913⟩,⟨(R u63 Z2815 63),Z6168,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3878,Z7031,(R u79 Z328 79)⟩,⟨Z1260,(R (R Z5008 u76 76) u96 96),Z7744,Z1260⟩,⟨(R u44 (R u42 Z2152 42) 44),Z5700,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R Z3017 u106 106),Z6410,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4310,(R Z7168 u118 118),(R u79 Z557 79)⟩,⟨Z1395,(R Z5140 u96 96),Z1395,Z1395⟩,⟨Z2357,(R Z5803 u102 102),Z2357,Z2357⟩,⟨(R (R Z3228 u94 94) u118 118),Z6627,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z750 79),Z4718,Z7299,(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5376 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),Z6031,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3418,Z6773,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3706,(R Z6914 u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨Z1076,(R Z4939 u76 76),Z7631,Z1076⟩,⟨(R Z1945 u40 40),Z5564,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2881 u24 24),(R Z6202 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4018,Z7056,(R (R Z379 u24 24) u40 40)⟩,⟨Z1291,(R (R Z5026 u76 76) u102 102),(R Z7794 u118 118),Z1291⟩,⟨(R u44 (R u42 Z2243 42) 44),(R (R Z5721 u96 96) u102 102),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u44 Z3091 44),(R Z6486 u118 118),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z647 79),Z4414,(R (R Z7191 u82 82) u94 94),(R u79 Z647 79)⟩,⟨(R u20 Z1411 20),(R Z5159 u102 102),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2390,Z5860,Z2390,Z2390⟩,⟨(R u127 Z3254 127),Z6700,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4749 u76 76),(R Z7341 u118 118),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5408,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),Z6068,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,Z6810,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3559,(R (R Z6837 u94 94) u118 118),(R u65 Z29 65)⟩,⟨Z935,(R Z4817 u102 102),Z7387,Z935⟩,⟨Z1808,(R Z5463 u96 96),Z1808,Z1808⟩,⟨(R Z2695 u84 84),Z6110,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z247,Z3774,Z6972,Z247⟩,⟨(R Z1154 u24 24),(R (R Z4968 u76 76) u96 96),(R Z7683 u118 118),(R Z1154 u24 24)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z5606 u96 96),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u49 Z2932 49),Z6260,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4118 u76 76),Z7112,(R u65 Z447 65)⟩,⟨Z1318,Z5086,Z1318,Z1318⟩,⟨(R u44 Z2267 44),(R (R Z5759 u100 100) u102 102),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R u63 Z3140 63),Z6547,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z704,Z4506,(R (R Z7240 u82 82) u94 94),Z704⟩,⟨Z1492,Z5327,Z1492,Z1492⟩,⟨(R Z2503 u108 108),Z5978,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3291 127),(R Z6731 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R Z6861 u118 118),(R u65 Z65 65)⟩,⟨(R u20 Z984 20),(R Z4860 u100 100),Z7450,(R u20 Z984 20)⟩,⟨Z1834,(R Z5523 u102 102),Z1834,Z1834⟩,⟨Z2767,Z6140,Z2767,Z2767⟩⟩,⟨⟨Z294,Z3854,(R Z6999 u118 118),Z294⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R Z4989 u76 76),(R (R Z7721 u94 94) u118 118),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨(R u44 (R u42 Z2140 42) 44),(R Z5661 u96 96),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨Z2987,Z6310,Z2987,Z2987⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4266,Z7136,(R (R Z508 u76 76) u106 106)⟩,⟨Z1371,(R Z5116 u96 96),Z1371,Z1371⟩,⟨Z2344,(R Z5783 u100 100),Z2344,Z2344⟩,⟨Z3196,(R Z6594 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z734 15),Z4630,(R (R Z7270 u82 82) u118 118),(R u15 Z734 15)⟩,⟨Z1510,(R Z5354 u102 102),Z1510,Z1510⟩,⟨(R u113 Z2534 113),Z6014,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3353,(R Z6755 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3668,Z6898,(R u65 Z128 65)⟩,⟨Z1053,(R Z4909 u76 76),Z7589,Z1053⟩,⟨(R Z1922 u102 102),(R Z5543 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2840 127),(R Z6176 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3882,(R Z7036 u118 118),(R u79 Z340 79)⟩,⟨Z1267,(R (R (R Z5012 u76 76) u100 100) u102 102),Z7755,Z1267⟩,⟨(R u42 Z2156 42),Z5707,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3045 127),(R Z6444 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4326 u96 96),(R Z7172 u118 118),(R u44 Z581 44)⟩,⟨(R u20 Z1399 20),(R Z5145 u96 96),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u42 Z2361 42),(R Z5810 u102 102),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3237 63),Z6660,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4736 u76 76),(R Z7305 u118 118),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5380 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),Z6038,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,Z6778,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3739,(R Z6921 u94 94),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1084,(R (R Z4943 u76 76) u102 102),(R Z7639 u94 94),Z1084⟩,⟨Z1977,Z5577,Z1977,Z1977⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6218 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z392 104),Z4042,Z7064,(R u104 Z392 104)⟩,⟨Z1295,(R Z5043 u76 76),(R Z7815 u118 118),Z1295⟩,⟨(R u44 Z2247 44),(R Z5731 u96 96),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3106,(R Z6494 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z658 79),Z4419,(R Z7199 u82 82),(R u79 Z658 79)⟩,⟨Z1424,(R Z5163 u102 102),Z1424,Z1424⟩,⟨(R Z2398 u102 102),Z5865,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3258 127),Z6707,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z811,(R Z4757 u96 96),(R Z7350 u94 94),Z811⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5413,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),Z6079,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3512,Z6817,Z3512,Z3512⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35852 ok35852)
