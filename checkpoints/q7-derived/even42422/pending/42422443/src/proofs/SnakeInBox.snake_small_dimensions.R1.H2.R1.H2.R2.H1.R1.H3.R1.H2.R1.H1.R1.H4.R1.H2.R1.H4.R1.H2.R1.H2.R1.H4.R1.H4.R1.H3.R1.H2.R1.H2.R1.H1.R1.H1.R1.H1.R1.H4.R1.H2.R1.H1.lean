import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s26417 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123154966773776) (lf 57349) (lf 57349)) (node (lf 129754989961386) (lf 1004396184519131144) (lf 129754989961386) (lf 129754989961386)) (node (lf 119311307415701) (lf 1099000918181838922) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153056760913527000) (lf 936852082760745020) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 9887652997285959254020) (lf 117659287601196) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362543159) (lf 129755190755340) (lf 4362543159) (lf 4362543159)) (node (lf 1827031) (lf 7969795155348894924808) (lf 1827031) (lf 1827031)) (lf 8658067521)) (node (node (lf 5838921751) (lf 8265006130714777223212) (lf 5838921751) (lf 5838921751)) (node (lf 869299194305118368) (lf 936853737262678058) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1621357445551800420) (lf 1044953867785797644) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3391803)) (node (node (lf 1564815) (lf 9298239982621621616704) (lf 1564815) (lf 1564815)) (node (lf 1712209) (lf 103360469106748) (lf 1712209) (lf 1712209)) (node (lf 7584161873) (lf 6936804525309719674918) (lf 7584161873) (lf 7584161873)) (lf 3309929))) (node (node (node (lf 73733) (lf 102265050841116) (lf 73733) (lf 73733)) (node (lf 7583686673) (lf 972882532000006152) (lf 7583686673) (lf 7583686673)) (node (lf 8191327264458147414166) (lf 115455097012306) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846250203) (lf 9003056050843736145988) (lf 16846250203) (lf 16846250203))) (node (node (lf 1187857) (lf 1490998) (lf 1187857) (lf 1187857)) (node (lf 102816351084699) (lf 882786897200971796) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 972852292477452296) (lf 843877) (lf 843877)) (lf 3219847)) (node (node (lf 10330573028833030733832) (lf 8855419034664868462636) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1468229559387799623) (lf 1004410480989077554) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 15906726059) (lf 6936804515414115024916) (lf 15906726059) (lf 15906726059)) (lf 3162439)) (node (node (lf 15100813457) (lf 138553095848026) (lf 15100813457) (lf 15100813457)) (node (lf 16174948497) (lf 1004418178778546244) (lf 16174948497) (lf 16174948497)) (node (lf 7852679251) (lf 8560118010396182773810) (lf 7852679251) (lf 7852679251)) (lf 3309941))) (node (node (node (lf 9597689991) (lf 7822284264148849655836) (lf 9597689991) (lf 9597689991)) (node (lf 133053122240658) (lf 122606686879756) (lf 133053122240658) (lf 133053122240658)) (node (lf 51133398278219) (lf 1098997069152944216) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719085) (lf 1044953867785830488) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3422724115) (lf 119859653066816) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311917) (lf 1044957719029415956) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258181) (lf 828755793682972684) (lf 7047258181) (lf 7047258181)) (lf 3490073)) (node (node (lf 51129505521677) (lf 8265096208204882935862) (lf 51129505521677) (lf 51129505521677)) (node (lf 1486246157188947978) (lf 1062954527366152242) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 132507057873069) (lf 846758099980615700) (lf 132507057873069) (lf 132507057873069)) (lf 3178833)) (node (node (lf 10994736874783114616842) (lf 9298239990318203011150) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 981902380739747986) (lf 1004413780866187334) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16443662549) (lf 8560136028093227171896) (lf 16443662549) (lf 16443662549)) (lf 85771570872336))) (node (node (node (lf 9664798852) (lf 8855392004271011168284) (lf 9664798852) (lf 9664798852)) (node (lf 958485) (lf 111063492804620) (lf 958485) (lf 958485)) (node (lf 68725718605853) (lf 1099005867393450088) (lf 68725718605853) (lf 68725718605853)) (lf 2105567)) (node (node (lf 237589) (lf 131955623329876) (lf 237589) (lf 237589)) (node (lf 1135012671898730652) (lf 1004417077253636134) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7449944167) (lf 972878680487821324) (lf 7449944167) (lf 7449944167)) (lf 3326245)) (node (node (lf 221207) (lf 117660629778496) (lf 221207) (lf 221207)) (node (lf 1695823) (lf 1062972119954849848) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 9002947938064399990804) (lf 7449731119) (lf 7449731119)) (lf 3244381)) (node (node (lf 7315234859) (lf 9298167939321234718810) (lf 7315234859) (lf 7315234859)) (node (lf 64327672078421) (lf 936859779543466058) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577896681) (lf 9002920936257845018680) (lf 16577896681) (lf 16577896681)) (lf 7084324422609508073488)))) (node (node (node (node (lf 155655) (lf 8043708236831480463376) (lf 155655) (lf 155655)) (node (lf 96218744414351) (lf 860290892048072712) (lf 96218744414351) (lf 96218744414351)) (node (lf 972894631594852500) (lf 1004421478118785104) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153056760108089528) (lf 7674737355146901635140) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 5301723147) (lf 138550008840236) (lf 5301723147) (lf 5301723147)) (node (lf 12953526455) (lf 134155384815628) (lf 12953526455) (lf 12953526455)) (node (lf 53332555800609) (lf 7453313342881852227592) (lf 53332555800609) (lf 53332555800609)) (lf 2105597)) (node (node (lf 14429642887) (lf 117659287601196) (lf 14429642887) (lf 14429642887)) (node (lf 1613893) (lf 1004421475568648234) (lf 1613893) (lf 1613893)) (node (lf 197919610052708) (lf 1099008059235991564) (lf 197919610052708) (lf 197919610052708)) (lf 3350935)) (node (node (lf 270365) (lf 123159127523406) (lf 270365) (lf 270365)) (node (lf 62128917192721) (lf 1099000917242314812) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107217) (lf 7674728331454972461094) (lf 132507192107217) (lf 132507192107217)) (lf 3244397))) (node (node (node (lf 4630618117) (lf 117658213859356) (lf 4630618117) (lf 4630618117)) (node (lf 7583834129) (lf 1044940126038065160) (lf 7583834129) (lf 7583834129)) (node (lf 1777753) (lf 1062964968028889170) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 972886377337913414) (lf 2072701) (lf 2072701))) (node (node (lf 44531361882121) (lf 123157516910646) (lf 44531361882121) (lf 44531361882121)) (node (lf 9224227824150619963546) (lf 909808494965243924) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 9003074032256896827400) (lf 942187) (lf 942187)) (lf 3318163)) (node (node (lf 6107389979) (lf 105564793733166) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504854511622) (lf 1004413779524010034) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16846250155) (lf 7674674278363839266836) (lf 16846250155) (lf 16846250155)) (lf 3293511)) (node (node (lf 56628003266567) (lf 7896161339924160348238) (lf 56628003266567) (lf 56628003266567)) (node (lf 50033618231379) (lf 122608700588100) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 7969876243231931924530) (lf 16443662547) (lf 16443662547)) (lf 3219847))) (node (node (node (lf 11208351879) (lf 113260167282716) (lf 11208351879) (lf 11208351879)) (node (lf 3825623061) (lf 105015306240012) (lf 3825623061) (lf 3825623061)) (node (lf 138003407855771) (lf 127550328922204) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975724) (lf 1099005860212703324) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5570453523) (lf 1687630) (lf 5570453523) (lf 5570453523)) (node (lf 106115557187757) (lf 1098959680724000788) (lf 106115557187757) (lf 106115557187757)) (node (lf 893029) (lf 936842186350477324) (lf 893029) (lf 893029)) (lf 3490077)) (node (node (lf 51131384569869) (lf 8265006138411358617658) (lf 51131384569869) (lf 51131384569869)) (node (lf 129207314800843) (lf 1099000916571226162) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177957) (lf 7969876226739257507860) (lf 16175177957) (lf 16175177957)) (lf 3293521)) (node (node (lf 129204361732267) (lf 8265123246295321624660) (lf 129204361732267) (lf 129204361732267)) (node (lf 1744981) (lf 1004421477447696454) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 7453367412465659838520) (lf 139104664461525) (lf 139104664461525)) (lf 95667175669776))) (node (node (node (lf 5033271307) (lf 8265123215508996046876) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730989123407855638) (lf 114355585286156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718556701) (lf 828737101985054728) (lf 68725718556701) (lf 68725718556701)) (lf 2056415)) (node (node (lf 117108525670547) (lf 131956428636256) (lf 117108525670547) (lf 117108525670547)) (node (lf 532543) (lf 1062972118746890278) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 1098979471933243404) (lf 6912794663) (lf 6912794663)) (lf 3195179)) (node (node (lf 1319067) (lf 138551351017536) (lf 1319067) (lf 1319067)) (node (lf 100949364644900102929432590) (lf 882808887433527356) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194287) (lf 972858889547218964) (lf 16175194287) (lf 16175194287)) (lf 3318163)) (node (node (lf 59926403964941) (lf 122608700391487) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327403610133) (lf 972888583004946506) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577798329) (lf 7969939296925250109496) (lf 16577798329) (lf 16577798329)) (lf 7084333429808762830864)))) (node (node (node (node (lf 1138821) (lf 9298113855443775946768) (lf 1138821) (lf 1138821)) (node (lf 1071961176664260774) (lf 891817738707189768) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 1044949469739343952) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 7969939303522319876164) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956871) (lf 1425454) (lf 9731956871) (lf 9731956871)) (node (lf 94905178124558541550665754) (lf 860280997248581652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095471648) (lf 828737104401334280) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 2105585)) (node (node (lf 5972860937) (lf 138550008840236) (lf 5972860937) (lf 5972860937)) (node (lf 1459221260487139332) (lf 1044957720505810986) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1925227) (lf 6789203541226405904404) (lf 1925227) (lf 1925227)) (lf 3506497)) (node (node (lf 532513) (lf 123159530176596) (lf 532513) (lf 532513)) (node (lf 1513271053890756624) (lf 909834889686761540) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 141303419347153) (lf 6789203553321033809962) (lf 141303419347153) (lf 141303419347153)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 138548935098396) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 1062924286098661384) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 118760074346584) (lf 6510288981) (lf 6510288981)) (node (lf 68727329235005) (lf 9002956978249003581520) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 114908697059465) (lf 1523770) (lf 114908697059465) (lf 114908697059465)) (node (lf 35738222026781) (lf 945837291984273428) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 882786895388639244) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 14698127515) (lf 131953073193006) (lf 14698127515) (lf 14698127515)) (node (lf 126458200178887) (lf 1004418177570586674) (lf 126458200178887) (lf 126458200178887)) (node (lf 68727060930605) (lf 8707691946493453205524) (lf 68727060930605) (lf 68727060930605)) (lf 3244363)) (node (node (lf 100617059360903) (lf 9298113889528636407886) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512451469814947858) (lf 1062957277017636932) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16846315731) (lf 7969930286427460468786) (lf 16846315731) (lf 16846315731)) (lf 3441021))) (node (node (node (lf 13356032135) (lf 123155772080156) (lf 13356032135) (lf 13356032135)) (node (lf 958515) (lf 105015977410572) (lf 958515) (lf 958515)) (node (lf 1126021967331868826) (lf 129757338239068) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1139548161054703804)) (node (node (lf 14161191059) (lf 1835104) (lf 14161191059) (lf 14161191059)) (node (lf 139100906021037) (lf 860285396503117862) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906709733) (lf 1098971775351734284) (lf 15906709733) (lf 15906709733)) (lf 3440927)) (node (node (lf 103914386186389) (lf 123157785346106) (lf 103914386186389) (lf 103914386186389)) (node (lf 15906463941) (lf 1004411580903374904) (lf 15906463941) (lf 15906463941)) (node (lf 16175177901) (lf 7969885233938512265236) (lf 16175177901) (lf 16175177901)) (lf 3227987)) (node (node (lf 837765199746654346) (lf 9298167936022699835476) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 48933972369429) (lf 1044943972181205062) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023655) (lf 882806688208945208) (lf 2023655) (lf 2023655)) (lf 1179664))) (node (node (node (lf 13624369291) (lf 9298167905236374257692) (lf 13624369291) (lf 13624369291)) (node (lf 135802102669479) (lf 118760074313740) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839492372788973043740) (lf 6789068426640514777096) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2023615)) (node (node (lf 116558702747794) (lf 6862972516317008347180) (lf 116558702747794) (lf 116558702747794)) (node (lf 1581247) (lf 1004400584847409194) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 972880879511109644) (lf 15638257831) (lf 15638257831)) (lf 3211569)) (node (node (lf 1826977) (lf 8043735284817523802176) (lf 1826977) (lf 1826977)) (node (lf 131405532717255) (lf 909830485197799484) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 1044916484390486036) (lf 16040911023) (lf 16040911023)) (lf 3473761)) (node (node (lf 7315234829) (lf 105012487356424) (lf 7315234829) (lf 7315234829)) (node (lf 64327135043605) (lf 122609103241290) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985273) (lf 8707836081472738623544) (lf 17248985273) (lf 17248985273)) (lf 102264245534736)))) (node (node (node (node (lf 1204363) (lf 8855446040869469945872) (lf 1204363) (lf 1204363)) (node (lf 3154485265) (lf 1004413776705437704) (lf 3154485265) (lf 3154485265)) (node (lf 119311441748167) (lf 1098992666073096272) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599003) (lf 9002983993249698086980) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222791) (lf 131953073193006) (lf 11745222791) (lf 11745222791)) (node (lf 138001394393267) (lf 1004403881905946644) (lf 138001394393267) (lf 138001394393267)) (node (lf 1013431976446263456) (lf 8707773004689676255240) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 17248952513)) (node (node (lf 10330573015638220111880) (lf 9298113870836938735660) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 15369543813) (lf 860288695843356722) (lf 15369543813) (lf 15369543813)) (node (lf 7181262891) (lf 7674647256766074994708) (lf 7181262891) (lf 7181262891)) (lf 3227973)) (node (node (lf 10805813393) (lf 123159664394326) (lf 10805813393) (lf 10805813393)) (node (lf 123709085573265) (lf 936856481008582724) (lf 123709085573265) (lf 123709085573265)) (node (lf 1153054011731837136) (lf 8707836073776157229098) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3178869))) (node (node (node (lf 1105927) (lf 7084387479601361141788) (lf 1105927) (lf 1105927)) (node (lf 11289920815357227327506) (lf 105013292728332) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 15101272279) (lf 1044957723592818776) (lf 15101272279) (lf 15101272279)) (node (lf 114852675792886373586534460) (lf 972892974407680082) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 114358941237384) (lf 138550948364346) (lf 114358941237384) (lf 114358941237384)) (node (lf 68723570860061) (lf 1004421474092253204) (lf 68723570860061) (lf 68723570860061)) (node (lf 133056612319460) (lf 81370034634764) (lf 133056612319460) (lf 133056612319460)) (lf 3293453)) (node (node (lf 14698373275) (lf 102266795671606) (lf 14698373275) (lf 14698373275)) (node (lf 1035945575865442438) (lf 97862910967858) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13429788191944845590572) (lf 7453331363877431509012) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3440975)) (node (node (lf 126455515504774) (lf 8265123242996786741326) (lf 126455515504774) (lf 126455515504774)) (node (lf 118211795902611) (lf 1098986069003329604) (lf 118211795902611) (lf 118211795902611)) (node (lf 2007157) (lf 9003056040948131495986) (lf 2007157) (lf 2007157)) (lf 3383707))) (node (node (node (lf 79174032212100) (lf 8265069172313467502620) (lf 79174032212100) (lf 79174032212100)) (node (lf 958521) (lf 122608700391436) (lf 958521) (lf 958521)) (node (lf 68725987057755) (lf 1062977062656868447) (lf 68725987057755) (lf 68725987057755)) (lf 115457138689183988937637950)) (node (node (lf 14161240211) (lf 123159127523406) (lf 14161240211) (lf 14161240211)) (node (lf 139101174472861) (lf 1004406082137194534) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906676933) (lf 1098976173398310924) (lf 15906676933) (lf 15906676933)) (lf 3178789)) (node (node (lf 103364630364308) (lf 8855446063959214129210) (lf 103364630364308) (lf 103364630364308)) (node (lf 129756332376260) (lf 972882535221231672) (lf 129756332376260) (lf 129756332376260)) (node (lf 9298240007368016167084) (lf 7969930269934786052116) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3211609)) (node (node (lf 1053944579064422538) (lf 8855446079352376918102) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327135158341) (lf 1062972120894373958) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 7969885253729721565240) (lf 16577880247) (lf 16577880247)) (lf 123154966773776))) (node (node (node (lf 80999653353768227677749252) (lf 105564659515436) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076653869361651925142) (lf 14966030348) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 8707529810309797806088) (lf 778327) (lf 778327)) (lf 9445859000902036996286)) (node (node (lf 1237015) (lf 9297942734051098345516) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 1004410480452206634) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 114355383959564) (lf 16577781927) (lf 16577781927)) (lf 3424565)) (node (node (lf 1826971) (lf 8265123235300205346880) (lf 1826971) (lf 1826971)) (node (lf 8191291231262545068174) (lf 1004418178241675324) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211049) (lf 9003056024455457079316) (lf 7584211049) (lf 7584211049)) (lf 3162467)) (node (node (lf 12617883818) (lf 666607518017028104) (lf 12617883818) (lf 12617883818)) (node (lf 134704470319301) (lf 1062960575552520266) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248887001) (lf 1098979471933538360) (lf 17248887001) (lf 17248887001)) (lf 113259361976336))))) (node (node (node (node (node (lf 90117) (lf 131951059927056) (lf 90117) (lf 90117)) (node (lf 15839232173) (lf 860285394489851912) (lf 15839232173) (lf 15839232173)) (node (lf 134704738771093) (lf 945870277333106768) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153056760913526968) (lf 972880879779774524) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 9887652997286160605188) (lf 119858310889516) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 466999) (lf 129749620613132) (lf 466999) (lf 466999)) (node (lf 1827023) (lf 9002812823478508863496) (lf 1827023) (lf 1827023)) (lf 8657969249)) (node (node (lf 12282159251) (lf 8855301941074556616748) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231151800) (lf 936842187357421610) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1621357445551800420) (lf 1062968266563715084) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3440955)) (node (node (lf 1826959) (lf 116562057658446) (lf 1826959) (lf 1826959)) (node (lf 62128917192783) (lf 122608163717180) (lf 62128917192783) (lf 62128917192783)) (node (lf 8657969233) (lf 7231952430489609371686) (lf 8657969233) (lf 8657969233)) (lf 3342697))) (node (node (node (lf 4630585349) (lf 105563585773596) (lf 4630585349) (lf 4630585349)) (node (lf 4362444817) (lf 972852292678778888) (lf 4362444817) (lf 4362444817)) (node (lf 9076798002144061571222) (lf 122609640112210) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250171) (lf 9003074065242245660740) (lf 16846250171) (lf 16846250171))) (node (node (lf 1140973581) (lf 113261912113206) (lf 1140973581) (lf 1140973581)) (node (lf 138001260109995) (lf 1004410478975811604) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 8707836055084459556872) (lf 876645) (lf 876645)) (lf 3252619)) (node (node (lf 1269787) (lf 9298140892434703007788) (lf 1269787) (lf 1269787)) (node (lf 1468220762757849094) (lf 891817741525762098) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16040943819) (lf 7231952420594004721684) (lf 16040943819) (lf 16040943819)) (lf 3211591)) (node (node (lf 15101075617) (lf 131956428636256) (lf 15101075617) (lf 15101075617)) (node (lf 132506252353681) (lf 972885278027612228) (lf 132506252353681) (lf 132506252353681)) (node (lf 7718199347) (lf 8707691962986127622194) (lf 7718199347) (lf 7718199347)) (lf 3252619))) (node (node (node (lf 10134560903) (lf 8043645193033766928412) (lf 10134560903) (lf 10134560903)) (node (lf 133053390676114) (lf 105014769303564) (lf 133053390676114) (lf 133053390676114)) (node (lf 51133398278171) (lf 1098997064119607384) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304224719037) (lf 1062968266563747928) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5570207763) (lf 123158187999296) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311901) (lf 1062954525352886292) (lf 68723839311901) (lf 68723839311901)) (node (lf 860261) (lf 846770192460890124) (lf 860261) (lf 860261)) (lf 3375389)) (node (node (lf 33537050976269) (lf 8265105215404137693238) (lf 33537050976269) (lf 33537050976269)) (node (lf 12175328519692063694858) (lf 1062972119552196658) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16980484331) (lf 8560136008302017871892) (lf 16980484331) (lf 16980484331)) (lf 3211601)) (node (node (lf 10994736881380184383498) (lf 8043744303011894837332) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1089988771796639890) (lf 936857580520210502) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16980549861) (lf 8707709980683172020280) (lf 16980549861) (lf 16980549861)) (lf 7822122127965194256400))) (node (node (node (lf 1138699) (lf 9298113862040845713436) (lf 1138699) (lf 1138699)) (node (lf 11363716799950966112276) (lf 111057050353676) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 68725987057749) (lf 1099008059235991647) (lf 68725987057749) (lf 68725987057749)) (lf 2105535)) (node (node (lf 5704491029) (lf 138552693194836) (lf 5704491029) (lf 5704491029)) (node (lf 9298023808194401632412) (lf 1004418176765280294) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7986815079) (lf 101161244229644) (lf 7986815079) (lf 7986815079)) (lf 3162407)) (node (node (lf 778267) (lf 119859653066816) (lf 778267) (lf 778267)) (node (lf 44535523139655) (lf 1098979471933562936) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194347) (lf 7969939277134040809492) (lf 16175194347) (lf 16175194347)) (lf 3277149)) (node (node (lf 4094009387) (lf 9298240000213807661152) (lf 4094009387) (lf 4094009387)) (node (lf 51133264076821) (lf 1004417079669555274) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577896665) (lf 7969930289725995352120) (lf 16577896665) (lf 16577896665)) (lf 94567664025616)))) (node (node (node (node (lf 155659) (lf 8855364976076177129488) (lf 155659) (lf 155659)) (node (lf 131403384971431) (lf 882810539452432392) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098997070630109332) (lf 114355585384528) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1153055660596461752) (lf 936856480807256132) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 5301723143) (lf 100067235512366) (lf 5301723143) (lf 5301723143)) (node (lf 12886417590) (lf 860278798225293332) (lf 12886417590) (lf 12886417590)) (node (lf 106390194929471084095537232) (lf 7674674271766769500168) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 17249050865)) (node (node (lf 14429905047) (lf 119858310889516) (lf 14429905047) (lf 14429905047)) (node (lf 178127595274309) (lf 93464864456746) (lf 178127595274309) (lf 178127595274309)) (node (lf 16175145191) (lf 8707610881700160389140) (lf 16175145191) (lf 16175145191)) (lf 3375425)) (node (node (lf 2214830097) (lf 131955220676686) (lf 2214830097) (lf 2214830097)) (node (lf 1513271053890756686) (lf 891820491177246788) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507192074449) (lf 8560172046994641551398) (lf 132507192074449) (lf 132507192074449)) (lf 3260781))) (node (node (node (lf 172037) (lf 119857237147676) (lf 172037) (lf 172037)) (node (lf 1369129474180087824) (lf 1044909887320743944) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 53332287348821) (lf 1062972121699680338) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727732084829) (lf 8560262138778398425162) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 2214731789) (lf 131953610063926) (lf 2214731789) (lf 2214731789)) (node (lf 9224227823600260169882) (lf 1004413777510744084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1594336947366314084) (lf 765693303332175884) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3326211)) (node (node (lf 10537361555) (lf 8265006131814288850990) (lf 10537361555) (lf 10537361555)) (node (lf 127008023109831) (lf 936853737799548978) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 7748461254658811691028) (lf 15772246187) (lf 15772246187)) (lf 3342663)) (node (node (lf 1324114369164197927) (lf 8043735292514105196622) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 50033618214931) (lf 1044942878508122180) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662515) (lf 9002893911361545863218) (lf 16443662515) (lf 16443662515)) (lf 3375485))) (node (node (node (lf 13355835527) (lf 116558702215196) (lf 13355835527) (lf 13355835527)) (node (lf 7852204083) (lf 97862910623756) (lf 7852204083) (lf 7852204083)) (node (lf 138003407790235) (lf 127558314950748) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872513900345131196) (lf 9003074085033454960744) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10134659219) (lf 1736788) (lf 10134659219) (lf 10134659219)) (node (lf 106115557187741) (lf 1098959680724262932) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564549) (lf 972870983906312204) (lf 7852564549) (lf 7852564549)) (lf 3522845)) (node (node (lf 85835946946058649289785356) (lf 116560715481146) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1053962173398212746) (lf 860290895269298232) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507057823917) (lf 882786896999645204) (lf 132507057823917) (lf 132507057823917)) (lf 3342673)) (node (node (lf 129205167038635) (lf 8855419056655101018196) (lf 129205167038635) (lf 129205167038635)) (node (lf 51133264076883) (lf 108858027245638) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135041812513980628) (lf 7674728341350577111096) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 100065222246416))) (node (node (node (lf 5033517067) (lf 8855419025868775440412) (lf 5033517067) (lf 5033517067)) (node (lf 101717107957927) (lf 122609505796108) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492374438441861204) (lf 972852292208394248) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2056383)) (node (node (lf 117108525670533) (lf 138553498501216) (lf 117108525670533) (lf 117108525670533)) (node (lf 516155) (lf 1098983323579875366) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 891816085010481164) (lf 16040927463) (lf 16040927463)) (lf 3309867)) (node (node (lf 1319063) (lf 8043708263219759530048) (lf 1319063) (lf 1319063)) (node (lf 114912858300615) (lf 1004410481660166204) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943823) (lf 8560262109091584475156) (lf 16040943823) (lf 16040943823)) (lf 3375457)) (node (node (lf 499757) (lf 107764958093380) (lf 499757) (lf 499757)) (node (lf 64327672045637) (lf 972888576562495562) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577667257) (lf 9002956965054864048184) (lf 16577667257) (lf 16577667257)) (lf 95667175669776)))) (node (node (node (node (lf 1204357) (lf 8265105194513416765456) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260750) (lf 1004411577682149384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587207) (lf 1062963874087403600) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255135803) (lf 945863680062013508) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745239183) (lf 113261375242286) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124558541550600218) (lf 1004396185324437524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471083827036192) (lf 8707691939896383438856) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 2105569)) (node (node (lf 5973155861) (lf 7896161321232462676012) (lf 5973155861) (lf 5973155861)) (node (lf 1459221260487139332) (lf 1062954526829281322) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7315742795) (lf 6936777493816350752788) (lf 7315742795) (lf 7315742795)) (lf 3547567)) (node (node (lf 794657) (lf 131955623329876) (lf 794657) (lf 794657)) (node (lf 15101206735) (lf 909834883244310596) (lf 15101206735) (lf 15101206735)) (node (lf 9445818464107210014928) (lf 7231952432688632627242) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3457393))) (node (node (node (lf 13221568645) (lf 94568469331996) (lf 13221568645) (lf 13221568645)) (node (lf 3959873587) (lf 1062972116733624328) (lf 3959873587) (lf 3959873587)) (node (lf 1549291054346977364) (lf 118753631895640) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 114852675792889672658419772) (lf 8560262142076933308496) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 114909770817673) (lf 116560715481146) (lf 114909770817673) (lf 114909770817673)) (node (lf 68723839311931) (lf 1004418175557320724) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 936830091722391564) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 12550627475) (lf 8855364992568851546158) (lf 12550627475) (lf 12550627475)) (node (lf 117661570228358) (lf 972882534818578482) (lf 117661570228358) (lf 117661570228358)) (node (lf 13429788193594314408036) (lf 9002839851673342902292) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260747)) (node (node (lf 127005875364007) (lf 8043744299713359953998) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512453668838203410) (lf 1062957271447494724) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16846315699) (lf 9002947954557074407474) (lf 16846315699) (lf 16846315699)) (lf 3506557))) (node (node (node (lf 1122313) (lf 131951865233436) (lf 1122313) (lf 1122313)) (node (lf 7852154901) (lf 103360468844556) (lf 7852154901) (lf 7852154901)) (node (lf 1126021967331803290) (lf 134148203995228) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1153060609204256956)) (node (node (lf 12013723795) (lf 1966192) (lf 12013723795) (lf 12013723795)) (node (lf 139100906021021) (lf 1004400584578973734) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443580645) (lf 828760191729549324) (lf 16443580645) (lf 16443580645)) (lf 3473695)) (node (node (lf 103914654638229) (lf 8043735281518988918842) (lf 103914654638229) (lf 103914654638229)) (node (lf 15906513093) (lf 1004413779926663224) (lf 15906513093) (lf 15906513093)) (node (lf 16980484325) (lf 9002902902068126203924) (lf 16980484325) (lf 16980484325)) (lf 3277139)) (node (node (lf 1053944579064430763) (lf 8265123247394833252438) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 51132995625029) (lf 1044957722384859206) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023639) (lf 8560172056890246201400) (lf 2023639) (lf 2023639)) (lf 113259361976336))) (node (node (node (lf 13624500363) (lf 95669054717996) (lf 13624500363) (lf 13624500363)) (node (lf 100617327796375) (lf 118753631862796) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 6936642379230459625480) (lf 1826911) (lf 1826911)) (lf 1958111)) (node (node (lf 116558232961156) (lf 7084333445201925619756) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564859) (lf 1004403883382341674) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 1062952873400696844) (lf 16040911047) (lf 16040911047)) (lf 3244337)) (node (node (lf 1269911) (lf 8265096213702441074752) (lf 1269911) (lf 1269911)) (node (lf 113813078204559) (lf 1004413780195098684) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 1062930883168403476) (lf 16040714415) (lf 16040714415)) (lf 3490145)) (node (node (lf 4094009357) (lf 74773166129160) (lf 4094009357) (lf 4094009357)) (node (lf 119311307530437) (lf 1044946177043005514) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443580633) (lf 9002983986652628320312) (lf 16443580633) (lf 16443580633)) (lf 105562780467216)))) (node (node (node (node (lf 80273610948740) (lf 94568469331996) (lf 80273610948740) (lf 80273610948740)) (node (lf 7583686701) (lf 936853734980976648) (lf 7583686701) (lf 7583686701)) (node (lf 135804250415315) (lf 1099000918584492112) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980598971) (lf 1044942872669552708) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706439) (lf 138550143057966) (lf 13892706439) (lf 13892706439)) (node (lf 103916399583387) (lf 846758100181942292) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153045214564909216) (lf 7969939270536971042824) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 17248821441)) (node (node (lf 10330573028833030750228) (lf 8043744281021662281772) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 125358554259588) (lf 1004403883919212594) (lf 125358554259588) (lf 125358554259588)) (node (lf 16040960235) (lf 7969795161945964691476) (lf 16040960235) (lf 16040960235)) (lf 3260741)) (node (node (lf 12953329821) (lf 138552827412566) (lf 12953329821) (lf 12953329821)) (node (lf 132505178595473) (lf 1004417079266902084) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153054011731804368) (lf 6936804531906789441586) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3195253))) (node (node (node (lf 2617319431) (lf 8264979100320919928860) (lf 2617319431) (lf 2617319431)) (node (lf 102816619585683) (lf 81370235961356) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101272277) (lf 1062968272133914712) (lf 15101272277) (lf 15101272277)) (node (lf 139105067245805) (lf 8560262143176444936274) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 114359947894926) (lf 1572928) (lf 114359947894926) (lf 114359947894926)) (node (lf 4362575901) (lf 81370236551188) (lf 4362575901) (lf 4362575901)) (node (lf 1876069) (lf 1044916484389896204) (lf 1876069) (lf 1876069)) (lf 3326221)) (node (node (lf 8043618171440365453450) (lf 117659958689846) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1486246157188972619) (lf 122607492628530) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 13429788193594314358828) (lf 7674692292762348781588) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3457359)) (node (node (lf 126456052375686) (lf 8855419053356566134862) (lf 126456052375686) (lf 126456052375686)) (node (lf 133605361361107) (lf 1099000917779185732) (lf 133605361361107) (lf 133605361361107)) (node (lf 8389566549) (lf 9003074055346641010738) (lf 8389566549) (lf 8389566549)) (lf 3441023))) (node (node (node (lf 79174032212100) (lf 8855364982673246896156) (lf 79174032212100) (lf 79174032212100)) (node (lf 7852204053) (lf 108864469516300) (lf 7852204053) (lf 7852204053)) (node (lf 53332555816989) (lf 1062977070374420584) (lf 53332555816989) (lf 53332555816989)) (lf 2105595)) (node (node (lf 14161436819) (lf 131955220676686) (lf 14161436819) (lf 14161436819)) (node (lf 139100905906333) (lf 1004410480183771174) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443547845) (lf 846777889042399244) (lf 16443547845) (lf 16443547845)) (lf 3195173)) (node (node (lf 103364831715476) (lf 9298167921729048674362) (lf 103364831715476) (lf 103364831715476)) (node (lf 15839396042) (lf 1004421476508172344) (lf 15839396042) (lf 15839396042)) (node (lf 1957999) (lf 936830092528189460) (lf 1957999) (lf 1957999)) (lf 3227993)) (node (node (lf 1417261) (lf 9298167937122211463254) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 1098987173548294214) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 8707755016679445807160) (lf 16577781975) (lf 16577781975)) (lf 131951059927056))) (node (node (node (lf 9887580933094851559428) (lf 1409068) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651826838) (lf 127556167467020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 9002677715489687502856) (lf 778319) (lf 778319)) (lf 2105473)) (node (node (lf 450583) (lf 100067101294636) (lf 450583) (lf 450583)) (node (lf 96718788228421268288241696) (lf 891817740988891178) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 115454895603724) (lf 15503777959) (lf 15503777959)) (lf 3424567)) (node (node (lf 1237135) (lf 9298140903429819285568) (lf 1237135) (lf 1237135)) (node (lf 8781650092566125297806) (lf 972882535489667132) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722695761) (lf 9003074038853966594068) (lf 62129722695761) (lf 62129722695761)) (lf 3309923)) (node (node (lf 129754989961386) (lf 1004384089891045384) (lf 129754989961386) (lf 129754989961386)) (node (lf 117112149942421) (lf 1062960569982378058) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248886969) (lf 8707908139066776682552) (lf 17248886969) (lf 17248886969)) (lf 116557896908816))))) (node (node (node (node (node (lf 155653) (lf 138548129792016) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 1004400582565707784) (lf 1433647) (lf 1433647)) (node (lf 134704470204565) (lf 1004418179583852624) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153056760913395896) (lf 1098981670956793916) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1171471) (lf 123156845821996) (lf 1171471) (lf 1171471)) (node (lf 4362543159) (lf 129757338238988) (lf 4362543159) (lf 4362543159)) (node (lf 1843297) (lf 6936804508817045258248) (lf 1843297) (lf 1843297)) (lf 8657969217)) (node (node (lf 14429642899) (lf 113261241024556) (lf 14429642899) (lf 14429642899)) (node (lf 1153027620231151776) (lf 1004418177033715754) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1621357445551800420) (lf 134148203970572) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3506491)) (node (node (lf 8191210140627507527822) (lf 117661569302606) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 53331750412305) (lf 1044940129527726140) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991999184976) (lf 7969822193439333613606) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3178861))) (node (node (node (lf 1409392645) (lf 1277980) (lf 1409392645) (lf 1409392645)) (node (lf 7583834157) (lf 74773166784520) (lf 7583834157) (lf 7583834157)) (node (lf 9076798002144061472918) (lf 1044950569250971730) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846119099) (lf 7969903275824812474438) (lf 16846119099) (lf 16846119099))) (node (node (lf 1140973577) (lf 116560447045686) (lf 1140973577) (lf 1140973577)) (node (lf 138001260044443) (lf 891794096455729172) (lf 138001260044443) (lf 138001260044443)) (node (lf 876647) (lf 1062924286098636808) (lf 876647) (lf 876647)) (lf 3285391)) (node (node (lf 3959660571) (lf 8855446056262632734764) (lf 3959660571) (lf 3959660571)) (node (lf 1468229558850871302) (lf 1004411580500721714) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16040943787) (lf 7305739396888977145876) (lf 16040943787) (lf 16040943787)) (lf 3227975)) (node (node (lf 160535408902148) (lf 138553498501216) (lf 160535408902148) (lf 160535408902148)) (node (lf 1080987069898670224) (lf 1004421477313478724) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577896691) (lf 9002839868166017318962) (lf 16577896691) (lf 16577896691)) (lf 3449251))) (node (node (node (lf 11208302727) (lf 8265006121918684200988) (lf 11208302727) (lf 11208302727)) (node (lf 1089973376620322962) (lf 93464864047116) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003407855819) (lf 1099000919121363032) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653501) (lf 1098997064119582808) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5570224147) (lf 131954281152576) (lf 5570224147) (lf 5570224147)) (node (lf 4094009373) (lf 1062930883168428052) (lf 4094009373) (lf 4094009373)) (node (lf 7852630117) (lf 882798990016725004) (lf 7852630117) (lf 7852630117)) (lf 3391773)) (node (node (lf 51129237020685) (lf 8855401025763917086774) (lf 51129237020685) (lf 51129237020685)) (node (lf 14698537163) (lf 1098983324385181746) (lf 14698537163) (lf 14698537163)) (node (lf 15906726061) (lf 9002857866071852417044) (lf 15906726061) (lf 15906726061)) (lf 3244369)) (node (node (lf 102816082665643) (lf 8265105231896812109908) (lf 102816082665643) (lf 102816082665643)) (node (lf 1089990970819895442) (lf 1004417079401119814) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16980549845) (lf 9002857885863061717048) (lf 16980549845) (lf 16980549845)) (lf 8264843985735028801552))) (node (node (node (lf 1006739467) (lf 8265105201110486532124) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 122609103093772) (lf 1499191) (lf 1499191)) (node (lf 53332555767837) (lf 1099008066416705644) (lf 53332555767837) (lf 53332555767837)) (lf 2056439)) (node (node (lf 696341) (lf 131955757547606) (lf 696341) (lf 696341)) (node (lf 1135011022429847708) (lf 1004421475300212774) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7047274567) (lf 1044936275599491084) (lf 7047274567) (lf 7047274567)) (lf 3211559)) (node (node (lf 778263) (lf 123158187999296) (lf 778263) (lf 778263)) (node (lf 43435743043599) (lf 1099000916973879352) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 945837291782946836) (lf 16175194343) (lf 16175194343)) (lf 3293533)) (node (node (lf 3020251149) (lf 105013293342740) (lf 3020251149) (lf 3020251149)) (node (lf 64327403610181) (lf 945866978798223434) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896633) (lf 8560226100085774745656) (lf 16577896633) (lf 16577896633)) (lf 8264916043329066860560)))) (node (node (node (node (lf 1161938600137375748) (lf 8043735258429244735504) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 131403384971407) (lf 882780300131205128) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098995421161226388) (lf 122609505894480) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056315) (lf 8560226106682844512324) (lf 2056315) (lf 2056315))) (node (node (lf 5301985295) (lf 102266258800686) (lf 5301985295) (lf 5301985295)) (node (lf 1531963) (lf 747678908379611156) (lf 1531963) (lf 1531963)) (node (lf 106389051217826615441096736) (lf 7748461248061741924360) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 17249050849)) (node (node (lf 963870385950048390) (lf 123156845821996) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 178126521409540) (lf 122606955757610) (lf 178126521409540) (lf 178126521409540)) (node (lf 16175145189) (lf 9002758786880050085908) (lf 16175145189) (lf 16175145189)) (lf 3408193)) (node (node (lf 4362346525) (lf 117661971955796) (lf 4362346525) (lf 4362346525)) (node (lf 1513262256791076880) (lf 891820484734795844) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 141303419347177) (lf 7969903258232626429990) (lf 141303419347177) (lf 141303419347177)) (lf 3309933))) (node (node (node (lf 4630683653) (lf 123155772080156) (lf 4630683653) (lf 4630683653)) (node (lf 1369155862459154448) (lf 1044957718224109576) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 5973401685) (lf 1098993765584724050) (lf 5973401685) (lf 5973401685)) (node (lf 70926889558109) (lf 8707908148962381332554) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5435957261) (lf 138550679928886) (lf 5435957261) (lf 5435957261)) (node (lf 1548349) (lf 936830092729516052) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 828743699054886924) (lf 1892581) (lf 1892581)) (lf 3178761)) (node (node (lf 10537361547) (lf 8855301942174068244526) (lf 10537361547) (lf 10537361547)) (node (lf 118211393151111) (lf 936846585403932722) (lf 118211393151111) (lf 118211393151111)) (node (lf 9224444023324234301610) (lf 828743701471100948) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162443)) (node (node (lf 1324114368627269638) (lf 8265096221399022469198) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12470512453668972429395) (lf 1044942872669577284) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16577880275) (lf 9002902918560800620594) (lf 16577880275) (lf 16577880275)) (lf 3391869))) (node (node (node (lf 11208417415) (lf 117658213859356) (lf 11208417415) (lf 11208417415)) (node (lf 499763) (lf 122607492284428) (lf 499763) (lf 499763)) (node (lf 1126021967331868874) (lf 129755190755420) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1153060609606975676)) (node (node (lf 10403094675) (lf 1753174) (lf 10403094675) (lf 10403094675)) (node (lf 139101174472891) (lf 1099000914557960212) (lf 139101174472891) (lf 139101174472891)) (node (lf 958565) (lf 1044928579017981964) (lf 958565) (lf 958565)) (lf 3359007)) (node (node (lf 85837127663781805736280084) (lf 117660227125306) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14027415749) (lf 882810542673657912) (lf 14027415749) (lf 14027415749)) (node (lf 16980517101) (lf 8560172037099036901396) (lf 16980517101) (lf 16980517101)) (lf 3162451)) (node (node (lf 102816082649227) (lf 9298140914424935563348) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933972369477) (lf 122608834805830) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 7748515317645549535288) (lf 7986667575) (lf 7986667575)) (lf 102264245534736))) (node (node (node (lf 11476787339) (lf 9298140883638609985564) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957911) (lf 115455096930316) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839366271999406669852) (lf 1062924286097981448) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2023663)) (node (node (lf 85771907383428) (lf 138554572243056) (lf 85771907383428) (lf 85771907383428)) (node (lf 516151) (lf 1099000915765919782) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 909830483788398604) (lf 16577798375) (lf 16577798375)) (lf 3326251)) (node (node (lf 1319055) (lf 8265069192104676802624) (lf 1319055) (lf 1319055)) (node (lf 131405666967755) (lf 891817742196850748) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943791) (lf 8707836061681529323540) (lf 16040943791) (lf 16040943791)) (lf 3408225)) (node (node (lf 368653) (lf 122609103093823) (lf 368653) (lf 368653)) (node (lf 51132995510293) (lf 1004421477716131914) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248985321) (lf 972878680756518968) (lf 17248985321) (lf 17248985321)) (lf 8264925050528321617936)))) (node (node (node (node (lf 1138823) (lf 8265123208911926280208) (lf 1138823) (lf 1138823)) (node (lf 1071961176664227982) (lf 909832137216704520) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587159) (lf 1062963868517261392) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980599027) (lf 9002956971651933814852) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892722831) (lf 116559910174766) (lf 13892722831) (lf 13892722831)) (node (lf 103916399648939) (lf 1004400583371014164) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709622460577) (lf 9002839845076273135624) (lf 123709622460577) (lf 123709622460577)) (lf 2105537)) (node (node (lf 5973155849) (lf 8043735273822407524396) (lf 5973155849) (lf 5973155849)) (node (lf 15369674949) (lf 1062972119015325738) (lf 15369674949) (lf 15369674949)) (node (lf 7315742763) (lf 7231925398996240449556) (lf 7315742763) (lf 7315742763)) (lf 3178821)) (node (node (lf 6509830161) (lf 138552693194836) (lf 6509830161) (lf 6509830161)) (node (lf 16174948559) (lf 1004413780731969604) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731837160) (lf 8707691958588081111082) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 7822194192156302082076) (lf 13221666949) (lf 13221666949)) (node (lf 3959840787) (lf 1098953083654496264) (lf 3959840787) (lf 3959840787)) (node (lf 123709622509781) (lf 122610042765400) (lf 123709622509781) (lf 123709622509781)) (node (lf 114852675792889672658288700) (lf 8707836094666878156880) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87970662170760) (lf 123157785346106) (lf 87970662170760) (lf 87970662170760)) (node (lf 4094124061) (lf 972882532805312532) (lf 4094124061) (lf 4094124061)) (node (lf 1990887) (lf 945837291111350284) (lf 1990887) (lf 1990887)) (lf 3195149)) (node (node (lf 14698111123) (lf 8043735274921919152174) (lf 14698111123) (lf 14698111123)) (node (lf 126457663250566) (lf 1004421476105519154) (lf 126457663250566) (lf 126457663250566)) (node (lf 13429734148749317144620) (lf 7231970434992514236436) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3293515)) (node (node (lf 100067236438150) (lf 8265105228598277226574) (lf 100067236438150) (lf 100067236438150)) (node (lf 12470512453668972421138) (lf 1062972120760156228) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16309182643) (lf 9002983983354093436978) (lf 16309182643) (lf 16309182643)) (lf 3539325))) (node (node (node (lf 1188959098322862084) (lf 138548935098396) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 499769) (lf 107764957872140) (lf 499769) (lf 499769)) (node (lf 9224371956382669815962) (lf 134155384815708) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056863)) (node (node (lf 14161207443) (lf 2064508) (lf 14161207443) (lf 14161207443)) (node (lf 106115557073053) (lf 860288695038050342) (lf 106115557073053) (lf 106115557073053)) (node (lf 15638241477) (lf 846774590507466764) (lf 15638241477) (lf 15638241477)) (lf 3490079)) (node (node (lf 87971467575444) (lf 8265096210403906191418) (lf 87971467575444) (lf 87971467575444)) (node (lf 129756332376260) (lf 1004417078461595704) (lf 129756332376260) (lf 129756332376260)) (node (lf 15906676909) (lf 9002920916466635718676) (lf 15906676909) (lf 15906676909)) (lf 3342675)) (node (node (lf 1053937981860438154) (lf 8855419057754612645974) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 64327672045651) (lf 1062958376529264710) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023607) (lf 8707746009480191049784) (lf 2023607) (lf 2023607)) (lf 116557896908816))) (node (node (node (lf 909820593553129611) (lf 100067101294636) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7010591510958326464662) (lf 122610042732556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794719) (lf 7748299118475156291592) (lf 794719) (lf 794719)) (lf 1958079)) (node (node (lf 954848892909928580) (lf 95669054717996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564855) (lf 882810541734133802) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 1098981670956531724) (lf 16040911015) (lf 16040911015)) (lf 3326257)) (node (node (lf 1269903) (lf 9298113881832055013440) (lf 1269903) (lf 1269903)) (node (lf 131405532684431) (lf 936852082962071612) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855513644349823500462) (lf 1098959680724238356) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3514795)) (node (node (lf 7315234829) (lf 122604673400840) (lf 7315234829) (lf 7315234829)) (node (lf 134704738771155) (lf 1044946171204460618) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443580601) (lf 1044936275599786040) (lf 16443580601) (lf 16443580601)) (lf 8265006115321614434320)))) (node (node (node (node (lf 1089541) (lf 95667980976156) (lf 1089541) (lf 1089541)) (node (lf 4362461201) (lf 936823495659749384) (lf 4362461201) (lf 4362461201)) (node (lf 119311441748119) (lf 972892974609006674) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315739) (lf 1098986069003305028) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892968591) (lf 102266795671606) (lf 13892968591) (lf 13892968591)) (node (lf 138001394393259) (lf 1004406080929234964) (lf 138001394393259) (lf 138001394393259)) (node (lf 1153045214564843680) (lf 945830694713180168) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3162371)) (node (node (lf 10330573028832359645192) (lf 8265105209906579554348) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1630279) (lf 860290894866645042) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 8560090972305744085012) (lf 16846266603) (lf 16846266603)) (lf 3293509)) (node (node (lf 15100813469) (lf 123159932829786) (lf 15100813469) (lf 15100813469)) (node (lf 16175079633) (lf 945863686705791044) (lf 16175079633) (lf 16175079633)) (node (lf 1153054011597586640) (lf 7231952437086679138354) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3228021))) (node (node (node (lf 4764803079) (lf 9297996768450533867548) (lf 4764803079) (lf 4764803079)) (node (lf 102266796662930) (lf 122605478772748) (lf 102266796662930) (lf 102266796662930)) (node (lf 123159866687700) (lf 1062968266563772504) (lf 123159866687700) (lf 123159866687700)) (node (lf 139105067245757) (lf 9002984000946279481426) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 114359947894920) (lf 113262583201856) (lf 114359947894920) (lf 114359947894920)) (node (lf 8389140541) (lf 122605479362580) (lf 8389140541) (lf 8389140541)) (node (lf 7315726437) (lf 1062930883167813644) (lf 7315726437) (lf 7315726437)) (lf 3375385)) (node (node (lf 1286173) (lf 123157516910646) (lf 1286173) (lf 1286173)) (node (lf 1486237360290619402) (lf 1044940128856637490) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 139104396091627) (lf 7748479269057321205780) (lf 139104396091627) (lf 139104396091627)) (lf 3490127)) (node (node (lf 1035927981531652230) (lf 9298140911126400680014) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 133605361377491) (lf 909835989198389318) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936101522781798484) (lf 7231970454783723536440) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3539327))) (node (node (node (lf 9195012228) (lf 8043735265026314502172) (lf 9195012228) (lf 9195012228)) (node (lf 499733) (lf 108858027065356) (lf 499733) (lf 499733)) (node (lf 68725718605909) (lf 1099005865245966440) (lf 68725718605909) (lf 68725718605909)) (lf 2105591)) (node (node (lf 7748434236364146507923) (lf 119860995244116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864795044787617948) (lf 1004411579695415334) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1099008067021611204) (lf 882806686598234124) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3227941)) (node (node (lf 270359) (lf 113262583201856) (lf 270359) (lf 270359)) (node (lf 15839346884) (lf 101161445851192) (lf 15839346884) (lf 15839346884)) (node (lf 7584211023) (lf 8560226080294565445652) (lf 7584211023) (lf 7584211023)) (lf 3277145)) (node (node (lf 368683) (lf 9298239994716249522262) (lf 368683) (lf 368683)) (node (lf 64327135158293) (lf 1098987168514957382) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 7969903268128231079992) (lf 16577781943) (lf 16577781943)) (lf 138548129792016))) (node (node (node (lf 9887652990688889487364) (lf 113261241024556) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076653868811560468630) (lf 127550328922124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 8707628889501600137224) (lf 1843423) (lf 1843423)) (lf 8658067569)) (node (node (lf 712727) (lf 105564659515436) (lf 712727) (lf 712727)) (node (lf 106115557171361) (lf 1004411579963850794) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266164902) (lf 1098993765584617484) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522871)) (node (node (lf 1564823) (lf 8855446067257749012544) (lf 1564823) (lf 1564823)) (node (lf 8781650092566125265038) (lf 1004421476776607804) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584194665) (lf 6789203551122010554406) (lf 7584194665) (lf 7584194665)) (lf 3178857)) (node (node (lf 15839109290) (lf 1004393985495842824) (lf 15839109290) (lf 15839109290)) (node (lf 134704470319253) (lf 1062972121162809418) (lf 134704470319253) (lf 134704470319253)) (node (lf 17248755897) (lf 9003074058645175894072) (lf 17248755897) (lf 17248755897)) (lf 117657408552976))))) (node (node (node (node (node (lf 90119) (lf 7896134284241535614992) (lf 90119) (lf 90119)) (node (lf 3154468903) (lf 1004403881100640264) (lf 3154468903) (lf 3154468903)) (node (lf 1098997070630109380) (lf 972891875097378896) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1108019664322756792) (lf 9003074060844199149628) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 5301739535) (lf 131952938975276) (lf 5301739535) (lf 5301739535)) (node (lf 532537) (lf 134148203995148) (lf 532537) (lf 532537)) (node (lf 53332555800657) (lf 7231952413996934955016) (lf 53332555800657) (lf 53332555800657)) (lf 8657838145)) (node (node (lf 12282159239) (lf 116559775957036) (lf 12282159239) (lf 12282159239)) (node (lf 1153027620231119008) (lf 972882534281707562) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 197919140266084) (lf 1062977062656868364) (lf 197919140266084) (lf 197919140266084)) (lf 3522875)) (node (node (lf 1318945) (lf 119860592590926) (lf 1318945) (lf 1318945)) (node (lf 62127843434513) (lf 1044957721713770556) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107241) (lf 8707691956389057855526) (lf 132507192107241) (lf 132507192107241)) (lf 3195245))) (node (node (node (lf 106501) (lf 116558702215196) (lf 106501) (lf 106501)) (node (lf 7583670289) (lf 122604674056200) (lf 7583670289) (lf 7583670289)) (node (lf 9076798001593970114710) (lf 1044957723190165586) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 7969939304621831503942) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1140957193) (lf 117659958689846) (lf 1140957193) (lf 1140957193)) (node (lf 9224227824150620029082) (lf 1004411578487455764) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 1098953083654471688) (lf 942183) (lf 942183)) (lf 3293443)) (node (node (lf 6107144219) (lf 9298167914032467279916) (lf 6107144219) (lf 6107144219)) (node (lf 1468229559387742214) (lf 909832140035276850) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16846250187) (lf 7453313349478921994260) (lf 16846250187) (lf 16846250187)) (lf 3260743)) (node (node (lf 1368103) (lf 138554572243056) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 107758515617860) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 9002857882564526833714) (lf 16846332147) (lf 16846332147)) (lf 3187075))) (node (node (node (lf 13355786375) (lf 9298023790048298139676) (lf 13355786375) (lf 13355786375)) (node (lf 466995) (lf 122606955347980) (lf 466995) (lf 466995)) (node (lf 120410684874907) (lf 127556167467100) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664527037) (lf 8707908156658962727000) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5570256915) (lf 138551351017536) (lf 5570256915) (lf 5570256915)) (node (lf 8389107741) (lf 1062972117538930708) (lf 8389107741) (lf 8389107741)) (node (lf 7315693637) (lf 891806189405683724) (lf 7315693637) (lf 7315693637)) (lf 3440925)) (node (node (lf 51131384569877) (lf 105565599039546) (lf 51131384569877) (lf 51131384569877)) (node (lf 15772278987) (lf 1098976173398679602) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091621) (lf 7748515297854340235284) (lf 139104396091621) (lf 139104396091621)) (lf 3260753)) (node (node (lf 96218878664843) (lf 9298122900026426048596) (lf 96218878664843) (lf 96218878664843)) (node (lf 1089990970954113170) (lf 1004418178912763974) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16443547861) (lf 7305793459875714990136) (lf 16443547861) (lf 16443547861)) (lf 94567664025616))) (node (node (node (lf 2885787659) (lf 8855401011470265925660) (lf 2885787659) (lf 2885787659)) (node (lf 31339772796967) (lf 114362027737100) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 765686706262343688) (lf 68725987057693) (lf 68725987057693)) (lf 2056431)) (node (node (lf 5704491029) (lf 123159932829786) (lf 5704491029) (lf 5704491029)) (node (lf 1135012671898615964) (lf 122606687322150) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7047274535) (lf 1062950674377408524) (lf 7047274535) (lf 7047274535)) (lf 3162411)) (node (node (lf 86441664369572614215221262) (lf 131954281152576) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 100948774286038799349235726) (lf 882810542942093372) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194319) (lf 9002956945263654748180) (lf 16175194319) (lf 16175194319)) (lf 3342685)) (node (node (lf 7315234859) (lf 122607492390962) (lf 7315234859) (lf 7315234859)) (node (lf 48933972254741) (lf 1004418179181199434) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577798361) (lf 8707800052675719594040) (lf 16577798361) (lf 16577798361)) (lf 8855211853688846254096)))) (node (node (node (node (lf 1106053) (lf 8265096187314162008080) (lf 1106053) (lf 1106053)) (node (lf 855780147877691534) (lf 1004410478170505224) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098997070629994644) (lf 1044949475577888848) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8389615707) (lf 9002947964452679057476) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956875) (lf 105564793733166) (lf 9731956875) (lf 9731956875)) (node (lf 33539064487979) (lf 1004393986301149204) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095537184) (lf 7969822176946659196936) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 17249050817)) (node (node (lf 3825377289) (lf 131952938975276) (lf 3825377289) (lf 3825377289)) (node (lf 178127595151364) (lf 1044940128319766570) (lf 178127595151364) (lf 178127595151364)) (node (lf 131957033582820) (lf 9002776801278559600660) (lf 131957033582820) (lf 131957033582820)) (lf 3440961)) (node (node (lf 6509830173) (lf 119860995244116) (lf 6509830173) (lf 6509830173)) (node (lf 12396716473473078771728) (lf 1004411581708681284) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507057856721) (lf 9003074048749571244070) (lf 132507057856721) (lf 132507057856721)) (lf 3342701))) (node (node (node (lf 565253) (lf 131951865233436) (lf 565253) (lf 565253)) (node (lf 1369155863667114000) (lf 1062954524547579912) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 6510288983) (lf 1099000918718709842) (lf 6510288983) (lf 6510288983)) (node (lf 68727329366109) (lf 945870277131780176) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5435957257) (lf 105565599039546) (lf 5435957257) (lf 5435957257)) (node (lf 4362575931) (lf 1004417076045676564) (lf 4362575931) (lf 4362575931)) (node (lf 1925349) (lf 846758097832804364) (lf 1925349) (lf 1925349)) (lf 3211529)) (node (node (lf 12550643867) (lf 123156980039726) (lf 12550643867) (lf 12550643867)) (node (lf 127007486173319) (lf 1004417078058942514) (lf 127007486173319) (lf 127007486173319)) (node (lf 1941613) (lf 8560117993903508357140) (lf 1941613) (lf 1941613)) (lf 3195211)) (node (node (lf 1324114369164140550) (lf 8855392031758801862734) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12470404365078758055954) (lf 1044957722250641476) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16577880243) (lf 9002920932959310135346) (lf 16577880243) (lf 16577880243)) (lf 3416479))) (node (node (node (lf 13355901063) (lf 119857237147676) (lf 13355901063) (lf 13355901063)) (node (lf 417813) (lf 122607894986764) (lf 417813) (lf 417813)) (node (lf 999919527894007962) (lf 129749620613212) (lf 999919527894007962) (lf 999919527894007962)) (lf 1153060609606910140)) (node (node (lf 12013707411) (lf 1785946) (lf 12013707411) (lf 12013707411)) (node (lf 103916399599773) (lf 1004396186532397094) (lf 103916399599773) (lf 103916399599773)) (node (lf 827461) (lf 1062942977795899404) (lf 827461) (lf 827461)) (lf 3408159)) (node (node (lf 85837127663781805736230924) (lf 119859250413626) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15906513099) (lf 1004410481391730744) (lf 15906513099) (lf 15906513099)) (node (lf 139104396091565) (lf 9002893894868871446548) (lf 139104396091565) (lf 139104396091565)) (lf 3195219)) (node (node (lf 129205167055019) (lf 8855446078252865290324) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327403610195) (lf 1044943978019749958) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023667) (lf 7969876246530466807864) (lf 2023667) (lf 2023667)) (lf 105562780467216))) (node (node (node (lf 11476885643) (lf 8855446047466539712540) (lf 11476885643) (lf 11476885643)) (node (lf 101717107859607) (lf 122609640030220) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492374438441861148) (lf 6567707497755597504520) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2023647)) (node (node (lf 954848892909928580) (lf 6715398563727063498796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516143) (lf 860285396771553322) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 936852081955274764) (lf 15638257863) (lf 15638257863)) (lf 3178801)) (node (node (lf 1564833) (lf 8855365002464456196160) (lf 1564833) (lf 1564833)) (node (lf 131405666967751) (lf 1004411581171810364) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911055) (lf 9002983966861419020308) (lf 16040911055) (lf 16040911055)) (lf 3440993)) (node (node (lf 892973) (lf 127558314950719) (lf 892973) (lf 892973)) (node (lf 64327672045589) (lf 111057050501194) (lf 64327672045589) (lf 64327672045589)) (node (lf 17248985305) (lf 8560262128882793775160) (lf 17248985305) (lf 17248985305)) (lf 8855220860888101011472)))) (node (node (node (node (lf 1204359) (lf 9298140877041540218896) (lf 1204359) (lf 1204359)) (node (lf 4362461229) (lf 909801897895477256) (lf 4362461229) (lf 4362461229)) (node (lf 103367511432038939215052822) (lf 1062972121565462608) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599019) (lf 972885277826285636) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222795) (lf 123156980039726) (lf 11745222795) (lf 11745222795)) (node (lf 103916399648923) (lf 828743701672427540) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564909264) (lf 7969903241739952013320) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 17248952545)) (node (node (lf 10330428900450144256008) (lf 8265096202707324796972) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 14295801989) (lf 1099000916034355242) (lf 14295801989) (lf 14295801989)) (node (lf 8255266891) (lf 7305712375291212873748) (lf 8255266891) (lf 8255266891)) (lf 3195205)) (node (node (lf 6510092321) (lf 119861129461846) (lf 6510092321) (lf 6510092321)) (node (lf 14027448465) (lf 936856487451033668) (lf 14027448465) (lf 14027448465)) (node (lf 1085498367919587536) (lf 7674728333653995716650) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3506545))) (node (node (node (lf 107762072748165) (lf 8043555121041219354652) (lf 107762072748165) (lf 107762072748165)) (node (lf 7718002739) (lf 1099000913752653832) (lf 7718002739) (lf 7718002739)) (node (lf 14564384981) (lf 1044953867785855064) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672121417788) (lf 1098992666073071696) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 936836693155233928) (lf 131953878499386) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8389107771) (lf 972858889748545556) (lf 8389107771) (lf 8389107771)) (node (lf 1990891) (lf 972858889278226444) (lf 1990891) (lf 1990891)) (lf 3244301)) (node (node (lf 12550627467) (lf 8855446057362144362542) (lf 12550627467) (lf 12550627467)) (node (lf 126458200121478) (lf 105015306584114) (lf 126458200121478) (lf 126458200121478)) (node (lf 13429788193594314407980) (lf 7305757411287486660628) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342667)) (node (node (lf 126456052433063) (lf 9298122896727891165262) (lf 126456052433063) (lf 126456052433063)) (node (lf 120410953392339) (lf 1098986074036666436) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 1098976173398655026) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3359103))) (node (node (node (lf 79174032212100) (lf 8043708243428550230044) (lf 79174032212100) (lf 79174032212100)) (node (lf 466965) (lf 107758515421196) (lf 466965) (lf 466965)) (node (lf 53332555817045) (lf 1062977068226936936) (lf 53332555817045) (lf 53332555817045)) (lf 1007711)) (node (node (lf 12013756563) (lf 116562057658446) (lf 12013756563) (lf 12013756563)) (node (lf 139101174472877) (lf 1004403883113906214) (lf 139101174472877) (lf 139101174472877)) (node (lf 16443613413) (lf 1062947375842476044) (lf 16443613413) (lf 16443613413)) (lf 3522847)) (node (node (lf 103364831715482) (lf 8855401027962940342330) (lf 103364831715482) (lf 103364831715482)) (node (lf 13960298692) (lf 1004418177973239864) (lf 13960298692) (lf 13960298692)) (node (lf 16980484269) (lf 7748569341049868779540) (lf 16980484269) (lf 16980484269)) (lf 3424599)) (node (node (lf 1053944578930204810) (lf 9298140915524447191126) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 51132995624981) (lf 1062958370959122502) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 9002893914660080746552) (lf 16577880279) (lf 16577880279)) (lf 117657408552976))) (node (node (node (lf 24740957921293) (lf 102266124582956) (lf 24740957921293) (lf 24740957921293)) (node (lf 9076653869361651925158) (lf 6376095756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778331) (lf 666607517815701512) (lf 778331) (lf 778331)) (lf 1827007)) (node (node (lf 116558702747780) (lf 8855220876281263800364) (lf 116558702747780) (lf 116558702747780)) (node (lf 1564847) (lf 882798991828877354) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 936856480001851404) (lf 16577781959) (lf 16577781959)) (lf 3162419)) (node (node (lf 1564827) (lf 8265105220901695832128) (lf 1564827) (lf 1564827)) (node (lf 8781650092566125297862) (lf 945860937725395004) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 8707908119275567382548) (lf 1974385) (lf 1974385)) (lf 3539297)) (node (node (lf 130304812884139) (lf 860268901815189512) (lf 130304812884139) (lf 130304812884139)) (node (lf 119311307530389) (lf 1044957722653294666) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443449529) (lf 1062950674377703480) (lf 16443449529) (lf 16443449529)) (lf 8855301925681393827856)))) (node (node (node (node (lf 872488965) (lf 100066027552796) (lf 872488965) (lf 872488965)) (node (lf 7583834159) (lf 1004418174752014344) (lf 7583834159) (lf 7583834159)) (node (lf 9076798002144061571270) (lf 1004421478253002834) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315707) (lf 8707908145663846449220) (lf 16846315707) (lf 16846315707))) (node (node (lf 7600842263877932630150) (lf 105565330604086) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001394393243) (lf 882810540257738772) (lf 138001394393243) (lf 138001394393243)) (node (lf 9445746397715736690848) (lf 9002956938666584981512) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3187075)) (node (node (lf 10330573028833030750216) (lf 8265123224305089069100) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 47834057990151) (lf 882810542271004722) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726091) (lf 9002812830075578630164) (lf 15906726091) (lf 15906726091)) (lf 3342661)) (node (node (lf 12953329809) (lf 131956025983066) (lf 12953329809) (lf 12953329809)) (node (lf 15101206673) (lf 945863680263340100) (lf 15101206673) (lf 15101206673)) (node (lf 1990771) (lf 828760194145517618) (lf 1990771) (lf 1990771)) (lf 3277173))) (node (node (node (lf 4765048839) (lf 105563585773596) (lf 4765048839) (lf 4765048839)) (node (lf 133053390700723) (lf 91265840758796) (lf 133053390700723) (lf 133053390700723)) (node (lf 1794139) (lf 1062972122102333528) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 1098993765584699474) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1204243) (lf 116561118134336) (lf 1204243) (lf 1204243)) (node (lf 35738221912093) (lf 1044916484390510612) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852597349) (lf 1098959680723648524) (lf 7852597349) (lf 7852597349)) (lf 3424537)) (node (node (lf 51129237069837) (lf 138550679928886) (lf 51129237069837) (lf 51129237069837)) (node (lf 1486246156383641610) (lf 1044957721042681906) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16175177963) (lf 7969840197942238478356) (lf 16175177963) (lf 16175177963)) (lf 3539279)) (node (node (lf 1400875) (lf 9298167932724164952142) (lf 1400875) (lf 1400875)) (node (lf 1089990970954121427) (lf 909835982755938374) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16980549875) (lf 846777891189915704) (lf 16980549875) (lf 16980549875)) (lf 85771570872336))) (node (node (node (lf 9664798854) (lf 8265096193911231774748) (lf 9664798854) (lf 9664798854)) (node (lf 958525) (lf 122608834625548) (lf 958525) (lf 958525)) (node (lf 51133398294557) (lf 1099005860212703327) (lf 51133398294557) (lf 51133398294557)) (lf 2105583)) (node (node (lf 1220629) (lf 123159530176596) (lf 1220629) (lf 1220629)) (node (lf 1135012671898730668) (lf 1004413778718703654) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1892455) (lf 936849882931986444) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 778273) (lf 116561118134336) (lf 778273) (lf 778273)) (node (lf 15839396036) (lf 1044957721445335096) (lf 15839396036) (lf 15839396036)) (node (lf 7584210991) (lf 8707800032884510294036) (lf 7584210991) (lf 7584210991)) (lf 3178845)) (node (node (lf 4094009387) (lf 8855446081551400173658) (lf 4094009387) (lf 4094009387)) (node (lf 51133264076869) (lf 1099000917913403462) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577650871) (lf 8707773031077955321912) (lf 16577650871) (lf 16577650871)) (lf 6420241635954756255760))) (node (node (node (lf 9887652997286160605194) (lf 116559775957036) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1515577) (lf 127558314950668) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 6789203534629336137736) (lf 1827035) (lf 1827035)) (lf 8658067553)) (node (node (lf 5838659603) (lf 8043645201829859950636) (lf 5838659603) (lf 5838659603)) (node (lf 141300197728441) (lf 1004413778987139114) (lf 141300197728441) (lf 141300197728441)) (node (lf 1908841) (lf 118753430536204) (lf 1908841) (lf 1908841)) (lf 3359035)) (node (node (lf 1826967) (lf 9298167925027583557696) (lf 1826967) (lf 1826967)) (node (lf 8781650092016033906830) (lf 105015977672764) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194641) (lf 8707664934791293583398) (lf 7584194641) (lf 7584194641)) (lf 3211625)) (node (node (lf 129754989961386) (lf 860280996443275272) (lf 129754989961386) (lf 129754989961386)) (node (lf 134704738771141) (lf 1098989367538212938) (lf 134704738771141) (lf 134704738771141)) (node (lf 15638143161) (lf 7674728343549600366652) (lf 15638143161) (lf 15638143161)) (lf 119856431841296))))))
set_option maxRecDepth 524288 in
private def p26417 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5a3c8c7af0f591c063d787008daf1ee436b46ab8f721aaa37fc7b90dfd1dee3c8879e8ec71e443b1475d8f221d723b0c7a30ec11d163d187448e631e8c39846f38f461bca35bc7a30d6d1d663d487588e871ea43a146f18f521bc2255c7a709551a763d3869c8e9b1e9c3a646598f7a19623bcc7bb0cb11b5e3db865889571de425546d58ef612aa0b3c6d502cd1b4e36981668da31b5c0b346cd8da2059a355c6cd02cd0036355800c8d4f1a9c006469d8d3a0032362c18f08ea12443b687af0d8a04940a687ad0c2218d43b587b90dfe094c1484f6d86960dac1af429185d60a42149c2eb0525105e23c841686cf11ec1b3436988f60da2247c475091d122e23a848a891b11d42464e5187ce39427a9c1971ea503de23f80f6860f068c1834ee789f63b9a7b5c19f1e053bbe2da8eee9ed3067424d4ecf85d63b3a76bc47f1dad3a3617b8e8c9ecf135473b421185ee08421bfc48306fd113623f844c86f3120c1bc437789060dda1bec48306f909de17a827684f70bd413d427d85ea09f2155c2f30555109e2408426884b120421244238902108a13ac2f504e909e617a82789ccb0bcc732441f8902107a210c48108410c0e178830286030bc4180445588fe1152228c47f08a1113e23f844e88a711fc229449988fa126224bc47d092d127623e849c9e03066c7804e9b89023a6a754c2f51d513d9608d8f638ede1afe3d286be842706d40dd84f504253d8606880f48d9f1b3c0b34f5f805a0c4237dc7a50df53d762b485949eb7066c1824f5989f213c43014f5780a213ec19c4f558132025c00d4f5388ea1a1c2474f519ea20f3c1f483e51a8d3d467a883dd07b235227a8cd6307e238427a7c8bb050a22827a6c6190c993d2e17b80931d193d261ee8e129e8f063c3bb814d0d971c4c365449388ea124a7a2c03306353d0e2b2856309713d0602280578062015a79fcd4f1c320f4470a4f3d9aea38741ed8e3e9e77197433286489e7316d406d83c2854f0bcc1534f37808a015a376c7090dd93cd606883c49e673cac7974f31802e015a797c04503753cb623f8481077d3cae27c84f50cf13ca606883c29e4f1e04358c7690d613c96018805c9e4709ec083805c9e4313bc19a4f1f89e206da154c2f305513c76295807303ad3c6e0cc80ba842b0bdc10a4f1985e2066c1804f178982141a78ac2111e2715c42b684b88387019c0e143078d360c1a788c4c106210db61a5836d06bd3c3e05680af18d1329e332865b0c11327e0148313898e0c4a38ec7690e39327664e83ef07ae327a64ecc9d07ba329a786c4b3096a189a785c4af0962189a733c4fb1ccd3c26073814c9e0f1a6c1cf849c9e0b1a6c0d183049e07024c05d4f0185b23bfe34783049dfb1a0417d4efb833e0c1277cc4c7061d3bde03387889deb3b8434486789de7120c2408338893f1a6c24f4ef18bd217ec33c46f780d6070205ec7a70ded02e605e816d0171127e23e81a3093d388e26684c91c453bbe06d83c684d30bb41344eed8d5e1c5a775c023061d3ba6025809d06713b9e1358e669dcb1db4771c7af0d893b8630b861509713b7e178869505120c1a76ec2f1060d3b6e30c864e9db3067c05e437b890602741bd4ed78c3a0eec2284ed5812602e2769c7110ee71dd43b94ed185ae192a767c61302520a42766c2f30c46158c33c449b88fa126a765c47f05e6189433c4ec98b6a036c1204ec78126056e0cf80b482b305640b4815a9d6b12ac75a85389d8b13a401f83269d870694760c0550db61abe3d486ae8c1715a42cc46078c1619743034ebf9d5a1b7275ec6190c913aee31785388f13007c054807c8d471a8c3c485349d731a7c38a4eb783ba069275ac7850f4e1de2759c0a100b13ac628985349d5f0a6c0c24ead8f461e22755c57d0a091aa636f86a90e3a0c3a754c5df021609e2753c29504851cb639687a70e293a962be85349d471cb43d386d89d43133c0d24e9f8b1a161c33c4e9d8b6618941214e9b8bbe042c2114e998e5a1e9c3594e978bc217b433c4e95828a020a749c40301e13a462b385989d1f05b40b582150cda09ea746c569042903de30c845081e303dc00980f080c307bc0f68c6c80bf0184007805e9d1711f424f4e898bce17e433c4e8789e23a16137853b809a06ea29bc53b094614da2cec0cb01d9165e2cb865f0b393a0e289853881970334065818486f715cc1bd4e8185ee084a329c4830ae60dfa328c6510cb6194a73fc48306f51ca63b487288e431e9c396469f8d3e1c823bfc7210f4e1df2373c7a70dcd1c8e391872e8ea714540e046a58d4a1d4a350c6a10efd1c8e35087229cfb1cc43d187508dd71cd43754e7b8a721cb43d387848dcb1ea4372420f85ee083a39ac6a90e6939e637287a90dd139de200831a8dc71e9c3714e7589ce141a739c0d107ee03d2738c19902a939be0828109003539b6083810300350c1617883049cd7186409884509cd31664268859a9ccf01440dd4e658596066c1824e638dfe1ee43d54e61819e0902667c1ef03da07746674e5f99c6029c6484e5d8b0215fc6fd4e5b819e39662d582409caf12fc2de4e5582da05d40ab4e5384be37e267ace551cae394a66accd504a233d272bc259048e369a72ac2551ca9394e7298e5584be09346d24e539b3609446e24e51879a0f7c6b24e4f87ce0c32726c19705f5) (q (ReplayFast.packedGroup 6 0x42a617982f5164641e45ed50a780ce01f2852c6a10a09428e36f871d1dd53f562728fd4a1430bcc17b909f8a5601cc0ec509d9f5a141284dc519067d42660de84b50489425e19383b10d4a1c9a84ac0670192069435386dea12719d433183810b3606041be8a7b14b629841b185811015424617a82f709f601440de508f896600540de508580d24212190c4e50641423620c908b808e0cda844c06b0a320d02843c0690101421636f86b90101420e06d85b504893d9e01a8f66a1031adc03e507f85e60bdc7cf507d874202ea83dc4bd1d4941e62d5823ea0ef019c0405075803203ca35bc6b70db941ce01a8fcca0e3135418d506f80624192836c4e5007a0c9a835c4e51e2d41a620c8f28a0cf0ff4832c0d101e5418e26d83ff1e893f3626d8fcca0c30bcc1788539010218a409e82e0a0bf101482ec0350635416e26d8f44a0b3191c16f4aeb89aa3d1256ac2f505e20a2a568c66305ea19c4178828b0c052a2e5458ad105ea0bc4123828b15a92a2e17982f5047e3ff42d58a8b04c22baa82bc2f505ee415602281b49d1f0e6c747505385d6184436b5051a0a2414c4c483871001414e1c483830ff14146401898b070a268a827c02f209b0c2c7c8cf91034916be2d985aea097184431b4fe380363d547f1504983420e8c34b8e8aa08f19743368594a08b1164307867f031e3e941638658a08706640ab504182721894228503f8d121714302503d8d26181281dc08f0122006a81cc6931ed140de0928611052140d6346855705a2193a819c5dd04f940c6349849aa05f0b541824791842a3e4c32f8e648df71bec38146398f2218e2816c6951db940ae230845f13a1214e1c18852a05307b46735027828e052465b502588b2119c41b502383de07b468150218216109a08fc193023d407e3078eba9c0f07bc0f58e0681ab036406a8184a03b00cc02e501b876e107a80cc011002a017280bc191057a1a0414382faa02b0bcc09781849cd3196c30f86231cd212e2809cf970256006a7fac573013a0df2080c1011fe940460a980ca8e1b3ff467a47018e021c323b5cfd5061d1b3629081d48d8f0b6c2ab82028d87049c22f8f08836302640d8821482970edc21140a588ea10bc07e876b0925028e09282eb031602940a580a3014e045e36686bf022d029636386c30d7e1aac0528116a00b401409a823c835f00ec0d74ff78ae63fda807c17b04f940167649005047d403629481d6a017058408b500981c206240a650079fce0532802c5b308a1400e39d8770825704ac0748154a00308cc7674fff84660a42134c10104d13ff6067823c8dfb042c21246598f2218d2134c47905d6173411982690dfa19627fdc3c708193aee33f8eba9ff33d5410a4ff7813a08527fac5cd04d13fce1bd8f1d1e293fc600b80ec9fdb0d147f64fef8b76039c6ba4fed8cb6197c7f5c4531fd305d473f4fe78d921c127f2c6130c691b1623386c49fc7071c7404fe182ea114a7efc4fb00a20cda7d0c2c91f413f7616483049e2b027478a4fdb861e3f6603e8fd78d761c7a7eac5070d421c5a7e9c03109a63f32154c62303960aa27dac2f31f693f460188e9500353f3e3c8848e9efb18647be4fcd880a0c6a7e5c0cf01e53f2634d81a309393f1e36487109f8b1a347c14e4d8d2e39327d1c5670ead3e867d181c5060a05a40b68fa09f871a6477d4293824a0a4a096c12b025a006a7e0c42908490a4e15c82929dff067c77f4fbf8262055a7b1c4931ec604827dec5391f771aec3c74fb983b208027dbc5d70cf13ed630f82a70b5f16bc33c4fb383363ec634c83049f5f141c7d6c6a10db53eae388877309253ea602380589f4f14a40ec4fa588ce19fc2484fa3838a196c32f82a902ea1b3a7d0c6cf0cce0aa2149c61105253e7e29081d29f3b136c18d4cc983da33223bcc6971f051d5e34c859a882f1de43ab84169f3704c47be4f998a5e0d7208fc4931ec6047a7cbc0eb02a93e563468f3e9f27083c10a856d03ad3e46370871e8a5b07242964f8f811a0da22a5c54b09713e362a885969f171a5c79f47b581261b3e0e28e808d973b8c36746138d961ed2094c1290c260a4a6cccccb03ea36627c4c1d903f93e1e0498f1a9d773aec2484f8589e206e27c1c19d09393e061db844c9eff14bc1af4f7d868a114a7bdcebf0a713de61a2837a9eef04e431284529eeb024c74045c98aa617243244f7381263c8a7b8ced309213dbe30c84529e7f06841cf849c8d831b043884f238ad23a0278ac5731d013c462788f2e9e0f15447484efd873e3a2a77bc6a50e353aee31b87918f221db2183c2f1060d3ade00983c28ed71aac3b54e958082010c0c24e8f8ace0df2727c5670b2539362a8860a8eef15a410847078e0e1dda3dec0db0b6a090a3ddc00f002e03d23dcc2f51e451ede17b8f148f5f008476147ad9ea23cfa3d4c0251d291e9e2628eba8f4b008c78847a388fa3c1a3cfc2e91df91bde28c86f68f2b07a477b477582de3a3a3b4c4c31d6d124623a84908e7b0ba472642fb85d20bea389c02d1c9d1b4638986d08e0f1c4c38346fd8e261bf20b3c77502cd1b263ba86c88e131dd439e46c18eea1b02006c70900191bd638486f48dc31c2437046bb8e121aea353c7690d4d1d963b487648e931da43a446b98ed21ae23c9c7950f251cee3ca873a8df31e9437c47578f4a) (ReplayFast.packedGroup 6 0x25da840c48108fe116423189c2a0c3120423f89c708ae275a3acc7590e2d416623e848309021ff44cc838513093f56022805c9e8303441e34ebf890211fc75f4c7d98fa29fa761c5a91e593afe06883c098fb00bc260830f0e2e1a8463e4eab94be3d5c5204e7b808e0cca63ec4c10902120c8358a5f1eae39d45204c6f94f2312c5d481ed18bb13048274c578d1a3da2626c863188f116442e4779873a1de2609c45908a2210a429c8531091303e1fc8f4497f31a443044bf38d263cfa5eac03f03592ef6056807c96ff079463e4b4584a209846374b4189520eca59ec26b042927de4fb87a6966f18bc2de49f78c5e13141ee85a113ee1e2a595c51900ce07941a087370dc20692593c61908992c8e0548082962701a403e4b0f95f62c06348867895f7174c21e4ac380d22b0a577c4e5007a0c92561c513067d2a2e28a81e903852a0613581ba94cf177c8104a6180d2144c73d833e94b700bc1864a4985e60bc482c4a4395ea081c03c4a2f8d561c2a504c0c90b460eca405c4d70b9514e628a85388e471dec3c546a38dc606b20f8c2f305ea41e203cca8b215a01e40f88a4880f3202c351802103e21c8c261807914b62d0458f90a313ff07d40d2407990161c8c2618c5d00f22a2a405c6a30042202c0f8872309860d4c1a68a5b168229245938b3703ea144c03481a50db21b7c36e87210d723ab44ff4a038a2a1e9a351ca8b215a1a8a499c06908820d02351ca0303e21c8c26189330d462c7c187871f0dc206943b490b503de28ba351c93303e2202c39184c3211e0d4c1a681a516822c9c36e857d0a261a8a499c1f1004e2922405ca8b1016076c5a281f114860774405c1f11516202c0f88a8b1266009c8568a4892671c8c50484c3034a1b6c3508932941307c454590911411280e0f88a8b05e60bd417b84b3096e06f400b8045048a280a52dd0ad151528be0f88a8b05e60bd417b8b41162628bc0ec804500324262521d0ad15dd28268568b2293e33afc29a480ba15a2caa0f8d08f13e21c8c2618a8b2122202c0d28a090dba3ab40f885150a262bec8508bbc94131c8c272880b211e27c42618eab034927fe1a0896f81021184741480b90162a04545909117aa423c50489f10e46130c0d286df0db61ae4350893318260d345fc8c4d00d201f404080a1014e05145178f41158524ce2728504901728243918c5d1516424433a81810cc605bc17b82f106a60d441be80bb0b36202c52d8a6714c2424c2c0836312de0874499480b9516415c33a8c5d0cc628241a9859b030205bc05d8351211e27c439184c31516424417982f71016029c0d286df0d72429c03e89ff00c62dfa4ffd08f13e21c8c2618a8b2122290c57d89ff160200f40548ec294132a2c7ea8a0894f729540f28af4941327c439184c31516424450481a50dbe1b6c38e86a11dd62e2c514c4e50a0d28264f8872309862a2c17982f505ee29ec12681b5036e415c5148a09002a12cc50581d9061e27fc38f87190a2a019c35d8ead20c114162c0850494f71c8c2618c5d151601e482b8a2e93e32a2c82b8021004e27c2514d05713e11c8e545905718ba28a453d8c4718ae2c3c2518722961f317453d8b3d188e315c5148a8b215214446078b0f0a322fcc1a88078981f2cf401082f305ee07640318bcf814e42040d24b3d98ba2a2c0ed81e5168a2c3a391cc5d151642445e7803d09422cf41a98351181e2fcc1b180690e460c92854cc5d188e315c53d8a290042069462e8a8b21222f3c36c86df0e421c747758bab06a60d446078bf306c601a419f4c4798ba29ec5148021099207d485490b917e601a485d86d90dbe1b7439086b91d5a0d04040853908c2311a85dc1f5099200840d250b998ba29ec0fa84c9145200848508b0f034a019c36f86b9216f029c03e50a98a2a144c58790a117e5286e50d8023003e295250dca0b005227c2496c219044624b20f8c4bd151615f429a81db03c207c45a28a42942b13942824a118d661c8419f480b830219d41be8a11143628542c080ad06c6202a391c723067d425611082291251423e5458fd583b62d140f681dd1485317617a8a8b05ee3c7a5a5c51316952f6e033806915ea42845c84b9d80460c447768054970b080c0fc8b7f8a420762354c6a903492dde38b86a11e2d2d2e2bb8534968b0bcc17a82f703a6423c0e84b3d8986133c5d54a9190e6087443c4a398806182203cd09105e60bc4856807917162c7c859824d049e2edc5b38a9f09ae191c82b8b7705be282c1fe81db03ee008401e8b9d14aa425457a49f78ef616f20f1c5a901a20ff41e1407985e60bc401790b703c609341278247167a135c5a28b4b05be076c0fb81a50dbe1ae438e807920ae2dfc4fb407985e60bc416f81db05c204f45bf8a391522029c033807896ff2ddc1e4831096ef0bd417b85cb096a06f45b6c00f002e03ca5a5c02f21222e145b68b4b0bee2dec7ea831107920f342e585a916ed2d1601790910c8e2e145b68b4b16fe17dc5bd83df1faa0c4259ec02f21222f6c62e8b1d89ca1daa0f1d0ad21222d148548b3d03c600bc85881a483c70bcc17881db20fe2bbc0f19059163942de2dc8ad0a16b06943b481db20fe2bba859c251163d42c636d90af8d4241aa755c6db0d423aaa856c2f305ea0bdc11f823d096a005c0de50ab85e60bd45db9079163d))) (q (q (ReplayFast.packedGroup 6 0x13047618c2300d205c40bc847f06221c54390874d018e0d04504851916762c34609829502ae2e0c4fb82c510b9031e7618c23018e12044c640c787561a740638bcd08260c7e8548c34818f00e424084830665003600680c703e70f4c1e590a91749031e761847d09022e841ef843d183d00361ae808900d23b0c00684411742130401483110e3e1aec0f68081027a05242308b790c8e218a062c5210ab1003604480691d8600345d084c100520c4438f86bb03e607b4040400d86ba02240b8817908fe0314006815716d6052442e400d88fe12044e184831356135c03486470b96009c25a85ab164225bc0648755001a00e418f8ef3171d0316241847f135611f44e4835d09ae14bc04480690b7205c40bc8473098200a418887150e3e1c6c390874d0d761d8c499896f0952145c1d980c5018e07cc42e847100f6055c314867f010e065415686330b961ecc2d589e702cd07ce1ae81ed0dd902267618be717e22e54260802907a60c4438a874d1f322ff426b83570112282459485ab0b96191c0f9814916e502261c08bf11d862f9c1e98bfd00521304188871501120d9e23e899081133b0c5f38bf10886135c4f6848108e6120c22c845b03e6271c4d883ab0112172c2d58b29048e2d4c2fb8bed082a104c24486d10e7e0d9a0f9c17102f2155c323815716e607cc41a476989b64172376c47d08fe1bb44e4891508ce155c4e646ed88fa11fc2328469123e155c4f043b19d8605c40bc847f157a2aac0aa8ab308820ec43b486ed10b91da65558abd1d862acc220847d08fe052454e87691392119c4e6864703ea2b1a3b4cec315661bb61e590a915710ec6220847d08fe0ec448a883708ca247a1d8c44107622b1c25e851312661c843c28ea487630ec40a48a9d09862caa1d8c47d08fe217443484630aae21b20e1c29102e205e41e481c3157a2aac0aa806907622b1c0f6886b07f22a8c260802906221c5438f86bb0dc202040a48a9d0dda07dc3b48a9290d72af40b8817902aa11f423f84831566110457f84c316562a740a4885710d2154412a886b15320e0c2fb8aaf06a61022595c02703ee2cac5494aff88fa11fc41b891f0292409454e8647124525be2208a088ddb191c3a6872107920b943768ab3088224cc5048519152a0a5454946ed8c8e135c1e48669090205e423f8eef07f216a41558aa30a42130401483110972156438b84df0aee42921d8c06907920a4425e851307622acc1fc8aa300520c4438a871f0e321c8435d8ead068207d44b743b18a260a4449987210f0a07d4289907a83870a441e4840507fa100c5d78aff00ce1bb461a8c2317e22ea428c84c100520c4438a871f0dce1d340e18c13167603242d183b1001a12ac209803909be3bcc5e646ed85220f2420283fd175e2bfc3768c2717291bb628c8c271742110449987370e661bb43528a091642304c0e1c28d03ca070a613c4c100520c4438f86e10ed1304e2d58b05819e090a57fcaf915fe2c1458684c100520c4438a87170e421a844998bf7894a3c5a5d7c405175e0d724b7c06912dd2ebe1fe840507920a44261802703da2ebc0fb8c6f209a11fc5d08b950882242a5d7c3c9080a0ff40f686690cc211f40b8817908fe055c5d78ba1172a2ea45b58441029221a42e2886d060a0af46094baf804e130c18889f7804e130c7c84291a1260a445d789f707922f4e267904e970f16ac7534ac183ca41da53fc71b061928b62438998852327dc14883f9184e0ffc61c84051582044451690c717a6104c625848102e205e453f815516bf051442649f7852227dc5d784db21860a444fb8baf09b62d7c61c81111e8a28b25afc9f7175e0a4482d8a2d0bee043c5af49f785223b0c61389f707a6312a4fbc47d090210f44c68991085e30e2148c291175e3184330866f0c0229fc23e848102e205e423f843d07e610046258c27158205540a289f717ee2cfe220884e93ef11f4240843d08022b041f98c2713ee312a588c47f09060d8c220885693ef42ec1a88b1118b607a428a89f68523318414883c921450a460178c61167e168414884cb06221c6c3bd871f0d7616f4625847f09061104230862f17ee316c85d851f06962c4453f806303ca020259fcc61090211fc6138eef04a22cfa148cc61090211fc1488c271dde2cfc86089ef04a62b024f7c3f71d7d0a461488c4a8d7b03f40c9842f0cfe1aae7b2848e8523318426583110e2a1d342d083b30186031c00583ad01fa1c6c3bd871f0d7627bc330847d08e619bc23f8483052227244d58193085e180c2de827f08ce046c35586bc852331841d38309080e10a426583110e2a1d342d083b30186031c1d680fd14121c6c12c90d30c5618c414846ab8d5629fc043807a85232e1c23e847f133a064c233811b0d7a1afc37f870f0522405c4a7884f0596258a869c77b099616f2868c0471de5428e1f883d921462b02867c62f13993cb61e08f2d00264336258831aa1970fe476150c989b60ffc82e50c78902120c73d50c58706272a861d05d15814306330866f0c0142fe1fd8ebe940707a450150bd896e0f1a431c47d08fe218c4e6845b13a142ee23f8483217301cc295834aa16b16ac12150ad8b26214a854c47d090210f2851cebf184d1c4e38d871281130224045869ca13305c40bc8156a12707b453f5091890211fc777508f9dba) (ReplayFast.packedGroup 6 0x13824b7c02d098225bc18887170d4226f428349ef880642a220ac4ff13fa2b9c4b7841515b600bc26083110e3e1aec38a874d0e4228b457189fb1482051420b8adf21762b04567441788822d044994415945a2b8c4f78ae5137a2a741ff8aed15ce12fc2d0841714820d341a98adf15d2144c20a4417945a2b8c57380df038605c40bc84ff15c2105c56f8a4102aa051456cc6730cc211f42418351215a214256bc3630882261a54ec9ef21522b92516c9ef15ca120423f8eef15a62a741fa8a2c953b120423f8eef15a63b0c516c25315d927be27f89ef13fb000452049ef93de2b9a4fdc48108fe030c0608ae31dde2b4a4f7c0df08fa12040b8817908fe27bc4cb899908b6055442649ef8386120423f841315c63bbc1278ad28cef19dc0c1826104ba095c12789ef15da2e245b28b49008a09ac54084b513f527be12b89ef20c627de2fb8b4e93df093c12b825d13ee27f456d8b6b169e2c842d589ee93fb198433784ff0c12136c019831b0386093c12e848108fe120c1fc8a9d0b5628b456c8b8316f201141358a81082609042598019069627f45b94a2d8b560fe40e18a2d13de2b8a516c48108fe104c4f78ae7145a0d344cb844115bd28b6573847d090228b457049ef8ce6060c02289ee953b037c240817102f22cec598841302aa2d7c5264a13890211fc4fec441132d27de127825704ba19cc0c18b5b15ca2df459a80450b5627be13581b5047e0a54740496f879242a44b749ed95de1ca639486de92df0f244b78ec313da31541f48c3493db0fbc1f18c4492df25bc4f4c3e307ae307a4b7cc2307a230d23b5c0190695070e3b589fd04ae25bc2fb81c313d204441d54921819e03d20e1d0c703862dbc4f68920838713fc4fb90c715ba01140e184b50cee060c127825713de25bc13589fb847e0a5410949ed89fe0974000476b89fe2b5c4fb41c3942627bc4fd896f21a226f427f84c304b2070c4f68b8f005e1daa4f6c6610cde27b43044a13a1a2093c56e84ff063e1e924dec4e709ca26f44f784ff049e27da4deca9d0852198433784ff0c122a7421486610cde13fc3008a130b56097427384e509be26f4339818315ba2dbc1358241047e005c14a8e8103792a7627284e709fe27dc27284e7153a2b5e13081c293df120424189ee953b139427383ab0bee284c27284e704ae25ba509c4e509ce27f627f89f693f7431c56e8045150127de000892093df2c947ab8ad293db0ffc330866f20b6180a4f4c4810906284c7ab89fc93cf100c21e49bd8902120c198496f8902120c5a88f5715ad248624084831d5521ae4d584631379105e220841690bb31f452c4837808a40723d2c0011479141626185048f3700bc1874769948e42ec5324735850e1bb608d86c18d820bea36acbfd088230aa318c149010118b600c80f48c5700ec3d7451783ea079458a4001804e0a44261800108fe120c0f684e10dbe1ae438e85170a3e0d3c1a8834b061e018c5de8b9a8a2f000485d81fd0ce619842ca829109c21b7475686df0e3a1ae40f68027098618b43158c51162a429c0568c17069a42a428b8c3f07be0c42316d0bb03fa138436e8ead0dbe1c740f6802709860f2485d818308fa05c424183110a2e0d3405d862b20a2305a315c47d08fe15f47528537124a248428a84591619145e5da8af90a2a3a92280c13d0101138e06780ec89c3009c26181ed0349122685287168763130c0d2400d8a42075a000c00d00022af455583b1159a2af42708489159a2af455183eb08fe0e9c206898e8913120423f848889c3120423f844109132acc777847184a22a521d8cacd052219843378601097e03fc55984410b420ec42448aa709ca11c2244c48109060cc426f8471882a0d4c2898ac68763060c0b8847f155e105c55390c7076227ea20bc47f09060d8c4c340ff890211fc1f98f2c8003003407f8000876302dc05487fe81ff198423e84810cde1804200843c800300040068291076227bc07f84c10052105c2388be718020f4c2d083110e2a12ac240848309ce139456f8f57178111c60148291098227bc2408483091230bc23883eb0f4a1c5c3508a29178e3d5c73a8ae2891300a41e989330e5a0c42238c291098227bc6178a1f07d6431c1888bc7088742bc38b4417800200341d880ff052227bc2528417185e0fac01484c116ee0c4220bc00d00020ec407f83d300520a4426083110e2e1a845fb40ff81fe2e5220ac9330e6a1b5207fcbbb13de2e841ea85a1052212fc4f4842908e6094459080cf01fe129428885130a322ed457c84150f361a8428344158ce6060c2de863104b22dac5a7829503ee08f459e81d281ff0f5422085a1097e24cc39987350ef61a9436a85bd075a0ecc27084e309ca18ac31680ff082d0ec600690c0875712042418ae51eae2f2218fc0311fa9070e240848315da3d5c5ef40c7890211fc7a04001801a070c1488c5500020c7c5d484bf07920c4438b86a10e3e1aec5f8806908fa120c1ab80c70aee0e9405081ed00f9031e0638500863f198433784010c0100061e480c700020014014801f1752289c85f8401218e308c61a8bcd0b42104c84b41c38cc219bc854860082af136418d40c78902120c27384e501132b9c7ab8bcc801b0a440e18ec307621da40068c23175202241e6831e8113070c14883b10ed202240068ba90052)) (q (ReplayFast.packedGroup 6 0x24b20c6c18d05861e7a751d0d310f534260d0839f01752ff601388f5214d2d16013800311eb1adc0d248db8bfe430a444c82511a2233c7cc88d48fdf2d1463d824f19051f6e71a84528ab7197c79f415d9d460d02090c02b03490476090815d0239021e47a8b790cbe021c2ad90a3110e07ac0f78ccf03da3b947c890350fb63b7467387750fdd1f6e26d820d0cea19cc17e818501f209fc2b988db08f620bc3ed866701c2028c65e88b701e20ff40e68451172a0d72440c1610299156e04384db16f2197c73290a3110e333c78e835c810f2de432f80870ab60c0a043c0870ab722040f78ccf03da156c14a8d0904a2335a440d0a3110d156e25884af03de333c0f681d71a120064128824319ad021e13f88f50ae62de4333865f0ab619b478283051eb6192c0c3816b1dca1f1c43e888721ce221440d8889010e1a0c07082c708ce1af40a78bfd1102029c18e8fc11ebd3b960f581ef03da33ca0a7c4671a323b940a750e78f8e0e1c43e50a3a14621ea872c7bf044e206a47ac89911ea221a5bcce3316f2221a362c67f0d893f36476882f1e66238272ec3350132083a6f3d0d500a23f323f7c28311551fa63f78225044e086c3f44de59cba379c2be8de48503231414088aa9ea712bc2568f6b1ea602ea871c7bd04f943860218426a1bf038441248999132089c10d87c89c6738cc11282270f9d437604982fd1faa42a23fbc7f7044a086c44750db91a6436610d8890a1af3b1c869d0d311a50aae09c82aaa1ab01440dc50d3844a22ea851c2270fa140d60ba90a3041d38d609c813105c922663ed8219113124b614b82428fef259c10b89308fdf24b43fb82170fdd38ce81a87da84d318441344d5f8d5a01526aecd5f1ab935de719857d1c6935366a68b731af1357e2c0857f1aed35766af857d1ab9434680c81d4a18717dc26e50c19d0e0612857c045008609f273cc28710f106b673c81aca153017433a8673002a3a548548792a15b065c7d550a985363e4a5cec0af17393bf60d08efca1470a6c0378f92a12f0a6c0eb50938cea19cc120823f052e034c0c248f591ea1f8a840cf650925020e041907b82f602d27a9c0950ae93b4e7a98ed30e793eae3438fab0e7941a60cf8edca0c3324c0538ce691eb088447a47e191ea087c47e47df8fbe088410f87e08fbf23cc11487dea09f039441a504d8d722c4a041c4af095a19d481080b5167e024c2ba407f814e1f8a001c083000601fa776c0231dd940de0238f20a06b088c4624b7996f21f1a776c0551dda3baa817c0931f491e4e049820e8ee31dc43c98584a057197c81548f7843a23da815c66d0c0540961058574a04305a40ba80b4a03f034c12050038b02243a7f7c04706693f362b98b8286df0dbc5c14fbf8afa243a7c8c4af095a3e427d2c19901693e660c78f409f23082c0dc8f63802a0752327c6670cbe193a7afc1931ec539a63338e68814b064c052436d8a460db259bc4c5166d2c8e00f8b229e83116480f4f3388d23fba362c2b70d893cb682b8f32971313ac5c449ff804e27fa779c4c11ebd3aae01483109d4f42048304ea588b640aa3cdc4cf0f351d4e0f487529d1f1a6476e4b178bbe2c5a1d8c0210761303e26d8c0e9cd70ae481b4dad87ee41a26b8c61b206934760ce8fbe9a33063c7d247a3833e1e8a39ec6870e792b8e1c98ae29a2f10ec81c4c7d812a3a3a637c47f1cd531860b481750175316e2608eea8ea7019c3a94c4d89960c42625cf9303a130e601880f2984f00c47e646fd8bbe1bf260bc4eb09da19e2600c19b205d2ff6248900306d12fde4ce87ff070a261a5dec13108a12ed60ce8498975f00cc02c4ba5809e0cca5cdc17302d605525cac52306952e2628d84d109712e0e279833496fb012c0c24995934a10c44ca4091833202440c24b79845223f25b9c3eb07e235c25b7cb6f049e09846d94b6f9ac2094468c4b6b96d609441278d5296d7345c1308dac96bf2d7c6dc82611a392d7e128824f1af12d062d78242967f120c04a8184967b064408d4b2b89f63b8258bd02102160fd42124b158ec21d42588c43108ca35a257fc0e101ca210257cc3a908be3592131c23304c52ba616b8efe8ad715ac25c4ae3868a2b867f6849d02d205b42298adf8cce39fa0d1c1a30d36126a56ec65f0cce192256dc6890c010e8e0d083a301752b660cf80ba959f19cc33083a10b312b060c7814c953b060c0b8907c93cf300485d8b168cef11f423f899d109e119c4d04415838605c40bc84ff13ce19dc865841514ea307c00080df02aa13fc0008c35028a11fc54e834d167e2fb254ec4ff18122c4456c8bec882b19dc26d905f09fe1e9433b8a9d082a20dc0888a26953b070c33b84ff15820f2c209847d090205c40bc8acf109a055406f840500022a744e28441090e29941a68a6a959f104c23e848108fe265c22d8998958319dc865841509fe29bc00088370222287a54ec48108fe104c4b7c3cb138519de4f384ff12de000453a86770982070c23e848120d61e0438e802f0622283e218842d133127de2d483c692df25bc33b49ef931a10bc4c8467793ce2e944f786770222283a33bc67713df13fc0008a5893cf11f424084ff13de279c3d249ef93fa27bc12b89f6948341743d248d791ae237c1c188e0945b313442f49fd87fe42a24f7c4ff12de27bc3d249fb8dc2) (ReplayFast.packedGroup 6 0x20bc10f8822a29b22c441282b11175443e41188c7057222ba41dc83b221d452e105913893031a0c33f8980a293239c4758461105944be232912ea28f26944b282c310a13f3e2928fce9c4714bc7114f8f8ac23e3a4ffc4c913fd3b962ef8ee4a1ab13ec86a50e1808e43826f3c4f51bcd45162c3912ca287068424e51418026005c02e513f89d613542874913922e10bc489513d808e2e0a1ccc39921f144ee275857492e31eb47a883e7079a359a420c9731082116c4b85139808a37aa89bc17308a144d623590258ec21c623c3c7430f0e14da3b8c42f11c91246341877109213f3e27a9024921f3f3c487448d831e038c246512783ea449a899c879215a221284dc06b213544c61e883e31c7d35961f483e1079e3592897c4571055225644a88bf043e2382695cd231a660f646954e1f898613242678e1e9bd713d40dc4dcd9b9a0fc41ed8dea9b9b375c1ee8dcca25b13ac895c4d10a1d44a644888bb043e234a893c1e718cd2dfe5bf8c6ca24b07d47bd497d8b6a25f27dec51503d2019c7de807c9c47131c71150a3999e21ea7f3c41908793b3e0c88ece929f049c092894e9d9f064c85149679aca0f646a5495d92ca259c1c1895c9623038c5884d19868a0de25fec1e517f9256e0e381fc9077256c15982c31075256e4ad82b110e11c1e1288d328df3346438382928d870ad47678fe70d85098e37c8262a2470b6c76d5121992a029c67451118cea19cc29281d9222201b40c2511f85ae080a88ec41d0219337e66f80a7191528be07d8a2ea23711a47844e639cc60a4a84ac16b0935211e15a82b7108d401e0c480e1200d210e22c88429b3734841278d9a9da31ef4206497d81b60f1249bc2e103f524c687f84268fd724c43f5492b899e1aa209cc03f027120660b4849c8feb199c32f8ed08fd71fcc3f588028fdb1fb449582290fe91fb63f6881892634254498492b92fa087449b47eb843e1faa3fac22112551fb63f6821f0fe944660688406a22f08a457f51159dba05ac13d4931926208744b350078466401a1acc3a106b136662338d989ec7068404a8f62a2271a1417d511180de441a887c84512920ae44bf510d89e60ce2885c09506f10ee61dc84229aef35dc2c0857f1c8d36a670c82511b5144260fe91078a4a0762882c45b08ca263a87cc1a11d1541ee27983309f3305ac83d493b895a3e6241ec0fd01f624ea15ec2af05760af441e50a383122112497c965125e268a0a7c18f029d3e6625785749ddb131c776492f843e24ba106c6750ce6082c1068f989ecb428c4694eaf8cea19cc87c8f651d5d440e0078011013d440606b8297047943fe02583348433224410c87d0a1fb0e7c05c50fb8a4a075286ec06f03093d1e0c78f46891f038c234867f0862123a825c16b21b9398e731904a891b10c4232848c9f930e747e450f98a4a074a87bc043021943d60f781ed197943ce1dd90408eeb082c3ba502983de40a2878c465091d4396872882ea1df23b411387dc8d5719fc35550ed8c8e172a875c4eb0a1d220625a84b70ae91e7e0718191058611a43cf870f0e221afc3648880820f09e413b8107037143a633f80e108ce123a873c0b9017631840958155006240ea86ec17b0175430e1d080b8a1531534324414d88d20532771c2b321591aae0c9843101ca118c355476f8a3615623b6c6670cbe1932247c189091e1dbc3b686bf1dc62206440811aa00f39ac15c8125200d15ae2b7856a8ddb1a1414381910dd9429e2e086048ddb038415d86ec8213108c20f81090669424e2da84b8a09f10bc4844fcf921a0e0c4824f939d360a2a7b8c04f04f924a67378424842f24a410b8f70925324a410c87f29ee31fac111892891ef109447b841e9ecb01b40ea46358742165a309c0e5104d053631a8613029936667e7904a9523224410b88ba82c307746cc4083810605842868a909ea7075403680b482c305841d08082952315242cb488f8a920e742cb448d9eca12323e3c88f0f8e1f2410b87ce911f2a441118219111d058643d808302c21f42560c10b04f905862b482191121046607082c71a32119c3b7876d0d7e3b8c08c816115813d1e163814e8c73119c68c82c70c7132ee7a3858103da32ea7a3c1ed19653306070904e96df3d1c24848a781fa229a444c65f0cda1f6e14486028ab72dbc2c08b5e8107020c469408783da07746604083a146156c043865f1d4641a4144819f060a0ab429786670ce63dc4049808321ba3cb40088f531f261e441c0834f059a1f6c4444fc1808e0de27b8d0d910f5020e0cf8082920705a422846c183261b0247bc10507891fa607d811e826b114c226813507851f9e3438f710e791f7e3f487df0fce23dc48147e18fee1f844874f99a06a06127c8c2a103093d8e1cc80ba8d831a0c3b88492823b064407082bb0d8204727adc0d7030904e62748328826704e409983c49d8300841d8803d1d813b96085827a99af10e430446a38d461b625eac021004e31b2354c02f0d5123ee2748bd4810f021c75188fb03da07bc667819f1ea6020c0588f910cbe067c1829069096212bc144909319ae3b9402e90a91ec53b96018824f197923ee487819f1ea60e5c0cf8f530106197c1829069095e12b42ba90dd006200cc1cf8381121a1a0c02988fb085210c448385c7081d23ee13f811f01f60a2447d492d81ae)))) (q (q (ReplayFast.packedGroup 6 0x267e23d8475185a0e2c3a1872e80af015c4cf8a2a984b11ec23c8475136a159c348859297a3174c300499f89b213541c085970b0211ec23b84751316268c571899e964711e423a84329457015c06684d514fa009c26c8c5903ea11ec23b847908ea0c5418c8c25027a3124317846f0ebe1d9c34f86bb01022c8c0018007145602841918fa917a130961c08a7d18b211ec23b8c4906b611ac6128ef910920d144274ef9828a3d8455f47878b76298202bc057019a3be45d684d117662e9c317847b08ea15fc0f7878707153be602b80cd174e11ec23c84751df22e8c1f084330c5b1d6c3a2862c9df32e9c23d847708f211d47c18b9f0b420f541d68ef90e9d3e0e5d38f83219a46028cac72906414336866832118be2e32866ca5708ee11d4393876308da05148668aa0a3032e4c282c47b08ee11d42c0838b0e821d243908781067612942824f8389622e9c1f78f83154143362588f839b5a2e3427283210d3e1df428240579f06015a4b7c47b08ea25ba7c5c75906213e0e23d84750f363cd638b8ef98e8618b277bc47708f2265a62fc47708f210646298345132d314e23d847913092ed623c847507ca0c2c3acc75908652c5623d84771769015e066805718be134458a84bb1dd628c40178ef8962b1c6c3b18b15146228941f585a2962b1c5434f84b1097611ec23c8023162a314c1f283eb07e230cc6108abb1b5a46a45e54c538976314a62fc4bb145631241f58c53815e1c6202bc05701992f7623b898e96c70f943a5c3eb1865168e23b84750e95015e02b857f0b45015e5b1879b0e2a1a7c5ee84d118a6015c1308ac498a711ec23c8039008e0c8c5eb4bdd84c22afc25d802f162a3094018879b0e361d8c23b847518922f741f5846d186e04f47394bdd8f361c6c3ae847908ea0f942194b1587b22c525b1c0a1097611ec23a802f23020c3a58ac3111dee216e23b84790b420eb238cc47b08ea0e3438c830a88d711dc23c85a107aa11ac58a83ac88d711dc23a862f07aa11aa3d4c1a100b11aa623b847907b2168435483128e9718bc23546a99dee0eb2066c6a916c6033412b8aca8d531aa45dc80cd159611ec23b8bdd146a216c3a0874b0e421aec54380a90f522ed45ff47a986a2314c63181f50f5130b623d84770a260cea42dcc2d10b6317a727c7250e8a310e057838c985b2f7451a80cd159617fc0888c4297bb30b43a0869f17ba1aa480e8bb8864311ec23c8320985b11ec23a838d0142017a5dac06906792d1e58a846c93ab051423649c188ee11e406183ae935f0cf40abc7210ebd03360668bff02ae1d0423d8475071a02b4543496f8af60e2a42dc47b08ea18b62c0838a82af11ec23b8721067a01a454340cd968e469c23d847502ae0d140668988865b11ec077c475131103366318c530d522ee401a8381065a3d9c62f857b08f603343498f82819b3d8407780cd08a203dc32d86670b26216c4d7846913810cb624b8bb50932196c7b0890282af2d1c62986a9177200d423b847907023cd40ab8c43092e2ed424c865d1ec205ac616842312dd055e79a86a917722d1c8d38c63006a11ec23b83811ece317c2bd832d13761de43168156865b469c63186a917723d9c62f857b1e6a11dc23c8381065a393c4ea432da34e318c3548bb91ece317c2bd8a87006a3e2c51a90cd065a3d8c02c50cd88ee0e048ca4f35968e469c6318c530d522ee423b84750702272479a8f6718be15ec2cb89de9e6b00d462183cb185a433479a4b47a34e318c2bf86a917720fec5a39041080211dc23a8381133a267c34b84969f1711dc23a80a9133a267c7c587fea32b46544cf4b478d522ee41fd8c2d0792469c631847b08ea2a1c5a3857f071f02b41c74b478e821d345a34e4f8d2e393a8d4c03d0645469e354835117712d1e23b8479075e0eb450480bf0b3e090c5a34bdd88f611e401c804706462f728c0c71907191aa6267847b08ea1e6c2d187170e860e3411386a88b4711ec23a9180876b168c1da51a58d1e0c0a8d1c5130681468600f8054a33f019c5fe8207094607020d7c6e3035d1f9e0cb87e6a33b16fc2e1856aa3370bd42ea86788a9715042a551918736024c746805180a246428ccc50d0a1612e28cbc5d30c05465634b8567093a05b41be519383da07746684d1584c2094468a519189f60cd28c7c5db0849403614e900ca30715a47469183042146361ce849ea31716bc11f50c1a1823a328c4c2111d0202640dd5187802a025c0dd8e8ca30b16c42d68678a307025c0eb51818f361c641c5517f89e206ea8bec4f1051206ea38cc7450e312d6e2d385a50cf11966348860a891719fc23185bb0c2219642454b5996b62d640c2517b8ba2173c25c51798ba610dc300517796263a6456151758d2a41a28b9c43b034545c63448648a2df0e841ad48f78ba6109208ec2870239042625684b1021223dc1e28017066945b628f834aa2d713dc33c415782ae0d2c257851f06360d7a34dc69b1801055e1ad815706ad41ee7ef82150ae641ea8b4c3931fe9459e00d8f55008a08528b2c4ad063527de20789f708111ade35b9076a1ff12d487f5163895a12cc2ac516180b60104023837ca2bf0b6c8aec5570ca1456e16a8efaa2b3199c32d8594a1c7042c37e8e9b21aa438a8abc50d0a163b828aac4150521454e348859aa2a313bc287514f903a) (q (ReplayFast.packedGroup 6 0x12e02b835508ee11d423c89d30096057c43280e502c6276c63781e313ca0e2a0b1c62908f20d5423a8057009603940af886508ee274c1e481630b96169c7cd4163809611e423a838109b6135c2698c2513b215fc5d98ac503c630a41e98c4e82bf11e423a837512ee0bc4071813d079216e432b816302be1954078838b06e2276a1c5c47908ea11dc4e984730c3246748cd8679128617941418a9686eb038c09e847908ea11dc4e983c90cae11cc0b1815f0caa0dd44ed8619233a03c414389e5152e179433c43758b720dc21aacae31dee015e1c0805702da0d542eb84391d150d561ba8381068a0ddc1958057030211cc0258b5b0ba619e431083bd06aa135c25c437580ae05ec0ba804b0b72195c0b1815f0caa11d4336866706ea109421c8f9b1efa21444d28371858e115202bc38b070225bc1c580570a0a10641b888068a0b0e0468c445588d23f9488d43bd89b612e21c5c74100ad0de673e8b1480af015c1c084970bad0dce26b8ef880af0e0402b896e819b2d6c2d485a502fa108a02bc057068a033202bc04b0702015c2d4856a819b012c26d84d3019a0dcc5c9838b17590dce1bc8c2d06e62fd21bcc7210e2a1e6a066c04b09a6135c5fd850518b1015e336881908460dc422a404b87020de41de849700960e041bc857b077a26fc32e87a9131a033423d862d1305012e1c083790af60ef44df865d0f5226340258057019a11ec18d800f006a12640b584251e421cbc4c147a98f52052a4dfc47b08f226144c6c3bd15c615ea397cc3707d22afa316c72f07ca18b21dec47b08ea26242bd837900ae0e044c6899f077a15ac4df832b0e9e12e41a48fea937f15ac1bb837d069205ec8c784b89353159c875499f88f211d44cc498d8af60d141c087190af511560b9817b15be11524b7c3451cfd2066210841f02f619b41be47a982d6126217dcfc705f51d1e2b391570cf115ee2eb837907023e0a1bcc75b08ee11d44ce857b0e8e0e041bc875b10321ea41e48fe6903315ec3a3880787021c621bcc37706f2199c7f04719889a113c3338fe88af711ec23a875b019a1ea42bd875b0f521d1c0258057019a1864226845302ee0f2423c847508f626d41de841b0c3211cc38c85f90c922e2433c47a98eb611dc23a87a9100e10dc4e448078eb61ea423d8475100e10dc4d6480787021d1c3d488071cfe0ddc0ba8419089d201e3a387a90cce3e043ad847513211ea623c84750eb626623aac68d0ea91d6e21c8ef70e8e0e04570843918a51d5640c8f6e8e9f187431084b88e8f11e423d8747068a261421c847b08ea1d1c1a289888e3311ec23a871913591d2e04a837c8e8f3bdc3a0c47708ea10e44ce471998920fac1f78bad20ba2afa2ebc47708ea26722bdc5bb137d146627685d709710e2e2bd899e8097033402584bf07150e3e01a83fb06350dce4b787430e2e1e6a035c3eb189d012e035838106ae0e3c03580cd097e11ec23a804b06e63cd41854373819a01ac1c7804b08f611dc23c847514ae2e9c28c8b8d06e6283451587410e8e1d343b1885b08da2e7c0a2841915420fdc5ee834513510dce4f58373173e216c4fd875486e7011c23b847308f211d420c908d1cf612d41a2837313a60f1c06a80130f51012e38c8ba707aa2e7c1f78aa101a2295c1e4847b08f211d41c080ad071a1d0434f8321171a10646d683c1096a0d148468807136a068405b804b06711c6625f847b08ea0fac1f88a77157600a418787150e2e1a7c3a183210e9e0e345e58031008e3aca1c7c06b019a0e3c38c872f8e962e8a38cc4bf176a18b61f08ba6871f01ac06684bf071e2e8c53980ad0e310e3e03580cd097e2ed45918a57071e1d6a035c057019a11dc23a862d168e0d440358a7318662fac58a87330e5e1a943b187431456288c7a283c908da216c0a28c1d07f62ada035c057019a01ac1e48a450e821c845298b1514ee0fbc4c64a5387922fbc1f7905d1551291602b806b07923d14066874f07de26345158a44931b417451d474f94ee28ac512406b80ae03341c0806b1e8a263442d874f0ea21d0c3988a5314562c5450b4a5388f611d462189f2931b3d1423d847908ea294c53689f3131a2974727832094a73d1423c8a53162a2f9450b8a2b0e821a7c836898d177d294e7a287330e5e1d8c3a18a2b144a3d1423b847508da0514522d05d13f128ae23d8475145501ae23b847508020fcc035875110b629b46108be515622c540a287330ec611b2035c47b08ee11e423a87310ec23ea453b8a63147611b419e806b028e018c5228a5303ee1b34006837b1eee26e421a89b29f531d84398847708ea2c545f789d515512d1e31680cd08ee11d461e8fa91506313c866840107e62b146148145168e216a866ca831f5218b461e8057019a11ec23c84751e8a28c4054838d0e821a7c3a6906d10b62f5c614898d883226327d4c0570792033418d8c4f006a0fbc562462d819a18b47d483e1189d18b623d847506a243341e4862ca19b015c066847b08ea3ea41f08a7717de2c543978743071a02a47a28a249f5311ec23a862d8c5a2c8a7c1c693092d3be628f84b8945702a41c6474580522c54396830e8a330c84392838f8e8a11ec23a8581071d01ae23d847700d614641a1474993f61cda284c68d092d055e61681570b450e2e2bd847b08ea0e2c3a487810a11) (ReplayFast.packedGroup 6 0x166a4f5c5a906e5279600681d300da08524dfc0930429267e04a8567073639fa4c6c84715b51d1e3448746908f46742e18ef487331a4c21c8398907312648bc47858bbe2b023adcb7718b51bee0e487b682030adc11990010df604023a9cfaf09c11ade0c280b300bd18c61b580508a7314348bd424d83763c7c0248e80846b094412f82611a2507a60f4824f04ba369a0f4cd45049a347a0f2c4af096e172a0d5c0111f1106a653881a9187607d4013863100f20bcc17b89ff0db21b7c37386b90a722c1c84f908717d106a60d481ab03d22dec03c82f302de05dc17882350c8e0b7c1708a71004e079401d8a21184e0552318ca7105e630c40be818102de05dc17a8145156a3ff4599824715aa2d6229cc2070ea50ef615e8847107108de034863083cb076c03c875b077a2c1a0d4ca71035230ec11b875b160e08d4323802f05e60bc40f282e1027a1adc750423796f607a60f4824d166508d64c68c4083e30fac75541e985e60bd40f88c4104c23ff455a41a985e60bd44c68c41035241e459941a9933e2c1c28a84c700f229c401481e900ce08d409e907703521aca11ac99f160e29c41268b7b00ce07a40148515098e01e429c81a98dce2a2c3a98237046a12ac0d4869c8a730bcc17887850a7218a4170499f85ee0bcc84f852f06120d724c6c98d04c22ad24c6c2f305ea09447fe8b3292fb45545ad497789023eda4b7c0931287066483e43758126342214bc19b06e9032e06580f2848b0a5c12248f98d320c0a479c2d7234923c602886fc91df1a648344865895a12d42e5480783a201b486e47c991da231c418821f0562226c0e288b88f53175430446e99b9a34aa372c4b3096e090c083466b92fa299a331c66d227209ea325c35722da0d7a280cd151b56093c6a740039fae000a1acc4cf0986374a147c2f502063d6c0f0c5d504f106b67a18594835707840d681ab03f9078652a81e1014e282c14782f705e6427c5c881ab1762144c0d681db00f227fc13386d90afa1b8c3908bab11f62b0c5c58361206d0a3e17b82f3213e2e440d58bb114aa144c0d681db03c20884133c4c913e227fa0f0ca5505ee0bcc84f8b91035a076c0d58bb113fe009c0efd04d0dbd06b60d582f305ee0bc40d68f1d0fc20d643e341ad83562ec457a8a4303c206b45b382f505ee23bc17988f103be08cc58f41df8cd60bcc33182f103e2192416f41ad85ee0bcc47882f111e619ac33182ad05660a3c47c8b1f03e2192a0d5c2f305ee0bc40d581ad20fe2bd452181df11e60abc47841c18032004407641ad83560bcc17b81ad15ea14840ec80190382093458f41c185e60bd411e41ad855a06fc0fc41ab80f22d9c3ad8af5148606ac505803b0f52076c52a8a1b038106ae5b3875b14862bd417b85010356077443941ab8eb6290c57a807903b629540d6802717221bdc37486e70dca1b640d284a1099a06ac5db90ab0bea099c5a6450196ce2eac3d481db14aa009c27086df0d72155c52a8bdb05e60bc428082e08f532d9c5248bb70f52098454f47a985e60bd47fe90b28eb707dc83f41ada14229ec0138bdb00f206040b782f7148606b401f8b8b206e0dac5cb80bb015a1f220d6caf500f2290c0d646a78d2216622bfc0bb20a114d61829128819312042418454818319cc3308598811329e44038ba901122fc41a88c5113fe1b7475690bb161a1454264875b069a14d42bf8c0c8113022451388071752431c5e684810906030426484cd18a231541a990cb20c630346118c3506c6104c4c240c194f201a40448a27100e2ea4013875b034a1b7c36e86b91d5a0324060826118a9032603490c7179a11f42418abd00023d9c85f8c351846104c03e80a120b230341a983a516963142060c6df218e2f3406480c10d4e00fc41b8ae681932af47e98000811329e4013875b090211fc04480c918aa13343d48bf121762c3403381a50db21b7c38e886517520c4434e83c907b202fc1e08c2290cb42ec586834d17fa02a460648199fb23baa3d4c0c918aa133453c8069004e1d6c5e740c994f2009c3ad80a701922f34760829109a61ea45f88069100e2ea403e80890d661a74060905f1579201e3ad892a8f5342ec5868bfd099e13245d4835118a1032604480270eb612042418f5715ce03245f890bb161a0ef610381c081931d6c064892b17510326034848309023d5c57380a70112009c3ad90cb184601f435986b90dce1a7436f919f018203244ff8b0d00022cec628852109de16ac1de40898902120c01d803d01111d6e0f68a788183030c0608b3b2122308a3a0c6730cc216541a9859a8e5f171456d43b38b420eca0e0c067035b1cbc25184a1035a0702397c1a50d461b6425286e703811c6626183b11f5a28a2351c6a303491c0e070882e8c5b1a642ca4263846639ac07382630e05188686a809d00a1169621d849a8af705ac76e45058ba6107a24cc5c70b8212e2239c2f70ae219e21c5c4391365012e025875b07151156277833087170e047c1804a86eb0b547d8437197022da41f68a9a82bf1d3c1b9845280970cb40af804b07023fb21aac19f0601057e0af85d68693068424c415f8d26012e0af85d70692057c025847507020d1438c83b713210d260af899e82c71d3c25c834908a5057e1c0815f092e10d4025847715c6263a0afcae31ded015e2d385a91779))) (q (q (ReplayFast.packedGroup 6 0x12c5cc4a1d80962872603c04b1821300e0258c0a965b012c5964b0380962c0a534c04b14d12fc60258c1497c3012c5f04be98096300a5eec04b18312f0e0258bc297b7012c6034bcf8cfe366208cc18f02312f362928eae977b076c7b242c7858e43a231cc67f0c712ede1f49130812b025473f4b7580962dd20a6c12502992ed621d84968af707740f68cc284eb09dc13a865d0af52ec621d840a967b10dc47b4971885e2cf22c8c5e30bde19e22c4c5890b222d6a283c4e70986141a4a3c66d0cbe18022e8c5d109f91eb67a887ad128e25c2311c61f0c4646621e7c3e5079e384a5d5c3e107be0f2c70a48e188be11a423289e08fab33bc70081451a751f2647087c90fa92ea63499142972f1a447ae4b9186fe0e925c5c2430a692dfe8938b7e9713175413d43038d2a0b241814b7b8efe28a25bbc193210101667ca8058967b03f459e43d187a2384a5a5c3cb1a8d2cee10181fd05920762248c3830aba1242591c1dd03da332a580c1790cf12b7e2ea827695831acc3908932956b1a5477d49f1804213244f881a494f707b449549eb8d2a0c0a4c6c6650cb618124b8cd6f07b638f24a3c42912e122fe34a83048d9710f457d8426846b1a5460041e9846a07a235bc27103750bb607d82ed0d964022329c2d71e09053607385bb02990ace71c8e1707b239120cbc19705663d022efc09d0ca5159e69c8d41088234f22adc289060514d614485d504f205ac76f41ad895a12d428581ac877b175413b8f59020d0e661de856707320bdc8638b3b1cce177c29a8b010ace22fc2948567117e156c17b90c70d6d22fe3bb86218c423a0235bc62109f6399c085901903ae39a415286b68a6b0e6429a83bc8d9f20fc4b486f9128d0636380818c8ae715447ae455b9fbe3fdc73d453580be46442a88658877b0e6417b90c7077a13bc81b9151133e422c7fb809d0ae612bc25884d109aa3c4408590190a6a1b3c8a08203048609e42ff8ef10846156c35b8e7f088a3db22adc44902760b6c785453580be0ef41cc90371fee3c445a38ea2877b0e640238b2300be01441de85350bee3b9c023805d00620e5c5864535877a3b9c0288047218e0e643108fdf1bce399c78a85df00ba00cc018810b09f60bdc2118535169602ec7b58ff3033229ec4c68adf081e156c7e6484784be07a229acfdf1cce042c2ef84231dce014486386211bce450427d83971e2a073c3da82f718c202ec73f8f6b0332263417382a70cb6111441c8b06877b014402383990c423f7c6f38e671e2a177c7b1805d0062042c27d82f71d522ddc59f80b3033239fc29583bd0846424c30385c713d622fc56043bd9bce01447ef8e6702160e6417b8b77167e02cc0cc819f030e3aa402390c71e2a177c7b1805d0062450427d8847156a3fcc85a82e1077a080c21b852f1ef23f3429a85811a86095c6e045359c0214d48979148956b0bdc3da82a30cf210dc2f78fcd156a21ea5bbc051072e31825b7c197050e3eaa5b3cff7170608525acc679088a2c1a5a6c1f705cd2b7e2d484d715bd2d2e1cb8050968f067c76f48478d12211c8cb4b3b8732011c591cff717060854049805e961f0b8410143998732017a583d18507892a6e71a829f1e19087645d821d1121236684f835c8bbf13dc2ef908a912f0e843ab481d8436207239dc8250d8a22c2369c3831191166e0c7845b16dd14d658388de87330e6429a8397206d14d62cd83990166011c1c090d5063a2c3c59182f10d2a3b7c1828535203a0e7c1cb8a9b110a225c45488d90592456c17780fb08f63e3c04688b5105a1cec09281890da52a6e43d82ad15d20b248ad81fd0a5e2a6a599c467031e3aea54dc8d3112223544588a9b10492c8e2cd912896231a2430186090b8a10f2587c99f0b360e64059804706de431c0ed87f705e21a5418286790a6a333c31f9163072e3fba29ad019133e166c1cc80b3008e0dbc86386790e8e14d24cfc4f70ba6422a3a3c529053a0762325c0472039166e1d08399a18e192c58886910ace166c2cc85e70bfe17cc277903720d2422c04a899f073210dc28f9199017605bc0cc8b0f0e8e16bc7348b1f85c233d2588cb11012a2b648944b11808e192c7929037066a12d4588869522512c468a09129033e41a476f85f704822c362ad88d28c97431c0238b0d22520bc434a819f00ba4064182803318c2412c59f9037067239ec19a8b830c0212b425a86790c7a172c0a5864a961b1a442b3859b0b3213bc81b908b012a267c28f8b0c8acf159c89e4b0d8d22412c05d9199144e05bc2d88976913f0a0c44f451d8a36147433c4b0791c63d0446e4a9b8c22119c0c78a9b1d76081c2c0892b1b152bd626b8ae78b52172a570cd6f04a2346a56fcf13097214847404adb84e63e42560c8e911c22c444174abd8d12182255ac22515fe32ea54fc51b0a423dd254dc67f08ce398a54bc22511d129ee367820303920b845298ada85ff403417f867881b71e1406d8e9a917f35dc45f8de494f31a242e54a718b520f121dcc5d307712956336865f0c11294e2df85c30971292616a8f18948b1b6c25290a49487068405d48bf822635723e4c229117d0ef63e483bd0586443a515cd4f07c2352a19cc4f70ba60ce2513c5d30845288e10a8e8d1443020c3b749e58a42279250dc1f70d991bee25b86fa941700b418749fb8d16) (ReplayFast.packedGroup 6 0x40423e847f104e237c22d88dc814b029407f83d70796063c0f985f309b6417455c41f3814a063c26d80ff07ae29020c7c1f301ff0294761810101fe2e841f680f1156503fe0528ec309b603fc82e8ab281ff029476189fd13d1029607f86690cc2120423f84830c9202948b6835100320f040c7821b185e0f4c5dd421b87aa1c3a0c7c6610cd203fc32480a5069e155c2a6818302e211fc0c789151396089c05d880c831f0404330866901fe19242a68557014a120c1a7818f030611f40b8845b135a245c1b2838704350d960c1847d02e229ac03b821b8176203a0c7c18302e2218441a822701761f0a07fc10101fe10ac43140ff88fa11fc47080ff08ae117443840ff88fe11f4470886d08c621a2052c10108fa11fc05280ff031e086c47084650a9a277a10dc47f109d063e22b845d08be21c42a6886e81ff029423e847f01fe117c232899c81ff029407f810108fa063c1c18850831f11f423f848310b2115c42b40ff86ca063c75f821b07de03fa10dcacd18360fb410d436587aa0f4c60d821b86a62eea0c7cc2f180a0fac1a98ba0814b04041d488270cd21984080842b10c619342a685570a5e11f4240847f09060d9c22d818f122a270c4d586d513961a0c1128841059a254c175812504360d94052421b8d0611fc24089c304361e5c3b9842f0925086e23f84831356157434186730b0a089c0e1821b101a069c4df89348857040423e847f0856311c42f442b88fa11fc233846113910ea60808a6508fa0ea442f814501e22aaa1d4c47f220a212c080c17102f204040aa40ff87522b341ea83eb156603fc55143a987c22ae2080c3a91d7e037c334866108fe0404000868119a610ac82e84db09b2192454490cf150910ae21585168d033afc06f800114de0f2c1ea83d314ea2a2452c85f7006a293c7e58247149904061d481db02021a0440b881110d6156439e858f21761da2435c681102e12cc29f850e8ed3060c0b880bb0ed2305239ec3a903b6040475388171d7e060c39e85590b1e250c1ab87691ece032460484131789205e66790bb20ba0d72408d09905a60ea42a681db0ce630744f281ed03ba291a340c4d109aa0d7485d8cce8857000468c8816820311f42159099102225cc16589550d022744240847d138a11fc4e4866102e23b7413f81011dbe250240bc00119a60d44532481188fa10ac1d48183044a273c1118943101d1cf60f68a6e8d0311f4215847f13923afc84c83a90cd2198416c89730d0219242a68225139d1a06323851688573afc84c80df0d020b4c39e800114de0f2c1ea8a75151217dc2158a4e8e7b42641d4873d07960f541e988111ece17cc5dd481194ea311432381f5187d1cf675f9099075229bc39e8c1f07c230bc32381f518551cf675f873c8d033afc06f8681102229bc000881716ae21ac61783e107d6307c7b38ba090d73afc48985ab048e2cc239ec5f31ece30bc387c3eb17411a0623e847f08ba239a215c0df00022a241238c1314990ea61d4817102f205521d4c42b0e1e426423e80df1d7e1a0416d82d9075224045378001102e0a1c5ab46819d7e426406f870f0d021174215847d124e204416a8a6f00021cf45ab8817902e17fc60f481787c217d4617473d88fa0a1c4bf468188561c3c84c82ad08fa05c40bc847f123e0b5416d815512f20a1c23f847d13c216ec3408ebf01be1cf41e58b5714de30bc2fa80008e7b037c23f847d0902274c0c88c5288571c3c84c847f08c6115c39e842b102e248c16a897a902f0b6c16c88fe8e7b120423f89d705b6246a215c70f08ae426421582db08fe242a215c70f085642641568b6f03060e0478d87688e1f1c3c23f898e8e1f4264156847d02e205e440b886b0e7a246416a815512ea0a1c4ba8481138e037c387473da1320b6c43f470f8e7a1c3c35f897090d7245c16d89d0902f11641b343a988fa120423f891d123e0ea448b481188fa120423f89db13c20ea44e8476989061da422b845913620e14408476988fe120c3b4838510d51da64068463102d1b5623f8483218a26aa28bc7690daa42ec28b46d583ea1b523b4ca8514de079c22087689a3311045374d15985e09445984b35966a3112689cbed0882307a669c17102f2055442e80df00012cd61288b3496ef03f45bb447199a611c45664cd384c2093c5a440c7881e031c2034cd18b8a3cea665c3c50b5218543264cc98a7e152425c4cc38a86154c8bd4387870a0e1c4e74cbb83260384233900b20110c36016830c96f72dec8364c6f84a2334a62ac2611a21314e07e873498a335a47288d4a988710ec34bc697073a125a620c4d721d92df60988e709227134c2e5442d922610c4216891c809f013c5be4c3b9fa2055261bc0730a5607520a6c6110299077e0f680a70042077c4ff4c359d7a04ea618c435093605ac0a54c278b520fe41e14c2589e2134c2f68e9716b6308e29484b8983b13c428744f389e645aa60cc5d5086e438a60ac1dd19913046655826119a1303674b85290931302e1058b0183fa428a3d3c4a90f4d1c8e5018723166d05de0bb8b00979f063c5e743cf87c20f3a423c2ad108d2f36014830c92fb01e44be40cd89020332106c20d17992ed63498bb4955b00bc75043b9886e0ee22adc6950ab5091606b824483e3132c0f845a58d1a16924c0c6871301012e0258aac9733)) (q (ReplayFast.packedGroup 6 0x29406483c9143242ec500872313e90ea6000810f16a642ec1a68af3149e1e545aa40c796ca031c56641f3819202dc05280c108020ffc00081f304b618bc5b2810f1599096e563810f16c105fe05b80a50182100400080c907e62acc5ab810f143d032605280b7018210041ff80c9000205fc5a88bdf04b62a9a0bfc24b014a02dc06083171faa0fcc20083ff156605fc1d4424b816e029406083ff0002098412b8b64830702dc05280c107fe1984334852f0c9211fc22089a082e31104060817106a6060c23e847f090602ec5fb417f81820d4c1a880b7014a1004064847f09062a9c5578ad7155505e6390874d082d030605b8001014a03042018179169e09645dd417982f202dc05280c108060f24267830b0e3e1b84556825903da2a220bcc0a5016e0304201800107922d94265830b0e3e1b8452781ed1559030600080a501821034848817915322b341258a9482f34244000817916ca094c58d4179a122096c1248b48818f043c51b40c18be602de06081790a1602dc02f8cc9159d030606080c702f2142c0bf4387840607f40e582e082ff000433081711dba02dc0bf8a070aee000425c8cc90a220d9c5b0417f8cde00040bf827b1e9d05e606081830ce60854330817100023b7489440c189e2031c00080a50cc219bc28785770c0a02dc24c8cc90a2203041d081791e6e19840b880011dba070c5b08a0706cf07bc4f841c3850e22ea0bcc001014a19cc0c1817f090219bc23f800f00260c5c0dd81b913ee09e474081cf1825030627880c70a1e02dc66480c0818f134c06340b780020294330866f214d000623e8481090600040d38f57016e0d9c1d581c3052213c40bc80c70a1e0e1c2c78bc5074f121c468438786ce120424180011eae05e45ef84cd014a0f2423f8bd90c5e0e1c3c5877b0b7a09442d08b251dde2f1a1c3c3670902120c0008f5702f22f7c5ec862f034e070c14884f1016e031c2878577099a14cc1e0851317810e0e01880ec86cf02dc00086610cde05e43008367000209ac1c184f11ffa05e405b80c70a1e1054330842b1cca0a2a1b3c38306ce42fc000817909e202dc063850f082a11f4240847f166a34541c384130926265a1b3c00102f202dc052840721220e9c1288366818f029425884d5018d0e0e1d98291016e02942fa838308151056334866121510ece05b8001034e198433784ff082a18021b2c5f5081d07ce51b862f146503fe07f89a482f3069c2fa9154820342f41a540b78002029408080b7106e0c7c1c1840c816f00042ff8101014a07cc20087a50cd2060c330847d02e205e42418155085619241a9854d016e41441308c1a83e700042ff8291034e070c0f980a507921304221830a83e717fc000810103e62eea080c1a70be64552000c001052217d408040018202000405280df02e205e42e281550855000608080a509fe1e942028001082a141c3c0871d0f36296210dc4591055063e290864703ee1562080c101031e0d9410d84d1014a17fc06384b5076510ae23e847f229219dc22d845910a90ece54e850e874f2eec53d8a8886cf2c8453d8a4c84370e9c1b2821b020202941e4847d09060e9482885ff00be306c203909106cd0e9e0c78101014a0d942ff84072122163c10d805f0aa20d5c85d83a7232621ea1d3c0a507920d9e266825116422b4c5978a05007e2e721b2c21b031e0404052848108fe0d441a9836708e23bbc1b24367814a42fc2008367181230145f1841314250d9e23e848106ce0d8c5f68be7090e104c4cc436788fa11fc2418989130e121c689421b8202063c10d80c906a20d4c5ef8bc1178a17fc5e48487019211f423f8261154e42fc5e3844111cd086e080821b0bfe2f7c052840721220944592421b819204020c7c1010902120c0c7821b08aa2f7a10dc18f06ce040405283c9099a086c1d380c9154e2f6485f862f178e16842de87990f3a1c843a68ead07822f0422091a300160eca1e0d0bb15fa280c52f43a78902120c22a8b8e84370294184818f0202094410d85ff080d086e240848321221154592418f86ce04041d483c10bfe029420380c7074e42442cf818f09d20944569418f899a02941e4818f06160944590418f899a1c542558251031e144c28a821b21762bc21e0c10106ce0ea405283c915da31945dd84e91c460c2c38a85ff018e167c25585130a2a279a1d4c6610cd21924052847d09020ea456390bf080230ac61f841308560e1a1d4c0a50cc219a4324847f09920f0420083f3159a2a3c559862f09d216844d08ab308822aac85d83a915250f0633086690c9211f424083c1159a311485f8387185e104c215c42b092711644cc442b890211fc4cb43c188fe18bc1c38ae5157213a485f8c1f0b42268468990bb16120ea628b85151d690e1e23e8481070e03fc4ed438788fa10bc4d2436781be04041b38383a12211c21b3c0df014a0d962ff840a8437120423f8b291dde2f9a0c7c48108fe2d0c7778c2a82030a44261818f0202086c0f9c1f314b1086e14880a507920c2c38f86e109c22172080c741052207cc334866104360d4c32481011509086e0c1847d02e2120c2bf8a6a83e70984000418f8522130c23e8483031e2eec3a08a89000205140f68b45014202b41d28c1a831f02941e4830b0e3e1b842708a88820318bc2be89a681ff10bc4cd40a5814a) (ReplayFast.packedGroup 6 0xeaa2dec14f03b60b9c2de896f122916f617b916316f2024c0cc8a23016a1c8c0c281bb020616f24d5ca97118526a622181ba92e3232c46a897111a1266e3ec822711d1265e48a83a121a5263e1f686d492f71b541f88f3c92ef02b405781dd18cd187e30f84b8857f003c15f497592ee176c25c4973a32e10f24b8c4631d75259e28a840c92c33dd432f906892ab294c81542c1858231e40898ca292a71a2475e4943926a16ec699494181aa0f0a49ac93507da0fbc6eb49359ba20fc46fc492787d634b2491c3f107de385a2eec3e707d20f8c70e45d98bba176425c491b8ae215b424c894692331a242f2847314a5245e29383aa91ff093c6d148f58bca17c41d5448183ba07b460841538902054c0a882a691bb0a6c037800c907f0a6c0c247d3819225923b7c5eb0bfa0eaa35bc06d013d07ae2b881ea858b13e435b42c1822a043c6b642bf802e459a0f7c1ef058a20fa0f7c2c1057e21520f5c66d0cbe020c28d876f14a6180a0a7c1eb03de07b40a78cf289db1e541cc805a854f04340c242238a72105210bcdc504c234820a7c217054e15a446e852103da07ac0ed88ff1e96460c7468ff7039a05d40b68fb1029e13442c6858f08e212e427684ef1d9645b447a87d3044622f247fc217054e15a446e852103da07ac17b814f09a2163427884b90a0e120c66a414f854e053c1d088fe829f0a9c2a682a711fe0e040f681eb0fa2235411188bb1f923ecc468882501c2053a48ac8bb04461f4247fc217054e15a48a9457b8cca196c30142a7842e2ef404981db054e085c5de90d7177a15ec77f90d28af707b40f58045177a23740ed80c522c6135c869835515023352153ca23042a154c78985bf0ed909b68bd8416842f07b40f781eb042e076c528857b19e61b34290801900da01bc0e982191522067c7e18eff060a06142ac865b09620a9c1368240842f085c1aa8a9091eb33b4675836319dd23760f5857a842f27ac10b41bd888606f2435c0411f81218e26d83f915cd1f0e07280e10f8521860cc812f02a9217e7708648905720ac3f1485d82de060405d47a58f4a017a42ccb891e9d01ce1ad807303f9215e32e866d0b31210609d8184906b07f414d8202905724141c2890c901f07b4407481183da2042407c8110946203a40bc4c9099a35ea3fcc3630ff12046056880d804e23d4406480f815a01a4508880d804e2c4a403c7270f3b1d74219425b8932096a0aec51302b91e563ca805e8d4f1b340ea90fb09661a9c2874795a03a1e5402080bb033e1e94022879d0fc2407457587950752029402080bb033e05bc3d280450f3a00542858691100e16642a6853f19920b9c24c85150906102c2ff8cf4900f45143edd0fb21451e9680e8aeb0f2a0104022879d002a135456c91290aa207f434885991e86441c8798b9522dd1e76746913f04291e6e466842f11a11e6624182408893149c1a54177889205da3cbc7d1070a23223cac79500bd188e179862307551e5680e8033008a005c1d0913f1ff2135428784b301660d4c3cb87950bea45d43f04795808a005c7fc80150f2a1f823cbc0b3002a080c0fe81d905e60a6c22a479585e245d434a845508560c1414f8a9b05b230d23b9c7bd1eee3bba10dcae104c2093c6da409b88ce086a02dc4d5135200cc3b9834d072e0dfc04d805a8ef7007c85b439b87363a423b9c74b22c11b4e46987d111a21d2c3694769886203941438687057643c23a0c4d122a11cf614a87bc8e47013402481848e2f12fc73a470fa066040c1e346219bce188486a46d58daa1c3c6b383eb1a8d1c3e1e983d51a9d1b564b38d748c9b186c166864c8d4339bc0758b9a8d0313c4788858d1cd212e42ec83aa8cf33b7c34a901908824034182467785e209c413782ff00de0612339c5d50fb504b60c2812d076519be1fe8af48cd30e842a8835e809f0bc429a84ab0906308a000c001009d19860008c2489e7000427945bd800230ea2c4c0010b1116be0008c0c8b2300042c845a18002462a28ec0010a3916760008b588b37000458342ff80020bfa2c2c00115b5032e00080ca8aff00044034473800211ca147c001051d14ce0008b408a2f0004860451580024612283c00116b512ae000919a8123000404844938002305a241c0010b5d1206000901088ff000480a40d58002035223ec0011fa111c60008fb488ab000474a444380023caa220c0011e5910ae0008ef0882f000477a441580023a7a209c0011d990f060008e88876700042ce43ab800219e20c2c00103090ea60cc90e68523283c4f7425ba2f61812002c00b000a01f2044c69308722f42000c0010111092e252833e83e701147c2418f85861f9a0c1c4b50962143a0bfc6db0d4228520b8c1270b3503262178960818f07d449540c189ae063a05bc1d7096e090a052c00f1fe100060608001016e095c3d24001814a0f2405b87a5052200040638b4f1de61c5c3508001018e2d3c05b8291137a3c5a063c0b700020294330866f018e02dc00086610cde1822063c3ff0c05030605b8001014a19843378a390c0502de12580b7014a030420080c706a60d440bf8aab02e22aba063c0c9016e029406084010002031c12d8a32818f05fc00080b7014a03041ff84010192031c2d081f30792060c59b87a10d720eac1d48aab21760d345498a3d0f2a2aba1d5c17f0b42))))) (q (q (q (ReplayFast.packedGroup 6 0x218416f43278cb6199c2c9430ba292026c42a845b13410bfe46a88d108ce2092153cf390f59006e17a8e6d0036061406b827c84d3209446a82c711a1089e46a88911142232445888d1119a19fc2b082688447235445088d1119603ec355421981220c9a0e9c8c3050a22a20b7c455054d053e26084890615021e22b886c81073c84198800f086e0c6a030c8f10f09013e8c381d2801b00340418061009e22647198087029e0a248a28226829f021c041804f001a018471988990d2a3b740b691451d01021e041804f03b6053c00680611c661a5444c82f709a21484062917b0a8d013e027808300bd013e043816f001a013c04182191e461ddc04c917c810f013c00680610b1a05bc76e816b05e2161c2c784d1010630544bb80870ce614fc17184832331013e030800d02de1344290814f03b60bc4027822311ba0bf428b806d201a25ba171c5d904f1013e0b782231d1e00340ed814f00c205b474684f10a42161c2c684d105c6403402791868447018429081db029e05bc178800d053a088a171c4d112dd0326037909680c301840418bbc80c305bc34a80c905ee020c006814f03b615a4286850b00be333c030804f230e40341e0842b204604548144225a01e3a320b7c0831229032604182188177176413e408f8a0e259a041c00d029e076c05d808309a2023c3fb82f70191023e26882f122ea1a542f4851d011e1562064ca9f0ab21914047c63f0926143a041c08f001a05bc04981db0176020c10a84f11e5e2d1c17b8ccf0732053c80c900d09560f0434980c9204505be00681db199e02ec0a787f7053a0bc41129174811f023c76380bb21a5023e0b780bb001a053c0ed87f7033e45d405a85e9011e333c87d82fe817700340a781db09020bdc0498f4b0ad21524268858f153e3dac05c80bb0d0214f40cc82e28a9312041d08658890300342a484d10b1e02e40ed8c6110ba00348a090190d4e2a448ba819f0bea11f424045498d2200340a781db0a92162c54882f122ea10ac14e8cce8a9302e42cc90190fb5032637e80c913550896041842a8193032411287708a8f18fc8a283aa882722d430888ea8107020c87543a38bba35d2193c08f20250bce4df81dd8cda197c30241d189de463a0c9c4130c3d048e338817d0849045e6f68111192100362a3800d00bd023641f857e801b02342a3800d029e076c8a09019199e0744179829b022e1fdc0cf82cb08fa19da08bc635011b151c006814f2032286c86d808d20922c8c08b801d006616f42a484c10a8e0e640ee906b0f021c7446884310621045e59185470732017402188f70f3502362a3800d029e406450d808d0062003486d8a9111de17dc240408d801a151c1cc814f2032286c86d8a9111de09fc0cf82f118fa43640ee854909ca4504029805d207600e422a83a301762244464812311a20d4c177808d08f6064c2de84c1142a1df43c0869f0e3a0c9c20880fd087a045c1e48ef28d7b45ec300462588ce210a14ec52905390aae069879883db189415541dd83ba07b4663467989ae16242e54677a1ea038440e87028a8f151c00682188ce70a0c3e545bd83ba07b4662429d853a074a2dbc515078515260ee81ed1999151e861854682df05bc0c080b48a8f003486d42c58cca0a6413e4195826a0efa006c00d032a0b147b9805e858b065400690d3058a017a29ec68b0a7a18fc22042c59eea1e4c0cf85711dbe3cba0cac195058a151c2b4854d0c590b1600690d31ee624520cac00d05ee053c15685470ad21ddc7b98f2302ea05b404b8049122a3f2434c87570c5a3a3c1c0852f058a0eac30687d111aa23440ca8b3312e2404c4124547a1ae2ef229ec56905ee14f434585470c7e12362ec83aa859b199414c8278844f053c0ed82270d1e18fc17b82111d0201244d44227a2c628848c440f9809206ea006c227029e076c166800d044e053c0ed80f90596017c80c809303ae1e4415fc4b31e5d073e00a82be81f3076c0a78227001a0bdc02f91412032024c0cf80bb07021a548ba867904fe40d4625821508aa06140e7857101f2043441c8d09104a234424688ca89f3334439742cd8d2a14d43398edf059a0a540cd863d05c900361138ec7001a1a547ae8bbc859b1a5476f82890eea12aa113d0d3001a265c2cb41eb917642b446841cd851629520a9c8ff1a6104b601a8e76801b053c09686470c7e19140ed88dd0a420bdc2a6855302a60b3400680150032025c0e6866d03d63c4c4a3888905fa08f40c2911d0b6d073617b83ab042a176427c81ba82a704b42a6814f03b62de4049815305a6003480c8fa482a7076c0a782dd052a04b42a68b790aa6191c31f86450a420bdc8bd83ab0c06082c145827d132e412a096c227039a15a43ab8395029e1a640ed88dd05ee15240cd82cb02aa3a3c00689e50022005400c809700a203cc09682c50cee054c74283ab086e406c7864549829e089c2a4852103b60b9414e896e844f16f40e681db018a020c258916305ee053c11382cb001a279400a8019171606ea113c1db018a020c877814f05ca439414e869509560eac2e9822713360c1c3b781a2844f038423387d7044e239435e88aa8faf1f2c3eb86bd85061af22dec1cd03b6024c511820b112e076c0498a23039a3b1c8b18b471e5d07360a781db05be23740e685bc92df15a417b869122f6) (q (ReplayFast.packedGroup 6 0x20bc47487691189000e6e98ce51bea34bc001830e8d9300342c0870317a6348a001c1450005011602281f318161b22291c5230d0f053c3b8463789a245148a8874a8a4f0a1c4ae452380be0e64825814f069223dc3cd898e88cb148c29581fd134110b60fe852b1675053e0e686f708ca0bc402f901922823184825819f11de11f459f8033085a0ea434a8289175217dc293834b16fa214c1cc868716be15fc0a7858115d23ccc4d3442d9232017c232914105e2412c630819f167e406423e8f6b04fe073437b8053093e1a541448305055a1e6443388f70d0e267c2fa84af04360d2c2168b7d03da14bc8a288d708561d5c30684870c6d267e7b5819f0d2a0c143cc82f12096318459f857f15d207f428f85550d7a25d63b785ca90cf267c433491980be11948a088ef00663184178819f20962cfc80c847d0dee0f2448c83a90d2a0a242fb84371cf61a1c0a7491980be11948a088ef00660bc48258c61033e2cfc80c847d1ed609fc24f83990d2a0a2459e8305081e171448bc57f0592089a46bcae90afd1e6661b82c9213d10b666781fd08591dbe44085068da7148c48b414f96be2dac2808581029d1a1e1788799047a09044ba857e88cb073437b80530516175402f9019228231848258ba90ede0e642c184290dfa119414885f500b6103a2c1c0a10da626a44ae8b9516fa214c08e85830d0e23a2232c9a901421b4c4a3828b0dfa148c333827f12ba2e545be8853057626ac46b829108ca1da448c892e9357246c89448bd83b622f24d4cff5225101ce039857e93433dd43f0499b9d3a09f24abc449172a12aa433c047170639ec2ce8a268edf0bd443345278a46149c3b743a980be17fc8ba41cd839a017c8a088ef00660d5a0e6c1c306b61bdc00681cd08520d5c01984d91e8a017402f83a9008221ac521899b12ae151a4cdc00d121e255e2ab826891bb450446e805e928b24ac6e548dd9e4a02441c14867863e237413e41cd839a0d6a41bc6f703fa080c3539128839b017c1ab803318c221744bd86f700be0d5c325805b09b2412c41b912901262a7c4df889722f607323d9c04522961b223d8c63d11e11b2625589a88d4f3e1c29ec1c505c107364a3853d03990bce788828b05e518de07f88670cfa18dc3d887b30d7e1b244a288a90d4e20b24a2c42f197620a2433c8e9085e25144ee8867200e255a4cbc9bf2251263e00681c30c69237601888dd09c525ee0cf897788aa017241bc83706ad25d67d0888092e31a542ea86fa91eb1f6c12145258a52149447a496795aa23d23cac5f10f2900ae017802a927f35345b983ed1c9123f647b85168a7f14fc47e492382da0dfa091c1230c21123617a848c922b380467c81431ab521b644a8431125d112e67f81431ad10afe1d5861f1e1a112c1ae40c9839221b2046c0b10166187c04680c9057e40d2488c57d11a512be25984af0a1d1dc68ba805e88cb214c4ae891108ca1dc2488ced30ee11d1e1d589bf0e8d23fe1c086d28ce745048b39128839f40740e791288057009c0158cb0825f04bc33948f18cca196c30047e9927e1fa44d248efa0762b62472c34d089922f661b8cce91470f4c71e489b925e26047af428591460a1445e419791a222c446788d5032e22ea10fc21f113523760cc847c914f130c5a2485390a6214208fc11f0fd2229a44cc4b10ab11dfe3bf906a91170884445437d8ad60df244bcf13042922260d88fe290f338841f78e1a8c4b231c31288c28427415c02290550126084a3dccfd50f7121b60d984b89033004c79846f78736017a153c3c9054d1bae37b86eb21111e562f2851d0931053e272814e8df70a2488a4623801a2f4a1f4c6910c450ade2178b76829b0adc0a642638b76098a155c3e9124505f60be82aa861b0fb418645b3895e1bea115c00d045508be006822e845b0034116458d8b66163202dc05b0f291936347864c8e6b0e7472643b983ee2372082c1050771110e0d3844285db062417640238046206215cc1910e69098e15c82628b0b0bd42c2426783ea099a245c2b70915218675481b32125097612e825f1a65215604f818487470f7c1d145dd90aa177451548559c2e38641f78d4887470f941d148438bfe09ea00dd0af003520fe14388c2906b080c41a82e0907307f43ed81d8903b40640ec47f787ae263c70a47db83fa0a5410147d7a28207e41518532826716d409987bc8847145421147a585a207623cfca530c09035e06b81848f230bfc46887e711751e065898fbb1d611df614388228587209446a82c311751dd634886028ee323ac46f88c30f3e20b2355c6ab10a106364d2885112ca0634428829312a11d5e4d288511e66264238ed01922111aae4d2893d0d4f401c4a846819c8238a47608ca08cef342c1298d7e8ce701bc0ec43a19e7a25ec7a486d4857b0af4887439b87420e6a334d11103f91916242822281ab03542cd439b81720e6c2bf86450f4a19a2322cf8d0afd0e6e348857f0aa20e6a31ac92b1b9d187e05980b10309151e47e8547226518464ba83aa8b7b455c21541ad8d2206b22c9c2b9179d163614c823e8aff003443d4561801a152648384311219151e15d88328a7f244416188328a7b16ac13e4517a09e2432244c5ab1e85120643c828510e9110e03c844288af2e9422b445ba1aa13bc7b8833688af4354819833085bf) (ReplayFast.packedGroup 6 0x212c37c894a816f023437b809100be0bcc8944091811a0114001805f0166181c4a3828b05e21a5430083050b9e174c148821b02fa091430f408d808a0e6437b86fd011a060c8a083c30f5a232a046c6f700be01145a383990dfa181c4a3808d0522086a046c26b054e26fc44a40458006017c1cf800300be02c437b809122ea011404685c70b8202dc788816f912e44a20a9c1fd0e8e080a05bc05f012245d437b80b72251047e7a7811e816f023402291411cb217142e085c700be02448ba8003016602c417b8177112e3c4c79784b302a610dc2c8816f054a189c5be81c305c202da0a9c6f700be02448ba808d0b8e170478980452282396480c85c50732084c0a987b504060b845be867313ed054e00684810d0e3efc0a942138122017c8ba8045011a171c2e08f1302ee450472c85c50afe07dc3da8159038602de15e8d9a811b017c04891750dee44a4022808d1e22000c048914100be45d405980b10dee0bdc0bb82f3137e10dc2fc86670afe4514875816f038a080c25885c9016d023604886f700be45d48948045000602448a08607086e43dc815857b00be45d405980b105ee05dc4df816f0f663cbc34484b5048202343da8cf5016f0b840988ffa811b000c0468cf4808b1bdc02f809122ea000c05980b105ea0a3c02285c70b8202dc2f68c1d0a1e43ac56f8897092642d410987e0816f011402f86f7000602448ba80b1016e44a2109c2990fad02de1cc8b170b82171c17a83c9001a225c78981b31d02126406485290a2e164473c8624808b017c37b8003012240648ba840f086e02dc2fc84af008a1f841de8839069e1dcc2064045816e017c37b8003012202cc058828f008a2b7c4df857f228a43ac25888f4808b1bdc001805f012202dc25780b10166406420785f9072e0bd48ba8c1d09a201146058e8104261ed410182bf06c9084e0eb900d0b0a33d205bc6f700be02448ba902b132e017c37b809122ea44a4048902b0baa000c02f80b101660a3c80c840f086e2c443dc91751d0202dc3da8ed10f7202cc13c81731f2e2c7a05bc2130b0a02da109c27902e63e5c1738cf48123000c02f80b3016209fc04885eb0bfa10dc80c914105420bc45a3830502de43dc46b8213072e245c5a385fd0bee05dc4df903503920ee42b8915b007e236c25c83bb08190a8637b91290542000c02f80910bee17f4145842904fe1e4c4df857f038a14942ab8adc8a4b0e5c80c836502b209a21b2c1f705c22df44ab835c857f0d7475e895685430244145826b0bee0f24311850085372e1415081f881230d9402f8525168e000c1cb8695228202cc18282f104fe02c4048816f21ee103c2f285c70b8217141098897081227dc22389f71eee089a109c2131e5e13d41dc829b057d02460019019072e02cc34a8305168e0bc41cc83810dee174c8bc901b0ce61cbc2dc80910f2a458c164830b0d5623544129045119d149637b828b07320d9402f912905ea246c7ba8637081e149424c46a185aa0562325cd49196e35443258d6a8d0f34bc1278da08ce71a8447b46259bde18946e7466389ae147431d85588c9742c4270426391be22a441688b504c623aa31bc1b30ba114f60fe853d040518960068c5c8c43000c8a08383016202cc018805d008611fc7fe845502a233d22c1c151117d0a7e00180b305161a54182829f10f60b2438e429f8bca1cbc13f8967053e089a28fc63d0b9513a617a810b1dca3aa430f90b502660a843108a6688cb000c05986f70be20a2c1788305188203043b7817784261e4a06ac17701a90d26099861e83e70a1c31241cd816602c417a85d50036187c4968243054207fa08ccf770f79024680d835d0da60d2a01fc2f105fa0b24420400380be318442e803f006625ec02f904b18c221740f9803f0066000c0e686f700a60244214906311ba45047ea8e71207615fc52181fd040604644df8add0d4d04668a786c9023224ba048c03f00be412c630885d03e600cc325805b00061bdc02e8091014a160c37b803f0afe017c82581cd069207cc232864b00b613a418a917b0e5e20da274c8f7052107ce01f8351039900fe28f805f22ea13a428f8f6b03e60e640068003039a053c7048cf71b12009c01f82071b2e1e6455a44e98a3e07347b580a10006053c0068e0d19ee382c2618b4517fa05246cb87991bfd00fe01f84e90d4613342fa8e0e8a4f1ba446541198232149a28fc1c30a3d148e34486028a3f0d7c0068003128a073428f852309a21bdc8bd828b00be412c17a84d1203245048a286370a1e10ac8b684f11335160e6ac8d770e05148e1cc8003029e38347048cf7098613943a9414f801a24aa039c79b04d1000e001803300be2174630852300be318442e8003006625ec02f904b18c22174001864b039a1bdc029835100e6053c21488dd0b05053e00180330c96016c0a786f714aa19ca291c1a112ed000e0e686f700a6148c21480030752017c80c885d18c2412c46e839917e6160a08ec6472349000e34385230852053c0e686f700a6017c42e8c6120960e640018f63167e3fd43a58199125e453c33187e10d922604293811d113e0b1a364c55703fa080c168909e8a4f260408e88c68007017c00186f717e6149a015cd4d127e21e2001c05f2096318442e814f0dee23748948093148600340508e7100560d6400185810d92))) (q (q (ReplayFast.packedGroup 6 0x35f40d582071b21098e0d686910b3204cc2b1825a843b08743e840e981d23f8a126c1c902a1073e6c28c8f0afe076c26481cf0c55091626a905c802b005c00a422b8fa222ec11488d2844f14a4313415380a2054a109c40506b907963cb88d0839f23241c288d0839b1a44286850b0a7206ac30241718d0605c20d5c5af01ad065e4c6917082fb0eac249857482ef3c3c66f416f8bb209ea0a9cee506622e9427b827a82a313c4126413391a210c44654015802a04ec391412989aa3072091c4e70eb504867c280170dc9047e733853b11ed035e2f685e1082e141c48940d589aa454205bc283114102ce00d82428163389c7608e3a810f238423180868083175402040919ca202441f18b4a812339441e88c5080bb0e8c2ee40419e26010202dc4b7113100ce0198336808725a44b2845912c5010631b8416807f1c0409440339e1a13ca015c243110214ca00dc0d301ad000e00d82f10056000c02f9019228202cc23e85830705006e37b802b0062037c001838100a6017c05880b30066060c80c91411faa01741c180f3008615fc68b847f160a006c5c4803f0852100c8af862105ee3d3c44d403f805600c400180331faa017402186f700be02c40599019030645041c1847f160a006c5c480f322520bcc2e3889680370a2c2f4801a8067000c02f839f005600c4019800300be02cc058802b006245047ea805d0706010c23f8041171200fc2018ad10c3e0544386403f805600c47ea805f0dee00fc8944041805600c402e80430006017c05880b322820e0c23f857f07020a2c17a861f02a204c4101852f0aae065a01fc91b137d00ce8a080f280570e6400186f70056016c0198353203a3f5402f90190086010405080b301220bc417c8455023e09fc01f8f45073e0e5c25d84db0d2a2d1c1829101016e17ac21e90e101aa24ec102822b0dde1bd4371878316d62d7c27288fb0a0615f433b8d8e816f23dc05b411f80be45d4048403f8006017c1cf80030056017c059901d01220bc40208043228240640198fd506a61a54182811f07e617ac2bf82d502a600fc33388e4823f0244001802b00be02cc34a8305203a0bc422a8b472202010c1cc8b3d04fe010480c80331faa0d4c02d800d016e136c2e08897072e0a7a05bcb47001a251c4df80b715d20b24216837f044d02de28b821a8123000c02f839f000600ac80e857f2282017c1a9839900b60244831811f1e8a10f457d834d0962438405b83c512e615ec5be84530d1220d208fc02b0122418c214800306a6017c37b901d008600cc7ea839900b60e040298121086e2e24815857b137e45c44978981023d048601580910852000c1a9857f04060ab41c0810b84fe07aa048c02b0732016c0488f450962136c30380b7800640742bf80432282406402f80331faa0d4c0e6828a812300ac37b839900b6024452a81ce8123000c015835300be40742bf80b30082010c8a0901900663f5414585d5039a006c2e085b5081500ae001805f073e00aa046c3a10daa0fbc3fb40458d261ea2015c04500be0e6400183810dee0234214843d228200ac1d485ff0be6060c0488241016e22544978f4f108e1ba485683c516fa2bfc3838d10816f1bdc001808d0056060c8a0839900be011421e83a90bfe024478885f90be60bdc4df857f228a02dc0e18526816f10741e2861f16fa3af441a409181223aa2015c08d00be1bdc01585f722ea44a4022808d0006017c01585f722ea10f48a084e90bde05dc2bf81c9016e26fc2b889550386088a05bc441024602dc31d8202816f069c79784f5024625f44058202805700ac02f804522ea09fc5a3857f15d2088a015c6f7005644a2048c2f502160d24533402b808a02340018afb08520e04029802b0516180c33d86891196070c4a187e880570bdc022808d000610f402f83990216299c30f81330f0a3f5400e88cb005614045b584cf16390236001805f01621bdc0468091016e3c442f681830bea134c834816e816f024404680450006017c0598399016e45d434a83050356387c0be864b0242084c57482c903fa079440e4213801a039443f412185f20284006820504561bc436d812082fb01140be82908357000c1cb846482fb0114046805f016e000c1cc869502fa158457481e501660c14164850511ee2bd402181ab00b905f6022817d0521048e0d38f2f09ea25f4091417d816e000c02f80b30d2a0c14046809122ea09fc02280b1073214142d48123112e15fc2e1915b1f42191413141239e5e1104256851e816f0244046804500be0e6437b828b194e2954091864b02fa26fc05b417d9e5e110425684b514f1048e1458a5507321bdc14885d30a0a2af42d485cb095a3cbc4df886c8123023402286f70baa024425785ed030617d4269914112263074875848d04ee186c85a40b781ca2252048c04507321bf4148864b01ca0114465408d8dee023404881832282090410d80b70006017c05986f701220bc40c180450162048c4a087ad13dd048e0018091008a017c05b800d0a922ba44ca80b30d2a0c14164915b055a1bdc3b885e9011a060c80c8f11095e0e641c08411125200740be8b3b0a5e13448a281230c1a1d5c5998431109505f6022899522820904001805f01620e641c08177112e06fc25d850116d60c3c38a871b0d3e1d74762817d0b760f9c686417d8866) (ReplayFast.packedGroup 6 0x88a239c073078d05f6369817c82e3221c441881b121e05c444241e79956079c65e44718d12330c2a1879e88cb13342678dd688c7085c67a904309c511760fe854888b30fac5e94457876e30c424d86651205115601381a4889707dc2bf4425865610920c5d0d50315112602a8f2714510e8e00683a284333e64810819904323e92223c40106b90f1e16a8202837b0eac13881bc85bf0b7c813844a85bf34fc67881451c050a7616f82e6807f00fc889420d853a08341d5438387060f1a0bbc48302ee0eaa220c35d085b3af42248648884f132489289fe86630ccc198800f22c9108e3358ea8883b243c2a341a98c9206a432841358c3204d2126c24d084d0fce668903e81b301cc0fe407181b201c2080c6650cb6198a038c071088e0402108c8b7111a08843e640f99e4603e4108428588ea11e423d89b4850301d447b425d8aa201ca0e9ca5322f611ca04dcecf03a60a14140809b0921082610486b684ab0fcc12a825c80bb10a402e4091885202420e6c6930399020e277808282bf135c0af427790c23b92043ca2d010e09da03ac17302f601d20a3c41b0292051c65643dd997234141ee8cfa84d309a448a441b9a4236fc0a28cda88231a347a643d19e263a0212ec2591c09085e1e8825d042d093632e824c87e7394c6df43d184ae095412c8d44879f197484a4181830219d473f438387060fbc1ea8d56879b2144217884c84d309a43ea43c7870638bc1ee8d5a8707358471883d71c6d0cde6b48e4507ba38e2039c00300e50b1640289690452269a0c5c78508ad0536203818b078d027678a814c813341ec04c809d0665053619b8051095a3972039c14d0bfe01cc81c807321fa155c039814d09a20e0c34981a3228a3074170828b09564254162438380e63c14115407387060bc40a685fb0bd214742ff83cd0aae1d040c19145085601cc59e901b02d63f743134073870609fc2ab814d0bf6300403943cd8706155c111c27f0512088a134c147029232ca0c5d119081d05361c18269029a0e7c76c414d870609a48b98f0505ae0b2434d87d111a6235441288b1119619f40c5814c877f0e041dec8d50e762342134c38304d20b5416482d705122354450882505fe401c458426987062ad42a285550aae0e0c297827f0d2a300415988d104d210a435e85b911aa18e441243bb911622aa1dcc5bb11a90ea6774821487070e0c87e822a87472f4c6d443a198ee029c65c43898b02200a1c2c4b51dde1c3a1c1d129045640bc05c838104fe0d962ab82068693234c11487d081d303ac074426f8e4609bc42a43379e2a01443db90ff041d0a8e8108e7081e70e0410340cf854603cc73680cf04f90bce0348022857f396c764840885671f44469838911a10a8615083aa835f139c0d742a58abe157444942a3802241d2150c4430ae901d603a8e6e853f10e4199423f853e2eac15083eb047d0a865d588a31c310a7e15983cf1c3a0f3471f428f8262113a13bc87108ba21a2131c34f17210936332866d0ce2184211fc3d51c21089e46888b111aa1be4412420785861e420f7c0a722ed07ae0678532839b174c66b415186660ce466b4079834e01e209bc1ef0a7d01e603c839d06bd027e20d859c80f315fc2a8809f026e1a440d690470b2a01e43018563093205440e68f4e82a304dc34881ad208e180c2ca8563093201e40a881cd9dca10f20a8c1370d2206b482386030b2a158c24c81cd0445027e2bf85510d2215fc47c82c905ae25c409b8151035a411c2cb85950c060e042b18499013e074414188a5113a122c456409f8d223b740cd81370b2a07340a882688037005c04f801a83a30a0c45441cf8c7a16420e6c5630aca25520bbc2a3044d04de348839b026e2e242ea86fb02f63a3410e41378736073c0d38177073604dc2b4821c826f05dc7a78137055a1a440a88599070207aa0bbc0b70d2205440e8858f0afe05dc0e641d18d223b740cd81d10a1a142c0a880790bce081c2c5841704d1081e3488edd033605442cc857f0fea09a209bc69111f2081c2c3823f0eee148409b9198847f0e6c2a887c6840f074434880790bce081c2c583e90b4233d2103c8f90736196410e41d18a161a442f980790afe161c283854a839f0bdc178821c811f10dc0478ffa839b153c297839b11f2300416487d90f7e1f742c987cc826f15441cd88f9039a27942388175026e3a3436641cd8eee1f1a0dbc9351a46249c69941a98c360b720a8c151034f15442bf4151885201e603c904717f104ae56f8f4e8243310c18d40798d2e01e206bc1d10972146421140d38a2a0efa066cd9d04a2375a03cc57f035a01e4066869101a626340ee812a81a7033428680d31e8616ac56f80b681a7178409081a90a1a06b434881ab01ae0fa43bb825b02a22b7c5c480d30dc9054605b80cc825712ac05b4121819a1e6c77280b6819b06b42bf80cd00f304ac2c58079024104ae28681ad0d22196442b85991e3e041c244860482431a444c68605095614e412681b680f3162c0d380790a1a06b434885e10cc2141c06b83e9082e05448cc81211e4605b40bd8e8f03c242d40958936819b1a442bf80cd0352323c6f881cf0b1633840fe81df039a14ac6ee41cf9be2378c74881ce819b1a443cd85d30c0a3b9428681ad0afe098c2c580cd07d2466411f85b31142224445882331632)) (q (ReplayFast.packedGroup 6 0xbde82e84b11b590bc617b82f103a90bd60a28ca485c700ec8d08f270e2d05c6185817085bf0d7c1ae8395217101fe03f8bb707de0f5c71e42ab8bba0aac02e83ed1c890b6e01e844885970e6c2a887e2828313240a042c385f2075215dc68d1d7909be2ed8424841310d422b40498092082201bc39b006d09560dd84b5095a0f440da408f811e103a11cc2f504dd010617a8040813f027c2db41519e4205420d5c4d3035508ce4958cdc843f294c8b8421d8862122a10bc5c522e1081e1cd8207040508460a986fc840f00dc0fc41f383220aec14382fb1e11075610e819f873644a20c0c2c90cd104be01a83fb1ec103161ee80c5000a0f5c67e40c587aa0fbc65a409b87aa31d2037c49308e100de2bf806f030214840fb8555000602e48108f99072e0d4c1a7825d208600dc0a986fd05c61dcc20380f1042d00de0fb800301720974810904306a601bc0c0809b006e03c42038ec919e9026e810846280df2fcc04d8557000601bc7638ea28137000c0378ed50afe01cc001902100de024c0ad81c503ee0d4c006812f03020af467a821701e22c1411c82551dae07ca037c12f0a42084404d80c5186e13641ab8381073e01bc13f90d105b6067c103406f813608440978181000614840ea806f00220b6c0cf8b4d08c5026e0fb81db042204bc0c085210a5e01cc1aa8003024e3e641a98233059613fc2688c1d21d645ec1cf83970bf22e24765821f01360b0a165c211024e0e040fb807306aa04bc0c0857b20560b2c255869302b90b2e0c0812f042207dc039812706a60b2c1aa8f4e85970d540ed82c3858608e210fc8c7043e23b211ccdbf1b7a11646e242338a42000c81081f700e606040ec801108c505be2aa816e8423155c1084147828e106c67181431a5908460c08f9f0c9a1f82097c12f0126000c7d2412f8a4204bc82181f71f3e0b2c3f04181800615fc2ab825d01820d5405c8381204243f4821815d8386081a09fc093112d045628d8574812b080c3d281fc806715fc2b78e7f02da05d41bb832b065e13bc04a818106f63e3427d84ef022a13dc25a87eb12e21a541dd83ab060a0b5c164858d042200cc119813f0bee127c3cd82b31b6104fe3008b0d07ee113a08acf8d205a1faa041c7eb00e60c0203fcbb7066d00160068501000a0d346aa8d7506a635ec65f88170281001603f800318f613540028d61010635bc287913f09de045469985fb027e1f440548cbe827f028487c88fe810735840018c7b010632fc054801f06a235ec40b81f50785020e6b08d5500fe135409f8d5301060d844078cbe827f000c63d803d02ba355409f8cbe82bb000c63d8cbf01520d446bd803d23421abc36d89fe80ff01fc0018c7a828301a44ff815d0a2607d416f8461084d04fe034801f0152092c6af407f997e35e4053807f1af60d4c02980051ac202f605c838880ff15f425e80a7003e003402980050f0235541a680658172200a002c00318f632fc053801f001a01fc6bd857715962b2440b89ff0db21b7c36e80bd0d721bcc756822f045a08146ba836717fa2d14002807d0a6e12a42888d0f027e0504031806503b2075414687db01c608e4517901680ff01fc65f45019256353a03fc551000631ec1cd807e848f091c071407f801a01fa134c159105609a4419424b8e421a7c01e836304960c92274c67f056d0b662b682d887770eec3e544e78d221812272c6650cda16421acc35917a6321c3158d82896f32541288c7e892303843094489807a121e00687ae87ef0fdc7944481801a02bc3d74267806239ca071c0e31b7212046dd8cd90afa130c133448181c636e4261814f1b560d4c6d98cd906a220446d740e399b2000c0718c8282ff130c0bf83b088ff1754291447d8d721e22071c47d1b76029c00680e31b5611fc68f810f022236942ff8db488ff014c7b38db506a636dc08a8db30172369424385fb092e1f62071c4cf17a62d141e480e3027a03c468f447d814e003401084c9078727fc36f86b900fa001c3d743a3801a400a19cc14505bd099e4ff8a4504cd0b6e2908f5285b3185c29642d39e26441a11fd15722b107fe3bc81ff02b23f141cf82db05b107fe7e2823f069e3f141cf823f03fe1a347e2831d1db6448c1698f1c863b0e4c85c41ff9e020ce43278e5503fe3a0418e433985b615fa18ec7790fbd0bbe8128310847f15fc16d8c57047e155c2bf42e58af6192216cc2d916f10b7e013908508a908fe32890c906b9088e1e483c3047d08360ac82df106507b67649041200905c615e818d0fce1b3a093c0030171046e16483bc81d70fdc832405b82e203ac078819f0d2a0c14144805b006202d404282f120423e6459f80b907023b1c00780df04fe07b418e8339041a333c439887d103621d4177847b1f1e062407d87390e7e1b4435f8127024a046c441887708523b2c0a5910c83db03ac07880311f322cf40b8828900b602e4763839f00221e6c0f681d5214507b625b8e6103da22f443d41ed879200d41098447074505c60cf8695060a00c407580b907022ba416490fd0779016e008839b00e600c476386cd01d60bc4810819f1f322cfc06f869505120c1407882ad00b645cc1789021033e3e6459f80b907360d3c7b7817080b700c4156839b00e602e406f805b05ca39841cf81ed02e300340b840eb806202e478080eb073e) (ReplayFast.packedGroup 6 0xf941f583d9028e30cc6018a77184200a41a78bef030a2c2c0fb825f1701061623d806721361cdc35d90870ef604f41338a2482ff3ae419041518eb231320a3c3eb07e22aea063c0c718c62f741a98bb9069e2a1c5ff84cf0e89043600681ee818f2a1c08680c7177104ee23d8479235104d600681a4821b2a1c0868bdd069a077c5ff4121840a0b0a086c003146903de006802f08f611e401e81a50e520c8a059c1e11e9d02ae01e8480811308cc03f80a7125637546e384c9091101fe4958c86809301cc101404187023b6200ac0891ae201fc00a81ff060a1a342e285bf20e60c6c0088013216a04840e68c2701561094020834d083612740b4816d01ee0d2c8ce837d039e0f04595812b028e208441182af1b3501062e28f95084a07340098011001e16fc6b8855703fe1a341ad81350726125409d815101660b6478980410972073c08684fd040201240c240b3802642d4008800f220602cc0c283c1021a37ac56f40ab802a048404480ab0aae3e54182868d0a1218241a6917b05b21faa090c07f011235c400a85c50636004c85a8011001e16fc2ab83050d1a17dc2f2850909360e4c1a6816902d63dbc5388a2706620a2c020827d016637ac0de40c589923dec0d240b38c2e18f47dc40898d1a02241ce807f092e17cc055c39d0a9a27ec05985650ac6087a04dc5c5063502267ca830516f101fe06283c9002a1a3418d801300fe15fc2ab8d711d7a08e203fc0c507921a340448aeb03fe03c41828f95013601fc0d4835306a20e0c3aa83c901e2016421c80aa80ff07fc06283c901e2022434680150636004c18285571ae22b7442f83ab0242016602c807f1aca0012090c4f10bfe04ac1184089811235c42bf4089818a0f2400a831b002607fc07883050d1a022416e876d075607a2044c08903fe03141e480f1002a3d1418d801302fe08e404d801102763e5409080ab0705048634685570c9245743d882e5002a3e5442f8add018a0f2418d8011001e0c141c9849502420a2a0bfc1ff060a0aec0bf8410847307fc182868d0766332c56e817f8aae0b72062c0c5047215340bf42398d1a03141a98497085215340ff8305176a10e44af884b132620f437640c5818a0c1479d828b207a10ec46542318462001412780e28463094462a40c59f2a08c41828239073a031211cc68d002a217c2788f3b092e12740b5884284631a3432480b302ff0c147ca80c5818a1f22090c6150af60a7c02082390ba1037663c82f518d9031618b80150d1a04845da843b0b4a0d4c27c816b1d7a192442f84f109de060c59e861b20662c141c28bb081373274002809b18ed02ce1ce832681570314054830a81332d7c3f7871916d5016603f8337000a0f546b14015862a07fc07885530d1a136c26a8f3b0c020c1426a855309b61a340ea8add1d7a0c6418a801502ea05ec7aa808901a603741188f95060a13542a984db0d1a192430d888f0ca207fc16e81d51d7a0c543e482f1018a1f3c4578823118202ac36140158aa61a3426d86490ca20dd41ad8495060a12c426a861b03fe0b740ea809903b62b7418c8315097608540598b5f16d600543f7803d090e05fc88b8348802b1a3475e81ff0c92186c1ad8495002a01621bac5530d1a136c324865106ea0c1430d81ff05ba3af436490b9013245a21bac3050aa6136c328868d0c92186c0ff81fd05b9026626a84db011202621a4c3050aa6136c26a888f062a3e543e483a10d1a2b7475e83490112034a1a4c005018a0f540538c7485e30dd439a834880df0bc4037442585e213920dec2f103790866178821882ef0bc40bb42a185e20a8204fc2f1013d07ae17881ea81af0bc406b41cf85e2073a069c2f101a5023e178808e88470bc42db40b385e202ca00ac2f1002906ae17881aa82030bc4080441b85e21b4a20bc2f10b7910561788678880f0bc4308426d85e209b2000c2f100010fde178866087bb0bc427943c385e216221e0c2f10b210eee178851c87670bc42cd40cb85e2032a1d5c2f10a650e66178851487230bc4249438d85e2120a1c4c2f108550dee178841686ef0bc41e0436785e20eca1b0c2f107550616178818486af052c1db913684170bc41058660810f021c75288e1139a119c4e4403987da00e2015c3ff1f39006e178802b0032006a19fc17b12610cbe483890915f2242a185c0f10f861ff43e08af90ffd0c16329857e82fb0bc42fc817c86033c4c7ba41938cca064a0c7c467031d0bee0068634859710dc211426985e225d2125c569220d053610b85c50c3218540a641a1868a0dfa056c183112e1faa01dc03b1dd900e61f5800480670bec0d082f105f632bc0568d4309da31cc01c84d9001a0e0405c824b06c20d4469c803300d21dec3598721067e0cf42888567097216b42d884152255092e1c082690aa24142056c2fb015a0e646578c73014e003416580bd03430d4c69d40bd870202f2056cd37195e00341a983511a7634e4056858106c60b2c4c5910b100500e617d8f0506a600e40d08f0303a900e617d83511a7232bc1a98d3b015a00e46398baf008e21ac3fc8d3680730bec65783511a7201a41a98d3b015a1214006801f0ef61acc35a86af0e860e341c8824b06c2160469b8d4300aa00e479042fb829e34d217cc03506bd07e621b8504826f0af409b82ad03f2072e0e281cb2275)))) (q (q (q (ReplayFast.packedGroup 6 0x4f40358bdb20c62dec50e40c7806a00bc202847708f204bc49080f517d22cb405f83b480e300bc01a840508ee3d9c5758bdb143a04ec39386a50ec6300c035813d025e24845f48b2d07962822035c02f08ee11d4236846f079618a4016c86317d1002e005802d0e561b844ff81ef176500b609d8003141900ae1a78b92801741cc0174009805e00ac51d800920e6295a004c071005a29740638a6d00d600242148309005628ec534802f08f611dc23c8a5b0e2a1c843a68a09075a0ebc52584a90016304c15f834320823a6c531836b136501c60358070818f00bc0158a3b00d6002423c847520ce00742678f8a80d701ac004402d801200b4035c3df14ed00b6016869f0e2a296a016c02b147604e409d8a3f063e27ca004c009000627ca004ca73005e29a42f98a7d00122a0c62d81230e2a28fc34f8721027630b452e863114c50026004802f005628ec2f98a7d14ee0f4c53685a91b5a069452e4009801200ac51d802f03c6100c23a85f30bee07344c84009805e135c0158a3b080611ec23b847914da296c38a869f0e421d341d68a09075e12a4253859f1496002419d8c130652298c1b985cb0bde186c1ee8a5c805729a4017847b08ee00ac1e4806b14ae00b40638a83069e298c0a38a7307ea29b44e087510d4a1cc438d833b09460c420a3c06b14ae00ac1e48a7708f211d43ac830c818f00ac1e4806b14ae00b4189847714ee11d438d876301c211b2035c02b079200bc1fc8a6d13821d44398806b14c629a46168353150501ae1a68a68805700bc063802b0be629f2015ca77005629740a38a5707da01aa0a3ca69005e11ec82d89f306a60d345778a8314c61c943988c2c8057031c53b802f00e20f5c1f68a6d14ae16a420c8eb70055031e5398a7707c601c61028a6880d705fc779402f80d629dc035814714760614541802f00e2031c1f78157069a298a0a3c06b028e29b40c28a83018e11ac53b414780d600bc03883fb006a061454180c708ee11d41a68a6314ee30b431787330ec609442378a4b027a2482017c06b14ae031c0358a7707d600bc06384cb00d606145418a7705de168a062c7630e36296a038ca6900d70614063806b17e2300c0388261009501c60a38bdb0c5e06a45cc80c517d20fec03882f71785051e0628be907c2168c3b1878b04be280c1288b7516061cf45964071818a2fa431781a917320fec0388bdb07c205441228c0680e30fec23d8f6720de301c0388a1c818b11ac601406b818e01ac26280c5028e00a435483110e361d8c2d18c21018a051c06381e900d5081623d847513220e4c4c141e980521314188871b0ec6168c38a86e704be09445c08b390f7a1cf41468a8b1615051e063814703d20d3410280df049d0816063806b018a051c0f4834d17de168c3b287a10ec61e2c317820515520fec1228bf503ea1e9c72b424f84c22aa2102c147018a01ac063820517ca216c3a887610b462fba102c34d03d3031c03581e9028e2e4c062806b030a031c23d8479174e18bc2d187630f16280c57b8205063a0aec1a289b7076e26c2102c5d7068a11ec23a8285076e26b20f4cb9f08d62e9a0a3c0c5018e01ac23d8ac30e661d8c2d18ba708f62b0c39987630b461a9442d8c2108f62b0c39b86bb004e07d41309087157604f409740c580d6031c23d80c5028e2d8c5d3834d17de13140fa8786827311ec23c8138828f081406283c9018e01ac2628ba7028e00a43548c2101a207a40148745061e2fbc38a80010d3e04ec5e5423988ee11d41968233868a2672102c0c70b7601ac06384c5018a11ec1a6821f17dd03161e480c700d6131423d862f07d60f541f78205018a2e7c1a6821f17c908161f083eb0c5e131423d8ba3069a087c5f540c580d6031c31784c508f603141028239069a08ca11cc47b069a41742588dad043e2efa102c185171a00041ae40c58c5e13141028aa10c5e009c0fa906f141a27fc394847b08f200f419484a5018908161a6847b040a08ce554821f83ea2982102c24508f607d45308bf50006285c038c9ed040101ae0c280c708f611dc0358bb300e20f2462783ef158a0d341228bfb18b201a43a4833c83e301a423d8477135e073a0a8c47908ea201c1904071830a01ac5d9834d17f6054426a8c5909c201c436c415180d206140358bb3018e11ec23b833d0e661a943b1885b18520e3c56281cf189d01c63908b1480d70614014806b187a0544063406b818e132c0c2820517ae07c4614800117f601ac0de400188320dac199828500e2125400041f1830a031c1ec885b0d4a1c6c0f88c4e840b06140638c4f03e21c5434f813b000628c2100c1f5076105461f2815083ff0d4458a8be083df1c94398834f162a2e4a0f4cc39144906160c2857e82a311e423a8150839f11dc23a89d4835311dc23a81f107d644d20c2c0c7030a0d4c0ed8a6906a22f840d48a1d00d22c5474c877a8353136423b84751e8a0f2458a8c030e661a943b1885b08da2fa40a283fb009506160d481851732076c5e941bd962a1cb475541a9837a031c0e781db069e2e4c58a81a90e6d073e0de818503b6031c01484cb062206a438f41bd83b606145e98a56834b1dfc1904185818e061452b83c9174e0fbc1ea8aa1034a2e7a0d4c6e1099a11520d2c0d11732076c1a78b9300d22c5439b86bb0ef630e4506418583b6) (ReplayFast.packedGroup 6 0x1ae060802f01de01ac073c5f3157d01ae004800b005211dc23a806a808f012c01980c506d6011c14f40e581822aec072825716b903962fb802e81a3002c06880e507da0f6c6198c2101ea2f2c07380ef1891039e00580e507da03440738c3281cb0344060800b15762adc1e98ab101ea2a9407780e5157d03d662f80c481df069400540e5805e030406885f3156d034606080e500150316060800b01a20314072c3e707be2aea062c009018a2c543908715179a002a062c0d108520304005800908ee11d45f78aa9018a051423687630e2503460608009001600bc23b847501a22fbc5548beb028a0fb423687630e363bcc2f98bf481a300240178b150e661d8c06880e50be6002c00481bd0982030462481cf157d03960048b150e421c54060800b01ca039c55f84c10e89039e2f9802e81cb002c01783ed01ca17cc62440e58016130450540d18182002c0048c33156e0fb40e740c58182002c0628aa8806711dc23a899d006611ec025839501dd00ce0068033009611ec23a8397131100ce068804b00160c24017847908ea03941d2834506ba135c07a8833123a039c01986470ab2174c34a83ba81eb012c1d2800b06120d141ae8557005e03dc1e480f481ef202c57a85a7089903d65e9800a80670304005830900122dc4019837103e22e02073c0c10012050c0a48aba81cb11d40728925120208a43f240e5809603941a283a481cb0344025800b061200bc2dc86570caa11d41ae8f770a5e155c1d2883b01ca03d44f180e712b103d67bb847501ea08a43ec40f5805e16e432b865508ea25244bf80e78c661eac37f8293037e03d2072c4750f8a21bc114884481a30304025847501a20e5c1ca80e502b2112c073813102aa066c07acf150fd9039e060804b01a20e541cb847708ea277c40a822912f21a84006891e81cb0344005830908ee11d4119835c81a311dc23a847b13720a14060800b061203441db84370811034623a847b08ee26e409880c102aa066c4b68159055a002c0b28655135a034455d83df0571034623a847b01ca26b2062c3e717d50306062802f01ea030400583090cde0d72062c02f01ea16a40738f2901a20314060800b061211ec23a861906ba135c3208543080e15ac4c440f581820344073800b061200bc593844d06ba169c40540e781a20314060804b005e11e423a83fd0806113422786650cb605a40b9814b050a0e5c1ca821310262764080822904ba423a068c0c50bad031e52480f0818b012c1c9802f018a100c06380570059031e062847b08ee00bc20181a312d6012c1cf839d101208a44dd40c580960e4c060800b061200bc23d847708f20d7406280e70d2603c4147838b1ed10316025839308f611dc4c38d1d01e1030602582390726030407882390d2611ec23c8f6908722612060c04b005e11dc23a83fd0806030406280c706d6107c210866502e611444ce40c7809600bc1fe840301820cb4062c47b08ee03141b5898700af082432e8056818b107c1e7842081830304016c04b08f611e401640c188ee11e423a8285068a274a025c0c10096002c017847708f211d40638bf101a203145ba864701ce2fa452d87150e9a0eb41d78a090b3e02fc596880b1cb642d45da84031d3641044e940c581a2300c005800908ee11d40a480c508d9039e1fe85a918810346601800b07a62fa41ef8bdb0182012c01785a91b5a2f0c1e480d1099e03dc61c8a1c818f002c1848f7e81830024005802908ee11d460183ed00d70514236876314fd015e32d835680570f5c4e0400b805611ec23c847500162664016c3931309002e005802d1542002402b806b174d01c642880e71321015e016802b005e11ec23b847500e203044ce898900ae04c41b5832b02be0d72060c02b00160302038c02b001611ec23b80c7033a05540988070818f00b45c6800b17360024017847b08ee11d44ce898900ae04c40aa816d018e135c2698bb3175a46544ff40c782c615ac259826f06fe093422283c0805b00ac005802f08f611dc23c847509b600b41a680c7133a26244cc80570262058c2b581550656248a063c02d018306740aa813100fb11ec23b80718726261a016c00908f60d4c1a68071003e01f40168145189e04345f7407d869a0d4c23d8abb158a2aa458a87330eba00b403e820508d2132410f407d805e11e423a83c907fe10cc55b4071869a00bc23c847500e227e4554905b20c62c541e48ab70f3a1cca038c34d005e01c482d806b144901c601783c907f200b40a28c2117de0de44e0402b801600245cc804b0056300c035c145005b11ec23b847510922144571884e805704f4004804b00562f6c601802f20c62874016875f0ece1c8437081ff17e208042f98c06805b00bc23b847508de11b431483d7005900ae601813d00960f8c0158a1d00e21d7c0354071805e1d344e08c0f17d100ae088804a801700bc00590731731002e004802f001641cc015847b06ba0dac464402b80e200bc26b9073004e00ac2bb858f078615045d684b90986137c84e84e0805701c4017800b20e62e9c015807303b600bc23b847500d22c5439b86bb046e01f45b480c115ee027437581d504420c1c4d1407188f611d4006890d07262412005c02f001641cc5c6400b805e11e40058b9900e2301c19087270e4a1a943b1873103fe2fc425e8c03018e)) (q (ReplayFast.packedGroup 6 0x378c05484ff00a63e3405e40818a5e02fc17d403d8c6a14bc1a680c0805715fc0ed8c8f019a03546ec803d0056378c1a6818319c20d4c6ee801f1bda37c428980811be62634317917111a900ae64780cd01aa376401e8021015e02ac02a84a109921ab46f8869f0055033667081a71be2323c06681df1bb903361a68de30736323c05487d0817f0d4c6f8408180d241cc003814501021acc390869d068224cc05f843f1bd20fe41e24089a0520222026c4b72242029c637400b801613c40268f850be6013c105857f225607f2005c4f1000603bc02681bb04e63a1c0bd816b0462003406580f1001600d409e80cd08ca232c1f59121168a33a2077c4f1009a06ec13981031f0a3a1c1e480ef046215fc31180cd080200d40ee888881df01347c2817b09a6082c2e083d081d30e6c06a40e798fe044c64040e5887640f2069c47f1e9d025e12c8246810f17fc027c5690d2203d40d3850b0a1a013c043825b01ee12ac2948b00810f03d40d38659070215a420b85e907d2021c7e480db0779021e2bf80f50ad217a41f48417034e2c3c07a85690712013c14581b101d2021c2948f2302ea05b404b9012810f03d42b485f5009e1a448cc83990815013e2b4869101ea04041c4850b01a603e42949199073217a41f4804f082e14343a785f501ca3f2411a808701e2016445988e3104e401c45240e582020a2c069c57f020203d4285850d0ad20e243a785e907d217d420b81a70d2204340e380e501ce03bc069811f048a0b7a08fc059119504360d381fc820303d428681a70d2215a407b85d5005a12ac27385a70b9503de07a850d0a1615a407c81ab131a25bc0e4857e81eb1a440d38f5c81df1bf408f40db852e15fa04dc025028a026a032c3531bfa001c6fc84c9069a3784674800d0671001e0038d2900ca34c41a980da80cb000c6388cad000e34a40ef80db069a349a003ccad029e348c1c080ef000e31c40a784ed1a45001e0328d2f029e348c00384c91a620d44693880f06c634940d380d4800f00340a78d231022349c1a880071a6101960a78d23070213fc03240ef80ca000c63840659a5e34a42c08053015e03bc2cb806481df34bc69480af0b0200341a88cad1a4e01a43bd86b50de208b4090822e81b700344958d2280fb0e6c3f140678bca00cc2df85c31e25018e277839103423c32003c0a9099211543d786df000e11f201dd15706ed00ae192836306a23772014c0371ee9008e011865f005617fc83481c28047008c01585ff00fa03bc00180a1001a00a46eb8c9519d2131c01d82f31bc100a606d802b0bfe03bc0148cdd06ba00ee2bf80db072e00ac333866d073605f44ad803a8053008c262857f01b60e5c32f802b0bfe41a403e80ef0cce19b4001839b014200a4643801f00c605f456e8dd1205e04dc3178dbd1f7a0b840e58d9280c7000c64381df1b9100a60148023098a00340508fdb01b603bc031835d007715fc01180db072e197c01585ff20d2000c03e86670cda0e6c216817d205e04dc0fe857f205e0e6c0508fcf038a0b84642803b1b01008e06d83970cbe00ac2ff906900fa03bc333866d00060e6c0508dd51bfa339c2bf84cb0046018c03480671bbe3654216817d038a40bc17082bd1b85008e0068c9319ce008c6ea40db873644b2015c39b000601f40ee84af030613ac8958f9901de19b41cb85751d8e0a2c01580db181609f206dc1dd04d603d406d88f50afd03d620782a7119500ae00184eb073612bc1cb85751d8e0a2c1cf80931f4a060c895827f1f3219b4052836f181609f4582800d0fb600ac20e407d8736199c32f807c81df0e6c89f40e79f4e05dc112404f809e075a072c50b0a1a1a44255874f0baa0dec294817723320e6474d845b1fbe0ea2068c20303fa0b3c46c40c585c21f6c17340a3806a0d7204dc1790d66421a048c38d11e901de6358c9719460504650405d8afe0054103401b803208ec0ec40158c8e170c321863d002a12ac58085ab052a2e1c00c82d2802b00bc31e8647042e00542d58e5b203e41e476481ed144e0b4414a801b02c220cc660832e803718f432382170b56190c00a8ec9203e289c00d8efd0521006e31e8647042e3b242d5907905a2170c12080130636396c0488907052a00bc40c8b7f0ff6212c03b811103cd005600d839b00ba10a432186470c7a0ab404d906301723e642fb83c107022e2483485f3233a3f3c00a8ccf03fa39e4899409b80360e6c02e86430c8e18f42d5835f1e7e0e5c1ae85c30baa12ac2f985f716223c4c20d82a11dc9006e323801a80bb191c062401b8b86026c1af835d0c8618f42d580c500ba12ac7898f43074a1254051801a818b026c1ae85ab0c7a09040f6801906da0f02060cded1be233840a08ddc813716ac05182430026136c04d40a385a215fa03ec4d30722143a035c443037101762b583470919000600082ec80af0004829404b8002028a023c00102cd00e600086d68067190c31e8360805f1b1c2bf402d847e12aa015c42911f9002e6fc82511b3d002602e85dd055600e46b4400180660004068804b0012002c02b8204801700b40194009809601f4019400181a203140258009001611dc23a80e500d600bc0a2846d0ebe1d8c3a6871b0056327c1a780c500962f5c0008c28805f012c06280c1001600bc5528631008e2a344fc812301cd) (ReplayFast.packedGroup 6 0xe5c05080a6802f0d4c0578017003e37ea00bd0730006005a00fc35319ce000c649801f014241cc0038df7028a0d346ef806900f61ae436f84e0815f02bc1cf85f700021e6c09983f91f2502be2fb907306a635b46818e43028a17dc1a985f51c8e340c0509023114d02b66fe8261000d029e00f84bf05c60b6c6c380511bb5028e817853c813703244df407f80b62c02037c57f13d6016c10140178bea17cc00b803d0222001a012c00f06cd005e00b8c8b192217cc7c183a70079005e2f9857f002e324c2a88062802f005c2978024802f0d346488c890be6005a012c06f06b9005e01e907306a6001c6348c9307c600940a280690afe076c84380170d66323439083f9234641c421f801314e101be1a6800d00fd005e061809a801713c4287800b09aa134436385ff002e03c400780ed020a053200bc5ff00de103c465400b814e1a2405680a309aa13443638add22e218640058017017a07840db87bd081a232a00bd17f002e02940db808f119502b605382d70385029e26886508147134404fc2d10ca1025604f84450ed501e62078009119501be2ff85f50011018e1a7806300b615fc2a2855522f601bc04a83970fd6177c03c8ff6812b0e041d280031f32025452a802903a90256469852f09fe1d048a288f700521e6c49782a50d8101be5f98693206218240b68c1d0159018e02d8063023a4694347863f00de181a031c063012901e686a8e671fbe09dc74d4063895a12cc25a80a30ad615fc4f58695205a01e4164816d00c5028e0d1857f0aa215fc051812720a2292408d89ea812b02542bf40a3a2ea0e9204ac5510a8a155489580798d2a01e2048c091012a10ec2fb849101e2001418280978772232a04ad18d11a5024606d88d2811315b40ee85710931021e34a919681070e6c070914e805b08c412c802c80f345ec304407385961bf2035c65b0325019e2e289528043008409a404d8302080a022c27f025500c634482e4805b00140718249046100ae073802d022200aa016c10f01cd003e022857f0062003c01a802d01a201260438b96805b00b42bf806b0a7a01e2016c57f03fa080c018804d00221a2c168824b005900c6035800f0afe01cc02480c100f200c47fb857f0a7a003c01a801100ce1a2422040318afe03040358035001e01cc03c853d01b20124018804d002609c4605803306ba18c404184b109ba17fc37e8223029a232a041c1b3039209b203cc1d500d7003c144804c808b016c0074031801e15fc12e82f8801f00c4022830700d6003c05c807905663e8c0f24079808a15fc4798a4906060242007c045060e15fc4798a49009a0e04007827500f21f6c1de4079809a01140078275006a00c403c83810afe23cc524801101223e84164829b06aa020c154816b02dd003e022804d001e02241b780ae811302241c08045060e15fc4798a49001e02447d082c91bd60d5447c808302da098a048c30707790226022857f0702080c164830711e629241de406b808a01340078edf02d602bc336865f0cce451413d8c0b00d501160188045017208ac2bf8551012d01161c0804d0afe00c40098011008a080c0fe85d5012e030407880a30a56029c1688095042e1714344842d1fee06cc333857b017a039404883970112002a053c2030a7a03143f58f9904f1025e2bf81fd006200d40078079035a06e40e48b97009e302c8cc83770c3a0b7a022c04d00620114268858f183a2e24023817b0159011602685d50afe029c06080f1012e10ec02240978afe01342ea8097014f1dd45fc854f0195025e060804d0baa0e0404b8abd02b9025e02683811d2611fc0ae4089907e0a1c457809714a61264162821d1195016e12e857e809b15fc01880350026003c06f808900b6292418388f301ee080c0fe82ad059206fc11e80f9018e1a548ba8edd02d60acc08080a70f7e03bc026843707fa289a053c1bf020603ec08680a70fb2012c45a410d9172012c3ee40a7837e003437c8f470f9a029c03f4103915222b437c889c8203074414188ad113a1be440f40c78112016c063857e81f301e48bf81b5181618b207bc00f011215fc02d8035006223cc1838a4913d645d481682c903ee05b412a807901eb0acc1de405b8afe097402d40ef905a20a4274883080b715fc1018089078e0b24156805b04fe037c45087d11162209407d804a819b1a2431e85c303a502261458089006200d4007807922fe03d40da40cb88061052044c22b001e07540498089006e0954107408985163d3c01880350196399c04440cb812600c401a800f16ce0222060c57f018211cc52440c1806208ac05fd02f03a902f633282cd03d609e2057c6950ab614d4255829903d502a60788199019502164df81d4808f3e645c44041a2ea00062bf80010082000c1448ab5055a0b243d18ae9105a22d420988a903120bac09280a901f6056c3828085008d02ae1cd89a280830b5410340018afe09fc1448ae911aa000c11a8825156a0b2415682c7091e119c214842f008224e44a6894b0ba6056c042817b0002052c4a7404180821b12054c1251ffd02062d580150b9501f60788aff000d014e1569132807b00ac0018c8e805700f46f7805300560bea01ec07d007a378c27f805319c202a42cb80bc807b15fc0ed807d007a37c203ec0ab0102378c057800d00fa0e8a055cce10102))) (q (q (ReplayFast.packedGroup 6 0x1041808f1301360a2a000c0410afe1b1c00485c30b8a16fc07880011e26002c0418006801700242df85c300023c4c2bf8041001a000c1cd800b002a46747cc81fb1f9e2162005cf4f0cda041c27a8044800300242e28041073e00042ea85e30ba63d3c148803c800315fc36380090b8a16fc2e1868900820034000839f070200cc1b081fb0c3623644df809b07ee3d3c304800f002210a48a690ac80130024017801280131a24004827f0afe0104006839f07363cec302843d1e9e00c40058ee480130e5c2bf915f00260064156857f22be005c020801d12be010400b857f22be00341c08019055a006c14585d501e200043448add06ba45c404680090836025200ec0f100020e04856842900f1006e03e90ad0852065a00cc00d0ca1005e020839f005e00342bf809f00261a2475e839b11a6230c46f882d11ce253c342845f03e5004e00680670d1200041cb844115ba00640e0808e802303c40388006801f148c2e2802f00f9003600880130afe00dc02d839f07020034007801712c20d92006c57f03b600341e4805b0002000c0508358801f016c1cf83810736005c46988d121be1a0c00382b7001e029427188cd1d5206d200bc0270019004e0e1805b22e90036006801180460042006c57f0aae0044006803700b60e7c001839b2056219457a8397022a3e6404e86ca802300a402d9175033d00361cd806280030004006803501d6000c7cc839f00020d4c1a6800d088e10f457d812d095a0e5c365833f066a3e943dd400d800210a41a9839f00060e042bf800d1d8e40bc0fe82030a7a072415680cd0216024c1cd8add042a04a4018400d808215fc000801706a6000c1cd8f990406003426d85f707fe17cc04080b312221a1a006c3530afe080c156800305463e64020800108520e7c1c0810b073600b40628083000e216409480d28003000c1cd801f0002008c26a84af0bf600347cc80d6801b007c00085f50bf6006c8388013048a008c211811e8003007c000828b002200e418c801b003e00041a9839700060e6c006801d0be2028c134401d83b6004401c801d0036005c1a68397073e000c050862900ba018419882910992010c741878d0f1e1ae43708b1318d60ec4680400d807200d400d801f000209fc1cf8381001a1524029820c802300e401a801b003e00041a9839f11e245c401080110a920a7404b8e068023007c0008003051600e401a835311e245c4008839703b60a8c29e83871072062c04c4021803e00041458039006a086c010826b005500e601c801b0636007c7ce834d072e23c425884ad00020a2c2ea803f032a01645b680cf0152024c0dc403f9d36018408c81088073006c46540278006086200dc0030432006c1cf80270f36007c07480010dfa0a2a013c35309f2007c000827f073e03ca00dc315003e00041a980030736009c0948183095e0a2c00d857e804f008400f8001002e0d341cb800301420a2c015805104d600e401381f50d02010c01f80b11935010e7158e251d82325a01fc51315822c4a01cc3fb07f2086a015c01f00020a2c132801709920d341a98003014201dc0fa89ff101a1b6471581af1b19008600b839b1222340200fd175003e00f41a98397073e000c1c0802104221f4c01583f301fe00e41cf801f007a0e5c010821106a600ac1f980ff002e0e6c4d18531007e010c0ea4039831e08641e6402b873e007c01e8397004208441484021803e00f41a9839f004200ac22e8039003e00f41cf80470fa5010e0448f74807306441748043003e0d341a98397073e000c1cd89a3131224f4342855d07e6011c4d289990b9a00e438591130432451a01cc057007225443078f771339010e1cf8353003e00f4010802b008611740018381008e02fc02a404780560d341cd831700ea0a0451383f901aa181a021c02b003e00f41a68353073e000c3e985d3007a10c44af831707e601d4513814b07f6010c0234055807a0f341f9818f01fd00ae010803f037e007c01e834d06a60e7c0018381086207544659021043215fc0e2802b089e0fcc0b8402b87f60fe48418065000e094c015403f807e0752023c117000d00fe1cf80ab12ca000c04980b5030e40841cf8fa5037e007c1a6890d10a207140c689511ede0ac401f899c80430d4c814801f803e45d47a7401f80060e6c00f8129008d007e001857f0c0e41cc2ea839f072e0844588917506a63e641518203018a078200bc00300420d4c00b827f003e181c83982c08043007c00b827f069a0e5c1cf800300d2008426d83150af610f4043902108a60152034c01f002e09fc1a68353072e0e7c001803107fe10f413f902122ea3dbc02acf4f02a601ca010c12d002e09fc8ba8003204239c400b8353073e1df406e82ff021e35ca00fc023073601040948084802f029c00f800106a6000c0508bd5002e130c16d857f0042081c36f82ad0d6222ec0c8839b11a615e41cb8381014222ec88987110e12232402a808b06d1005e0348017069a0d4c0508e4b1a0e01ec71640a7802e0d341a98003014232a46368c9900f71334006880c80d315fc00f800109aa0e6c257818302520d4c001828b00373e640fe813f0176006c47a401f87360d4c00f8dfb01aa135400b839f00d201ec7b3838f007a07e43cd407b86a6005c0564069848a02b200fc00306a6324c67380171bfa) (ReplayFast.packedGroup 3 0x22c486f88250096001407d80fd012e228460c88cc8013000c00480030afe001c7e48fa10d320a5c47c8e8f11e605b479181f7077e182a003c00303aa001c004c05b0091001e00181d50afe1a442b981c303aa000c0278569007623541bb850d0a1601ac2f98429000e15fc2a88659070200243f988011dc61fc2004c0030afe154402f912120c218bc72f40078006075439a857e800708ac469857f0fa2088444880031f4208d4144830711e603d2001c57f11a61f4411088911f4222c44508235104a02dc07d80e1056a012a000c003017200042bf8041001a000c051804103a9000602081d5001216fc2e180010afe)) (q (ReplayFast.packedGroup 2 0x15fc0038699052e001447c830711e60b241de83811e0e0792002c0030afe00147c6838100fe06fc02d8007052e15dc048911f04060b241134005800e01bc03f805b0012001c2bf82c905fa00140bd806d009a3e9c1c44005800615fc00382fd05ae0b2415685f504fe0a5c0128003001215fc00382970fa2) (ReplayFast.packedGroup 0 0x10006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26417 : (runProg 6 (evenMask 217) (s26417,get4 s26417 0) p26417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h24 h36 h70 h76 h82 h84 h88 h90 h100 h102 h110 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4213 u20 20) u36 36) u84 84) u100 100)
  have u81 := (R (R (R (R Z4214 u20 20) u36 36) u84 84) u100 100)
  have u33 := (R (R (R (R Z4215 u20 20) u36 36) u84 84) u100 100)
  have u97 := (R (R (R (R Z4216 u20 20) u36 36) u84 84) u100 100)
  have u12 := (R (R (R (R (R Z4927 u20 20) u36 36) u76 76) u84 84) u100 100)
  have u26 := (R (R (R (R (R Z5225 u20 20) u36 36) u84 84) u90 90) u100 100)
  have good : Claims4 f s26417 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4864 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1127 u70 70) u82 82),Z5972,(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨Z2177,Z6628,Z2177,Z2177⟩,⟨(R u124 Z3118 124),(R Z7714 u110 110),(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z5202 u20 20) u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 Z1395 26),(R Z6094 u70 70),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6813,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z531 15),Z5369,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1653 u88 88),Z6322,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z7028 u70 70),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3591⟩,⟨⟨(R u79 Z754 79),Z5751,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2030,(R Z6519 u110 110),Z2030,Z2030⟩,⟨(R u24 Z2878 24),Z7332,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3799⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z5061 u20 20) u84 84),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u24 Z1192 24),Z6010,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2237,(R Z6659 u110 110),Z2237,Z2237⟩,⟨(R u127 Z3164 127),Z7767,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z353,(R (R (R (R Z5237 u20 20) u36 36) u84 84) u100 100),Z353,Z353⟩,⟨Z1490,Z6131,Z1490,Z1490⟩,⟨(R u49 Z2509 49),(R Z6874 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3320⟩,⟨⟨(R u12 Z591 12),Z5409,(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6412,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2733 113),Z7107,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3642⟩,⟨⟨(R u79 Z793 79),(R (R Z5782 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z2072 102),Z6548,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u49 Z2920 49),Z7575,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5141,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6040 u70 70),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2300,Z6686,Z2300,Z2300⟩,⟨Z3214,(R Z7843 u110 110),Z3214,Z3214⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5263 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1515,Z6160,Z1515,Z1515⟩,⟨(R u49 Z2544 49),(R Z6934 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3437⟩,⟨⟨Z686,Z5634,Z686,Z686⟩,⟨(R (R Z1896 u33 33) u38 38),Z6442,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2783,(R Z7124 u110 110),Z2783,Z2783⟩,Z3689⟩,⟨⟨(R Z1046 u17 17),Z5836,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2131 u97 97),Z6572,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u124 Z2994 124),Z7640,(R u124 Z2994 124),(R u124 Z2994 124)⟩,(R (R Z4758 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z5175,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R Z6070 u70 70),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2358,Z6708,Z2358,Z2358⟩,(R u127 Z3251 127)⟩,⟨⟨(R u26 (R u12 Z471 12) 26),(R (R Z5295 u20 20) u84 84),(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨(R Z1549 u90 90),Z6268,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2595 49),(R Z6977 u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3496⟩,⟨⟨(R u15 Z731 15),(R (R Z5711 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1977,Z6488,Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z7157,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3745⟩,⟨⟨(R u24 Z1080 24),Z5865,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2148,Z6603,Z2148,Z2148⟩,⟨(R u124 Z3099 124),Z7666,(R u124 Z3099 124),(R u124 Z3099 124)⟩,Z4788⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4878,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1167,Z5986,Z1167,Z1167⟩,⟨(R Z2184 u110 110),Z6636,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u124 Z3122 124),Z7734,(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z5207 u20 20) u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u124 Z1427 124),(R Z6100 u70 70),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2467,Z6821,Z2467,Z2467⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5376 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1712,Z6332,Z1712,Z1712⟩,⟨(R (R (R Z2673 u20 20) u36 36) u60 60),(R Z7036 u70 70),(R (R (R Z2673 u20 20) u36 36) u60 60),(R (R (R Z2673 u20 20) u36 36) u60 60)⟩,Z3613⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z5764 u36 36) u100 100),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2050,Z6532,Z2050,Z2050⟩,⟨Z2888,Z7355,Z2888,Z2888⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5067 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1202 24),Z6018,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2242,Z6667,Z2242,Z2242⟩,⟨Z3177,(R Z7787 u110 110),Z3177,Z3177⟩⟩,⟨⟨Z366,(R (R Z5243 u20 20) u84 84),Z366,Z366⟩,⟨Z1497,Z6139,Z1497,Z1497⟩,⟨(R u49 Z2518 49),Z6883,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3326⟩,⟨⟨(R u15 Z634 15),(R (R Z5454 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1791 u33 33),Z6420,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2744 113),Z7111,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3649⟩,⟨⟨Z936,Z5817,Z936,Z936⟩,⟨Z2084,(R Z6556 u110 110),Z2084,Z2084⟩,⟨(R u113 Z2946 113),Z7592,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5149 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1291 26),(R Z6050 u70 70),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2340,(R Z6691 u110 110),Z2340,Z2340⟩,⟨(R Z3224 u110 110),(R Z7850 u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R (R Z5269 u20 20) u36 36) u84 84) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1528,Z6165,Z1528,Z1528⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6939 u70 70),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3456⟩,⟨⟨Z691,Z5659,Z691,Z691⟩,⟨Z1911,Z6448,Z1911,Z1911⟩,⟨(R u102 Z2791 102),Z7132,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3694⟩,⟨⟨Z1053,Z5843,Z1053,Z1053⟩,⟨Z2136,Z6584,Z2136,Z2136⟩,⟨Z3008,Z7644,Z3008,Z3008⟩,(R (R Z4769 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5183,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1364,(R Z6075 u70 70),Z1364,Z1364⟩,⟨Z2367,(R Z6719 u70 70),Z2367,Z2367⟩,(R u127 Z3255 127)⟩,⟨⟨Z492,(R (R Z5307 u20 20) u84 84),Z492,Z492⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6288,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6981 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3519⟩,⟨⟨(R u79 Z742 79),(R (R Z5716 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2002,Z6495,Z2002,Z2002⟩,⟨(R u127 Z2841 127),(R Z7163 u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3756⟩,⟨⟨Z1086,Z5914,Z1086,Z1086⟩,⟨Z2152,Z6610,Z2152,Z2152⟩,⟨(R u124 Z3106 124),Z7673,(R u124 Z3106 124),(R u124 Z3106 124)⟩,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4888,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1177 u88 88),Z5994,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,Z6643,Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z7754,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z5212 u20 20) u36 36) u84 84) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1470,Z6110,Z1470,Z1470⟩,⟨Z2478,(R Z6825 u110 110),Z2478,Z2478⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R u12 Z580 12),(R (R Z5381 u36 36) u100 100),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6340,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨Z2700,Z7095,Z2700,Z2700⟩,Z3618⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z5770 u36 36) u100 100),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6538,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2899,Z7411,Z2899,Z2899⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5072 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1235,Z6023,Z1235,Z1235⟩,⟨(R u12 Z2255 12),(R Z6674 u110 110),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3196,Z7822,Z3196,Z3196⟩⟩,⟨⟨Z386,(R (R (R (R Z5248 u20 20) u36 36) u84 84) u100 100),Z386,Z386⟩,⟨Z1503,Z6147,Z1503,Z1503⟩,⟨(R u113 Z2527 113),(R Z6891 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3357⟩,⟨⟨(R u79 Z648 79),(R (R Z5470 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6428,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2768,Z7116,Z2768,Z2768⟩,Z3665⟩,⟨⟨Z960,Z5822,Z960,Z960⟩,⟨(R Z2107 u33 33),Z6562,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2955 113),Z7613,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5153 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z6058 u70 70),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R Z2344 u110 110),(R Z6696 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R Z3228 u110 110)⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5273 u20 20) u36 36) u84 84) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1535,Z6242,Z1535,Z1535⟩,⟨(R u113 Z2568 113),(R Z6945 u70 70),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3463⟩,⟨⟨Z703,(R (R Z5668 u36 36) u100 100),Z703,Z703⟩,⟨(R u102 Z1956 102),Z6460,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2795 102),Z7140,(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3701⟩,⟨⟨(R Z1070 u81 81),Z5849,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2140,Z6591,Z2140,Z2140⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7648 u110 110),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,(R (R (R (R Z4774 u20 20) u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5189,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1376,(R Z6082 u70 70),Z1376,Z1376⟩,⟨(R Z2373 u38 38),Z6736,(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5315,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6300,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6987 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3546⟩,⟨⟨(R u79 Z746 79),Z5733,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2015,Z6503,Z2015,Z2015⟩,⟨(R u127 Z2850 127),(R Z7167 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3761⟩,⟨⟨(R u24 Z1092 24),(R Z5954 u70 70),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2156,(R Z6616 u110 110),Z2156,Z2156⟩,⟨(R u124 Z3110 124),Z7680,(R u124 Z3110 124),(R u124 Z3110 124)⟩,(R (R Z4839 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4898,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1185 24),Z6000,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2217,Z6651,Z2217,Z2217⟩,⟨(R u127 Z3153 127),Z7762,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5219 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1480,Z6124,Z1480,Z1480⟩,⟨(R Z2502 u110 110),Z6861,(R Z2502 u110 110),(R Z2502 u110 110)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u12 Z587 12),Z5402,(R u12 Z587 12),(R u12 Z587 12)⟩,⟨(R u102 Z1757 102),Z6402,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2719 49),Z7100,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3635⟩,⟨⟨(R u79 Z786 79),(R (R Z5775 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2065,Z6543,Z2065,Z2065⟩,⟨(R Z2909 u88 88),Z7481,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3842⟩⟩,⟨⟨⟨Z88,Z5127,Z88,Z88⟩,⟨(R Z1261 u17 17),(R Z6030 u70 70),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R u124 Z2274 124),Z6680,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3203,(R Z7833 u110 110),Z3203,Z3203⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z5257 u20 20) u84 84),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1510,Z6152,Z1510,Z1510⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z6897 u70 70) u110 110),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3378⟩,⟨⟨(R u79 Z660 79),(R (R Z5588 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1817 u97 97),(R Z6435 u110 110),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2778 u38 38),Z7120,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3683⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5828,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2113,Z6567,Z2113,Z2113⟩,⟨Z2965,Z7631,Z2965,Z2965⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5168,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R Z6064 u70 70),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2351,Z6703,Z2351,Z2351⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z5288 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1542,Z6252,Z1542,Z1542⟩,⟨(R u113 Z2573 113),(R Z6970 u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3488⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z5702,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u102 (R Z1973 u70 70) 102),Z6474,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨Z2801,Z7153,Z2801,Z2801⟩,Z3726⟩,⟨⟨(R Z1075 u81 81),Z5857,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2144,Z6596,Z2144,Z2144⟩,⟨(R u127 Z3057 127),Z7655,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4780 u20 20) u84 84)⟩⟩,⟨⟨⟨Z268,(R (R Z5197 u20 20) u84 84),Z268,Z268⟩,⟨Z1390,(R (R Z6088 u70 70) u110 110),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6746,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3263 127)⟩,⟨⟨Z512,Z5326,Z512,Z512⟩,⟨Z1606,Z6312,Z1606,Z1606⟩,⟨(R u113 Z2635 113),(R (R Z7018 u70 70) u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3566⟩,⟨⟨(R u79 Z750 79),Z5743,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2025,Z6512,Z2025,Z2025⟩,⟨(R u24 Z2866 24),Z7171,(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3765⟩,⟨⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z5959,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2170,Z6622,Z2170,Z2170⟩,⟨(R u124 Z3114 124),(R Z7684 u110 110),(R u124 Z3114 124),(R u124 Z3114 124)⟩,(R (R Z4860 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4865 u36 36) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),Z5978,(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2178,Z6631,Z2178,Z2178⟩,⟨(R u124 Z3119 124),(R Z7723 u110 110),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z5203 u20 20) u84 84),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 (R u12 Z1397 12) 26),(R Z6095 u70 70),(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6817,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z550 79),Z5370,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1654 u88 88),Z6323,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2669 u20 20) u60 60),(R Z7029 u70 70),(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,Z3593⟩,⟨⟨(R u79 Z755 79),(R (R Z5761 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2038,(R Z6520 u110 110),Z2038,Z2038⟩,⟨(R u24 Z2879 24),Z7333,(R u24 Z2879 24),(R u24 Z2879 24)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5062 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1196 24),Z6011,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2238,(R Z6660 u110 110),Z2238,Z2238⟩,⟨(R u127 Z3165 127),Z7768,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z5239 u20 20) u84 84),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1491,Z6132,Z1491,Z1491⟩,⟨(R u49 Z2510 49),Z6876,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3322⟩,⟨⟨Z618,Z5411,Z618,Z618⟩,⟨(R (R Z1787 u33 33) u36 36),Z6414,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 Z2738 113),Z7108,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3644⟩,⟨⟨(R u79 Z794 79),(R (R Z5783 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2076,Z6551,Z2076,Z2076⟩,⟨(R u49 Z2932 49),Z7576,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5143,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6042 u70 70),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2302,Z6687,Z2302,Z2302⟩,⟨Z3216,(R Z7844 u110 110),Z3216,Z3216⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5264 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1516,Z6162,Z1516,Z1516⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6935 u70 70),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3451⟩,⟨⟨Z688,Z5639,Z688,Z688⟩,⟨(R Z1897 u33 33),Z6444,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u102 Z2787 102),Z7125,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3690⟩,⟨⟨(R Z1048 u17 17),Z5838,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2133 u97 97),Z6575,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u124 Z3002 124),Z7641,(R u124 Z3002 124),(R u124 Z3002 124)⟩,Z4761⟩⟩,⟨⟨⟨Z194,Z5177,Z194,Z194⟩,⟨(R u26 Z1311 26),(R Z6071 u70 70),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2360,Z6711,Z2360,Z2360⟩,(R u127 Z3252 127)⟩,⟨⟨(R u12 Z472 12),(R (R Z5297 u20 20) u84 84),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1550,Z6272,Z1550,Z1550⟩,⟨(R u49 Z2596 49),(R (R Z6978 u70 70) u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3498⟩,⟨⟨(R u15 Z734 15),(R (R Z5712 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1978,Z6491,Z1978,Z1978⟩,⟨(R u127 Z2834 127),Z7158,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3746⟩,⟨⟨(R u18 Z1081 18),Z5870,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2149,Z6604,Z2149,Z2149⟩,⟨(R u124 Z3100 124),Z7668,(R u124 Z3100 124),(R u124 Z3100 124)⟩,(R (R Z4789 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1168,Z5990,Z1168,Z1168⟩,⟨(R Z2185 u110 110),(R Z6639 u110 110),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u124 Z3123 124),(R Z7750 u110 110),(R u124 Z3123 124),(R u124 Z3123 124)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z5209 u20 20) u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6106,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2475,Z6822,Z2475,Z2475⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5377 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R Z6335 u110 110),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u124 Z2678 124),Z7066,(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3614⟩,⟨⟨(R u15 Z760 15),(R (R Z5765 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6534,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2891,Z7359,Z2891,Z2891⟩,Z3814⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z5068 u20 20) u84 84),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u24 (R Z1203 u20 20) 24),Z6019,(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2243,Z6668,Z2243,Z2243⟩,⟨Z3183,Z7809,Z3183,Z3183⟩⟩,⟨⟨(R u24 Z367 24),(R (R Z5244 u20 20) u84 84),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1499,Z6140,Z1499,Z1499⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6886 u70 70),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3327⟩,⟨⟨(R u79 Z645 79),Z5460,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1808,Z6422,Z1808,Z1808⟩,⟨(R u113 Z2745 113),Z7112,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3651⟩,⟨⟨(R (R Z939 u17 17) u20 20),Z5818,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z2096,Z6558,Z2096,Z2096⟩,⟨(R u113 Z2947 113),Z7596,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5150 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1292 26),(R Z6051 u70 70),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2341,(R Z6692 u110 110),Z2341,Z2341⟩,⟨Z3225,Z7852,Z3225,Z3225⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5270 u20 20) u36 36) u84 84) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1529,Z6167,Z1529,Z1529⟩,⟨(R u49 Z2549 49),(R Z6941 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3458⟩,⟨⟨Z692,(R (R Z5665 u36 36) u100 100),Z692,Z692⟩,⟨(R Z1923 u97 97),Z6450,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2792,(R Z7133 u110 110),Z2792,Z2792⟩,Z3696⟩,⟨⟨Z1058,Z5844,Z1058,Z1058⟩,⟨Z2137,(R Z6587 u110 110),Z2137,Z2137⟩,⟨(R Z3016 u90 90),Z7645,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R (R Z4771 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5184,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1369,(R Z6076 u70 70),Z1369,Z1369⟩,⟨(R Z2369 u38 38),(R Z6726 u70 70),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3256 127)⟩,⟨⟨Z503,(R (R Z5309 u20 20) u84 84),Z503,Z503⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6290,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6983 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3524⟩,⟨⟨(R u79 Z743 79),Z5727,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2004,Z6496,Z2004,Z2004⟩,⟨(R u127 Z2846 127),Z7164,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3758⟩,⟨⟨(R u24 (R u18 Z1087 18) 24),Z5915,(R u24 (R u18 Z1087 18) 24),(R u24 (R u18 Z1087 18) 24)⟩,⟨Z2153,Z6611,Z2153,Z2153⟩,⟨(R u124 Z3107 124),Z7677,(R u124 Z3107 124),(R u124 Z3107 124)⟩,(R (R Z4803 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4890,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1179 u88 88),Z5996,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2191,Z6646,Z2191,Z2191⟩,⟨(R u63 Z3140 63),(R Z7755 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5214 u20 20) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1471,Z6112,Z1471,Z1471⟩,⟨Z2479,Z6827,Z2479,Z2479⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u12 Z581 12),Z5397,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6342,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u49 Z2706 49),Z7096,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3620⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5771 u36 36) u100 100),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u102 Z2058 102),Z6539,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2906,Z7424,Z2906,Z2906⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5078 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1236 26),Z6024,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R Z2263 u36 36) u60 60),(R Z6675 u110 110),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨Z3199,Z7824,Z3199,Z3199⟩⟩,⟨⟨Z397,(R (R Z5251 u20 20) u84 84),Z397,Z397⟩,⟨Z1504,Z6148,Z1504,Z1504⟩,⟨(R u113 Z2530 113),(R Z6894 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3372⟩,⟨⟨(R u79 Z656 79),Z5485,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6430,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R Z2774 u38 38),Z7117,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3666⟩,⟨⟨Z961,Z5823,Z961,Z961⟩,⟨(R Z2108 u33 33),Z6563,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u113 Z2956 113),Z7617,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3878⟩⟩,⟨⟨⟨Z141,(R (R Z5154 u36 36) u100 100),Z141,Z141⟩,⟨(R u26 Z1298 26),(R Z6059 u70 70),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2345 u110 110),(R Z6699 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R Z3229 u110 110)⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5274 u20 20) u36 36) u84 84) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1536,Z6244,Z1536,Z1536⟩,⟨(R u113 Z2569 113),(R Z6959 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3464⟩,⟨⟨Z709,Z5688,Z709,Z709⟩,⟨(R u102 Z1962 102),Z6464,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2796 102),Z7144,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3703⟩,⟨⟨(R Z1071 u81 81),Z5853,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2141,Z6592,Z2141,Z2141⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7649,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R (R Z4776 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5193 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1381,(R Z6083 u70 70),Z1381,Z1381⟩,⟨Z2401,Z6737,Z2401,Z2401⟩,(R u127 Z3260 127)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5316,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6304,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6990 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3547⟩,⟨⟨(R u79 Z747 79),Z5734,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2016,Z6504,Z2016,Z2016⟩,⟨(R u127 Z2852 127),(R Z7168 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3762⟩,⟨⟨(R u18 Z1093 18),(R Z5955 u70 70),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2164,Z6618,Z2164,Z2164⟩,⟨(R u124 Z3111 124),Z7681,(R u124 Z3111 124),(R u124 Z3111 124)⟩,(R (R Z4849 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5057 u20 20) u84 84),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u24 Z1186 24),Z6002,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2218,Z6652,Z2218,Z2218⟩,⟨(R u127 Z3154 127),(R Z7763 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5221 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1481,Z6127,Z1481,Z1481⟩,⟨(R Z2503 u110 110),Z6869,(R Z2503 u110 110),(R Z2503 u110 110)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u12 Z588 12),Z5403,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6404,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2727 113),Z7102,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3637⟩,⟨⟨(R u79 Z787 79),(R (R Z5778 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2066,Z6544,Z2066,Z2066⟩,⟨(R Z2910 u88 88),Z7567,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5134,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1273,(R Z6031 u70 70),Z1273,Z1273⟩,⟨(R u124 Z2280 124),Z6682,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3208,Z7834,Z3208,Z3208⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R (R (R Z5258 u20 20) u36 36) u84 84) u100 100),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u26 Z1512 26),(R Z6155 u110 110),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2541,(R Z6898 u70 70),Z2541,Z2541⟩,Z3380⟩,⟨⟨Z669,(R (R Z5611 u36 36) u100 100),Z669,Z669⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6436 u110 110),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R Z2779 u38 38),Z7121,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3684⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5829,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2115,Z6568,Z2115,Z2115⟩,⟨(R u26 Z2984 26),Z7632,(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z5169,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u26 Z1304 26),(R Z6066 u70 70),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2352,Z6704,Z2352,Z2352⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5289 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1546,Z6256,Z1546,Z1546⟩,⟨(R u113 Z2575 113),(R Z6971 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3489⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z5704,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),Z6476,(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨Z2806,(R Z7154 u110 110),Z2806,Z2806⟩,Z3727⟩,⟨⟨Z1076,Z5859,Z1076,Z1076⟩,⟨Z2145,Z6598,Z2145,Z2145⟩,⟨(R u127 Z3061 127),Z7658,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4781 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R (R (R Z5198 u20 20) u36 36) u84 84) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1392,(R Z6090 u70 70),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6747,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3264⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5342 u36 36) u100 100),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1629,Z6314,Z1629,Z1629⟩,⟨(R u113 Z2636 113),(R (R Z7023 u70 70) u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3575⟩,⟨⟨(R u79 Z751 79),Z5746,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2027,Z6514,Z2027,Z2027⟩,⟨Z2871,Z7172,Z2871,Z2871⟩,Z3773⟩,⟨⟨(R (R Z1124 u82 82) u88 88),Z5960,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2171,Z6623,Z2171,Z2171⟩,⟨(R u124 Z3115 124),Z7685,(R u124 Z3115 124),(R u124 Z3115 124)⟩,(R (R Z4861 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4867 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1129,Z5980,Z1129,Z1129⟩,⟨Z2182,Z6632,Z2182,Z2182⟩,⟨(R u124 Z3120 124),(R Z7729 u110 110),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨Z300,(R (R Z5204 u20 20) u84 84),Z300,Z300⟩,⟨(R u12 Z1400 12),(R Z6096 u70 70),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2454,Z6818,Z2454,Z2454⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z5374 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1656 u88 88),Z6328,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z7033 u70 70) u110 110),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3595⟩,⟨⟨(R u79 Z757 79),(R (R Z5762 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2039,Z6522,Z2039,Z2039⟩,⟨Z2880,Z7338,Z2880,Z2880⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5063 u20 20) u36 36) u84 84) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1197 24),(R Z6015 u110 110),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2240,Z6663,Z2240,Z2240⟩,⟨(R u127 Z3166 127),Z7771,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z5240 u20 20) u84 84),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1493,Z6135,Z1493,Z1493⟩,⟨(R u49 Z2514 49),(R Z6879 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3324⟩,⟨⟨(R u15 Z621 15),Z5412,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6416,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2739 113),Z7109,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3645⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R Z5785 u36 36) u100 100),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R Z2081 u100 100),Z6552,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2940 113),Z7577,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5144,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1287 u81 81),(R Z6043 u70 70),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2338,Z6688,Z2338,Z2338⟩,⟨Z3218,(R Z7845 u110 110),Z3218,Z3218⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z5265 u20 20) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1517 26),Z6163,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2546 49),(R Z6936 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3452⟩,⟨⟨Z689,Z5640,Z689,Z689⟩,⟨(R u102 Z1899 102),Z6446,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2789 102),Z7127,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3691⟩,⟨⟨Z1051,Z5839,Z1051,Z1051⟩,⟨(R Z2134 u97 97),Z6576,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u124 Z3003 124),Z7642,(R u124 Z3003 124),(R u124 Z3003 124)⟩,Z4764⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5179,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1341,(R Z6072 u70 70),Z1341,Z1341⟩,⟨Z2361,Z6712,Z2361,Z2361⟩,(R u127 Z3253 127)⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R Z5300 u20 20) u84 84),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R Z1551 u90 90),Z6276,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2597 49),(R Z6979 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3500⟩,⟨⟨(R u15 Z737 15),(R (R Z5713 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1990,Z6492,Z1990,Z1990⟩,⟨(R u127 Z2837 127),(R Z7159 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3747⟩,⟨⟨(R u18 Z1082 18),Z5883,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2150,Z6607,Z2150,Z2150⟩,⟨(R u124 Z3101 124),Z7670,(R u124 Z3101 124),(R u124 Z3101 124)⟩,Z4795⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4884,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1171,Z5991,Z1171,Z1171⟩,⟨(R Z2187 u110 110),(R Z6640 u110 110),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3124,Z7751,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5210 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1447,Z6107,Z1447,Z1447⟩,⟨Z2476,Z6823,Z2476,Z2476⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z562 u76 76),(R (R Z5378 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z6336 u110 110),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u124 Z2684 124),Z7067,(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3615⟩,⟨⟨(R u15 Z761 15),(R (R Z5768 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6535,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2896,Z7372,Z2896,Z2896⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5069 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R Z1205 u20 20) 24),Z6020,(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨(R u12 Z2246 12),Z6671,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3189,Z7815,Z3189,Z3189⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z5246 u20 20) u84 84),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1500,Z6143,Z1500,Z1500⟩,⟨(R u113 Z2525 113),(R Z6889 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3351⟩,⟨⟨(R u79 Z646 79),Z5461,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1809,Z6423,Z1809,Z1809⟩,⟨Z2750,(R Z7114 u110 110),Z2750,Z2750⟩,Z3661⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z5819,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z2104 u33 33),Z6559,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u113 Z2952 113),Z7604,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5151 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R Z6052 u70 70),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R Z2342 u110 110),(R Z6694 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R Z3226 u110 110)⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5271 u20 20) u36 36) u84 84) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1530,Z6168,Z1530,Z1530⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6943 u70 70),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3460⟩,⟨⟨Z694,(R (R Z5666 u36 36) u100 100),Z694,Z694⟩,⟨(R u102 Z1951 102),Z6454,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2793 102),Z7134,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3697⟩,⟨⟨Z1063,Z5846,Z1063,Z1063⟩,⟨Z2138,(R Z6588 u110 110),Z2138,Z2138⟩,⟨(R u63 Z3037 63),Z7646,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4772 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5186,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1370,(R Z6079 u70 70),Z1370,Z1370⟩,⟨(R Z2370 u38 38),(R Z6729 u70 70),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5311 u20 20) u84 84),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6292,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6984 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3525⟩,⟨⟨(R u79 Z744 79),Z5728,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2006,Z6498,Z2006,Z2006⟩,⟨(R u127 Z2847 127),Z7165,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3759⟩,⟨⟨(R u24 (R u18 Z1088 18) 24),Z5922,(R u24 (R u18 Z1088 18) 24),(R u24 (R u18 Z1088 18) 24)⟩,⟨Z2154,Z6612,Z2154,Z2154⟩,⟨(R u124 Z3108 124),(R Z7678 u110 110),(R u124 Z3108 124),(R u124 Z3108 124)⟩,Z4809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4894,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1180 u88 88),Z5998,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2193,Z6647,Z2193,Z2193⟩,⟨(R u127 Z3151 127),Z7758,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5215 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1478,Z6120,Z1478,Z1478⟩,⟨Z2498,Z6828,Z2498,Z2498⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R u12 Z585 12),Z5398,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u102 Z1755 102),Z6344,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2707 49),Z7097,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3632⟩,⟨⟨(R u15 Z767 15),(R (R Z5773 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z2059 102),Z6540,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2907 u88 88),Z7432,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5081,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1241 26),Z6027,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2269,(R Z6676 u110 110),Z2269,Z2269⟩,⟨Z3200,Z7825,Z3200,Z3200⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z5254 u20 20) u84 84),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u26 Z1506 26),Z6150,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2531 113),(R Z6895 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3373⟩,⟨⟨(R u79 Z657 79),Z5489,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6432,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R Z2776 u38 38),Z7118,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3668⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5824,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2109 u33 33),Z6564,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u113 Z2958 113),Z7626,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5156 u36 36) u100 100),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z6062 u70 70),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2347,(R Z6700 u110 110),Z2347,Z2347⟩,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5276 u20 20) u36 36) u84 84) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1540,Z6246,Z1540,Z1540⟩,⟨(R u113 Z2570 113),(R Z6960 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3465⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z5689,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6468,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u102 Z2798 102),Z7151,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3706⟩,⟨⟨(R Z1072 u81 81),Z5854,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2142,Z6594,Z2142,Z2142⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7650,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,(R (R Z4777 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R Z5195 u20 20) u84 84),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1388,(R Z6084 u70 70),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6742,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z510 u90 90),(R (R Z5317 u36 36) u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6310,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6991 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3551⟩,⟨⟨(R u79 Z748 79),Z5737,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2022,Z6507,Z2022,Z2022⟩,⟨Z2855,(R Z7169 u110 110),Z2855,Z2855⟩,Z3763⟩,⟨⟨(R u18 Z1095 18),(R Z5956 u70 70),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2165,Z6619,Z2165,Z2165⟩,⟨(R u124 Z3112 124),(R Z7682 u110 110),(R u124 Z3112 124),(R u124 Z3112 124)⟩,Z4855⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5058 u20 20) u84 84),Z35,Z35⟩,⟨(R u24 Z1190 24),Z6003,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2219,Z6655,Z2219,Z2219⟩,⟨(R u127 Z3162 127),(R Z7765 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5235 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1482,Z6128,Z1482,Z1482⟩,⟨(R Z2504 u110 110),(R Z6870 u110 110),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3317⟩,⟨⟨(R u12 Z589 12),Z5404,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1765,Z6406,Z1765,Z1765⟩,⟨(R u113 Z2731 113),Z7104,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3639⟩,⟨⟨(R u79 Z788 79),(R (R Z5779 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z2070 102),Z6546,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2911 u88 88),Z7568,(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5137,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6032 u70 70),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6683,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3210,Z7836,Z3210,Z3210⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z5260 u20 20) u84 84),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u26 Z1513 26),(R Z6156 u110 110),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2542 49),(R Z6899 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3432⟩,⟨⟨Z671,(R (R Z5613 u36 36) u100 100),Z671,Z671⟩,⟨(R (R Z1893 u33 33) u38 38),Z6438,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2781,Z7122,Z2781,Z2781⟩,Z3686⟩,⟨⟨(R Z969 u81 81),Z5831,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2121,Z6570,Z2121,Z2121⟩,⟨(R Z2986 u60 60),Z7633,(R Z2986 u60 60),(R Z2986 u60 60)⟩,Z3886⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z5173,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z6067 u70 70),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2354,Z6706,Z2354,Z2354⟩,(R u127 Z3249 127)⟩,⟨⟨Z455,(R (R Z5293 u20 20) u84 84),Z455,Z455⟩,⟨(R Z1547 u90 90),Z6260,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2593 u82 82),(R Z6972 u70 70),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3491⟩,⟨⟨(R u15 Z727 15),(R (R Z5709 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R Z6479 u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u63 Z2814 63),Z7155,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3729⟩,⟨⟨(R u24 (R u18 Z1077 18) 24),Z5861,(R u24 (R u18 Z1077 18) 24),(R u24 (R u18 Z1077 18) 24)⟩,⟨Z2146,Z6599,Z2146,Z2146⟩,⟨(R u127 Z3062 127),Z7662,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4783 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z5200 u20 20) u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1393,(R Z6091 u70 70),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6791,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5363 u36 36) u100 100),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1644,Z6316,Z1644,Z1644⟩,⟨Z2645,(R Z7026 u70 70),Z2645,Z2645⟩,Z3579⟩,⟨⟨(R u79 Z752 79),Z5747,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2028,Z6516,Z2028,Z2028⟩,⟨(R u24 Z2872 24),Z7320,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3793⟩,⟨⟨(R (R (R Z1125 u70 70) u82 82) u88 88),Z5968,(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2172,Z6624,Z2172,Z2172⟩,⟨(R u124 Z3116 124),Z7687,(R u124 Z3116 124),(R u124 Z3116 124)⟩,(R (R Z4862 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4877,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1130 24),Z5984,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2183 u110 110),Z6635,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u124 Z3121 124),Z7732,(R u124 Z3121 124),(R u124 Z3121 124)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5205 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 (R u12 Z1406 12) 26),(R Z6099 u70 70),(R u26 (R u12 Z1406 12) 26),(R u26 (R u12 Z1406 12) 26)⟩,⟨Z2465,Z6819,Z2465,Z2465⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z555 79),(R (R Z5375 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1657 u88 88),Z6330,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R (R Z2671 u20 20) u36 36) u60 60),(R Z7034 u70 70),(R (R (R Z2671 u20 20) u36 36) u60 60),(R (R (R Z2671 u20 20) u36 36) u60 60)⟩,Z3596⟩,⟨⟨Z758,(R (R Z5763 u36 36) u100 100),Z758,Z758⟩,⟨Z2040,Z6524,Z2040,Z2040⟩,⟨Z2886,Z7341,Z2886,Z2886⟩,Z3811⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z5066 u20 20) u84 84),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u24 Z1198 24),(R Z6016 u110 110),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2241,Z6664,Z2241,Z2241⟩,⟨Z3175,Z7782,Z3175,Z3175⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z5241 u20 20) u84 84),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1496,Z6136,Z1496,Z1496⟩,⟨(R u49 Z2515 49),(R Z6880 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3325⟩,⟨⟨(R u15 Z622 15),Z5414,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6418,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2743 113),Z7110,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3647⟩,⟨⟨Z917,(R (R Z5787 u36 36) u100 100),Z917,Z917⟩,⟨Z2083,(R Z6555 u110 110),Z2083,Z2083⟩,⟨(R u113 Z2943 113),Z7587,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5147,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z6044 u70 70),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2339,(R Z6690 u110 110),Z2339,Z2339⟩,⟨Z3221,Z7846,Z3221,Z3221⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z5267 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1519 26),Z6164,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2547 49),(R Z6937 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3454⟩,⟨⟨Z690,(R (R Z5653 u36 36) u100 100),Z690,Z690⟩,⟨(R u102 Z1900 102),Z6447,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2790,Z7131,Z2790,Z2790⟩,Z3692⟩,⟨⟨Z1052,Z5842,Z1052,Z1052⟩,⟨(R Z2135 u97 97),Z6580,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u124 Z3005 124),Z7643,(R u124 Z3005 124),(R u124 Z3005 124)⟩,(R (R Z4768 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5180,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1343,(R Z6074 u70 70),Z1343,Z1343⟩,⟨Z2364,(R Z6716 u70 70),Z2364,Z2364⟩,(R u127 Z3254 127)⟩,⟨⟨(R u26 Z478 26),(R (R Z5303 u20 20) u84 84),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1552 u90 90),(R Z6280 u110 110),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2598 49),(R Z6980 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3517⟩,⟨⟨(R u15 Z741 15),(R (R Z5714 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1999,Z6494,Z1999,Z1999⟩,⟨(R u127 Z2840 127),Z7162,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3749⟩,⟨⟨(R u18 Z1083 18),Z5902,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2151,Z6608,Z2151,Z2151⟩,⟨(R u124 Z3105 124),Z7671,(R u124 Z3105 124),(R u124 Z3105 124)⟩,Z4796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1176 u88 88),Z5992,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2188 u110 110),Z6642,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u63 Z3127 63),Z7753,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5211 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1452,Z6108,Z1452,Z1452⟩,⟨Z2477,Z6824,Z2477,Z2477⟩,(R u127 Z3294 127)⟩,⟨⟨(R u12 Z579 12),(R (R Z5379 u36 36) u100 100),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6338,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R (R Z2696 u84 84) u100 100),Z7081,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3616⟩,⟨⟨(R u15 Z762 15),(R (R Z5769 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2054 u38 38),Z6536,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2897,Z7397,Z2897,Z2897⟩,Z3817⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z5070 u20 20) u84 84),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u24 (R Z1208 u20 20) 24),Z6022,(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨(R u12 Z2249 12),Z6672,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3194,(R Z7819 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z5247 u20 20) u84 84),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u26 Z1501 26),Z6144,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2526 113),(R Z6890 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3352⟩,⟨⟨(R u79 Z647 79),(R (R Z5469 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1810,Z6424,Z1810,Z1810⟩,⟨Z2753,Z7115,Z2753,Z2753⟩,Z3663⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z5820,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2105 u33 33),Z6560,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u113 Z2953 113),Z7611,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5152 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z6056 u70 70),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R Z2343 u110 110),(R Z6695 u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R Z3227 u110 110)⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5272 u20 20) u36 36) u84 84) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1534,Z6236,Z1534,Z1534⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6944 u70 70),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3462⟩,⟨⟨Z697,(R (R Z5667 u36 36) u100 100),Z697,Z697⟩,⟨(R u102 Z1953 102),Z6456,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2794,Z7136,Z2794,Z2794⟩,Z3699⟩,⟨⟨Z1064,Z5847,Z1064,Z1064⟩,⟨Z2139,Z6590,Z2139,Z2139⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7647,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,(R (R Z4773 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5187,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1375,(R Z6080 u70 70),Z1375,Z1375⟩,⟨(R Z2372 u38 38),Z6735,(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z507 u76 76),Z5314,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6298,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6985 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3545⟩,⟨⟨(R u79 Z745 79),Z5729,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2009,Z6500,Z2009,Z2009⟩,⟨(R u127 Z2849 127),Z7166,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3760⟩,⟨⟨(R u24 (R u18 Z1089 18) 24),Z5942,(R u24 (R u18 Z1089 18) 24),(R u24 (R u18 Z1089 18) 24)⟩,⟨Z2155,(R Z6615 u110 110),Z2155,Z2155⟩,⟨(R u124 Z3109 124),Z7679,(R u124 Z3109 124),(R u124 Z3109 124)⟩,Z4810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4897,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1184 24),Z5999,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2214,Z6648,Z2214,Z2214⟩,⟨(R u127 Z3152 127),(R Z7759 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5218 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1479,Z6123,Z1479,Z1479⟩,⟨(R Z2501 u110 110),Z6858,(R Z2501 u110 110),(R Z2501 u110 110)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u12 Z586 12),Z5399,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u102 Z1756 102),Z6348,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2717 49),Z7098,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3633⟩,⟨⟨(R u15 Z768 15),(R (R Z5774 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z2060 102),Z6542,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z2908 u88 88),Z7446,(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z5083,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u26 Z1242 26),Z6028,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u124 Z2271 124),Z6679,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3201,(R Z7829 u110 110),Z3201,Z3201⟩⟩,⟨⟨(R Z401 u70 70),(R (R Z5255 u20 20) u84 84),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u26 Z1507 26),Z6151,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2534 113),(R Z6896 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3375⟩,⟨⟨(R u79 Z658 79),Z5503,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6434 u110 110),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R Z2777 u38 38),Z7119,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3670⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5827,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2110,Z6566,Z2110,Z2110⟩,⟨Z2961,(R Z7629 u110 110),Z2961,Z2961⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5167,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z6063 u70 70),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2349,Z6702,Z2349,Z2349⟩,(R u63 Z3239 63)⟩,⟨⟨(R u65 Z449 65),(R (R Z5285 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1541,Z6248,Z1541,Z1541⟩,⟨(R u113 Z2572 113),(R Z6969 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3467⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z5695,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),Z6472,(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨(R u102 Z2799 102),Z7152,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3719⟩,⟨⟨(R Z1074 u81 81),Z5856,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2143,Z6595,Z2143,Z2143⟩,⟨(R u127 Z3056 127),Z7651,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4778 u20 20) u84 84)⟩⟩,⟨⟨⟨Z261,(R (R Z5196 u20 20) u84 84),Z261,Z261⟩,⟨Z1389,(R (R Z6087 u70 70) u110 110),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6744 u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3262 127)⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5324,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6311,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6994 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3553⟩,⟨⟨(R u79 Z749 79),Z5739,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2024,Z6510,Z2024,Z2024⟩,⟨Z2859,Z7170,Z2859,Z2859⟩,Z3764⟩,⟨⟨Z1111,Z5958,Z1111,Z1111⟩,⟨Z2166,Z6620,Z2166,Z2166⟩,⟨(R u124 Z3113 124),(R Z7683 u110 110),(R u124 Z3113 124),(R u124 Z3113 124)⟩,Z4856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5060 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1191 24),Z6008,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2236,Z6656,Z2236,Z2236⟩,⟨(R u127 Z3163 127),Z7766,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z349,(R (R Z5236 u20 20) u84 84),Z349,Z349⟩,⟨Z1483,Z6130,Z1483,Z1483⟩,⟨Z2505,Z6873,Z2505,Z2505⟩,Z3318⟩,⟨⟨(R u12 Z590 12),Z5408,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨Z1783,Z6410,Z1783,Z1783⟩,⟨(R u113 Z2732 113),Z7106,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3641⟩,⟨⟨(R u79 Z792 79),(R (R Z5780 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z2071 102),Z6547,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2912,(R Z7574 u110 110),Z2912,Z2912⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5138 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6039 u70 70),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2295,Z6684,Z2295,Z2295⟩,⟨Z3212,(R Z7839 u110 110),Z3212,Z3212⟩⟩,⟨⟨Z406,(R (R Z5261 u20 20) u84 84),Z406,Z406⟩,⟨Z1514,Z6159,Z1514,Z1514⟩,⟨(R u49 Z2543 49),(R Z6900 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3434⟩,⟨⟨Z680,(R (R Z5616 u36 36) u100 100),Z680,Z680⟩,⟨(R (R Z1894 u33 33) u38 38),Z6440,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u102 Z2782 102),Z7123,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3688⟩,⟨⟨Z1023,Z5834,Z1023,Z1023⟩,⟨(R Z2130 u97 97),Z6571,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u124 Z2992 124),(R Z7639 u110 110),(R u124 Z2992 124),(R u124 Z2992 124)⟩,(R (R Z4751 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z5174,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R Z6068 u70 70),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2355,Z6707,Z2355,Z2355⟩,(R u127 Z3250 127)⟩,⟨⟨Z459,(R (R Z5294 u20 20) u84 84),Z459,Z459⟩,⟨(R Z1548 u90 90),Z6264,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2594,(R Z6975 u70 70),Z2594,Z2594⟩,Z3495⟩,⟨⟨(R u15 Z730 15),(R (R Z5710 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),Z6484,(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨(R u63 Z2815 63),Z7156,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3742⟩,⟨⟨(R u24 Z1078 24),Z5863,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2147,Z6600,Z2147,Z2147⟩,⟨(R u127 Z3063 127),Z7665,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4784⟩⟩,⟨⟨⟨(R Z271 u38 38),(R (R Z5201 u20 20) u84 84),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1394,(R Z6092 u70 70),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6806,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z525 15),Z5368,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1645,Z6320,Z1645,Z1645⟩,⟨Z2647,(R (R Z7027 u70 70) u110 110),Z2647,Z2647⟩,Z3589⟩,⟨⟨(R u79 Z753 79),Z5749,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2029,(R Z6518 u110 110),Z2029,Z2029⟩,⟨(R u24 Z2875 24),Z7330,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3794⟩,⟨⟨(R (R Z1126 u70 70) u88 88),Z5970,(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2176,Z6627,Z2176,Z2176⟩,⟨(R u124 Z3117 124),Z7690,(R u124 Z3117 124),(R u124 Z3117 124)⟩,(R (R Z4863 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26417 ok26417)
