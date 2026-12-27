import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s36617 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249018097) (lf 134153707094086) (lf 57349)) (node (lf 121508719730837) (lf 1135002771930857507) (lf 121508719730837) (lf 121508719730837)) (node (lf 516151) (lf 9297942725255005323292) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 12818907144) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454791) (lf 3359023) (lf 945866977925742640) (lf 92918464454791)) (node (lf 8486285992611741450374) (lf 1117009268907638868) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175256455500754599946) (lf 8855274917277769089064) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211023) (lf 846774592856358962) (lf 7584211023) (lf 7584211023))) (node (node (lf 26939175837705) (lf 3440987) (lf 26939175837705) (lf 26939175837705)) (node (lf 62126769446959) (lf 8043600150440423374864) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929206032956583854226) (lf 9298122879135705120814) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028069) (lf 114358605185036) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838659591) (lf 10939924496) (lf 5838659591) (lf 5838659591)) (node (lf 66524279136297) (lf 837765192095219736) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439179) (lf 9150566947541339553850) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 111061815083046) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1597575) (lf 3178761) (lf 828753594659766310) (lf 1597575)) (node (lf 86441664369572614215221262) (lf 119857706909748) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231151800) (lf 7822257242551085383708) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798631) (lf 81370236190740) (lf 7986798631) (lf 7986798631))) (node (node (lf 10403029131) (lf 3359035) (lf 9002920936257845018680) (lf 10403029131)) (node (lf 101166412513416) (lf 1080943082922508304) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929432590) (lf 8855392010868080934952) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856913489) (lf 936857580520210502) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 720655664502898824) (lf 3178861) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133603213631667) (lf 9150449830861283524624) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852433477) (lf 927847081589604404) (lf 7852433477) (lf 7852433477)) (node (lf 7986798647) (lf 101165002326036) (lf 7986798647) (lf 7986798647))) (node (node (lf 84626873552489231146975240) (lf 100066497314840) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 105565532897448) (lf 1080963973643681816) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725718556701) (lf 9298113881832055013440) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180221) (lf 134151828045866) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13221568645) (lf 3522833) (lf 882798992432857130) (lf 13221568645)) (node (lf 2214797329) (lf 954870335869190202) (lf 2214797329) (lf 2214797329)) (node (lf 11953940565910645915652) (lf 138548935098396) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 12819185706) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720907) (lf 3260741) (lf 8117513256112264724548) (lf 86321394720907)) (node (lf 129205167022219) (lf 6420223621556246741008) (lf 129205167022219) (lf 129205167022219)) (node (lf 184725470322766) (lf 7822239238048180518958) (lf 184725470322766) (lf 184725470322766)) (node (lf 1153054011731837136) (lf 6789032397843495747592) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14161191059) (lf 3424633) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 9150539902853831098384) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 1135039055815114804) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131113) (lf 846758097833033748) (lf 8121131113) (lf 8121131113))) (node (node (lf 12550627467) (lf 138551552344088) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393259) (lf 16643981336) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 136353669906516) (lf 778319) (lf 778319)) (node (lf 1056887) (lf 108863597101106) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 1098979471933243440) (lf 13355786375)) (node (lf 1368103) (lf 14227767363) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 7822203205952626606120) (lf 14430036103) (lf 14430036103)) (node (lf 1941613) (lf 14765514844) (lf 1941613) (lf 1941613))) (node (node (lf 9731956875) (lf 3457359) (lf 9731956875) (lf 9731956875)) (node (lf 91277957943850287122169870) (lf 7895990169053459496976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438002440724053245970) (lf 8043645202929371578414) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 74773770403848) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980840614172431630340) (lf 3441023) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 927827290380009496) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254360244374) (lf 9298276005921082507318) (lf 135254360244374) (lf 135254360244374)) (node (lf 8389615707) (lf 9002857866071852417044) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663780156267462668) (lf 11274616867) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738221977629) (lf 7084306414808068325404) (lf 35738221977629) (lf 35738221977629)) (node (lf 106994141370981130044981282) (lf 9298113889528636407886) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056383) (lf 108864268189756) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 548869) (lf 17248952513) (lf 13959495760) (lf 548869)) (node (lf 8117414157133615939732) (lf 100066497314868) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564855) (lf 10469408796) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 909801897895477256) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731907717) (lf 3522863) (lf 1098993765584617520) (lf 9731907717)) (node (lf 31339370061863) (lf 1135024766928781398) (lf 31339370061863) (lf 31339370061863)) (node (lf 120410416439435) (lf 7896071247040891846696) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 846777891391242296) (lf 16175194347) (lf 16175194347))) (node (node (lf 82208726765350394861289480) (lf 3277149) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 62125695639569) (lf 7084387473004291375120) (lf 62125695639569) (lf 62125695639569)) (node (lf 5704933445) (lf 9298276001523035996206) (lf 5704933445) (lf 5704933445)) (node (lf 9298276040563618513108) (lf 129751768203276) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12282159239) (lf 954870333050617872) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023605) (lf 1116988373152940056) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733373595) (lf 116561118134336) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329235005) (lf 11140923430) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1335443) (lf 3326217) (lf 91266444820518) (lf 1335443)) (node (lf 1564833) (lf 12215148598) (lf 1564833) (lf 1564833)) (node (lf 565315) (lf 105563585773596) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 828743701672427540) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 3506491) (lf 9002956965054864048184) (lf 13624270987)) (node (lf 101166412513416) (lf 6420169578360718196752) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858300559) (lf 9150666016837537234984) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722499121) (lf 990902975072010314) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 936836693155233928) (lf 3285391) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1089973376620322978) (lf 117657408552976) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51132995510293) (lf 1116998268757737524) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 111060607123476) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959660571) (lf 105564055535640) (lf 3959660571) (lf 3959660571)) (node (lf 1116998273120780456) (lf 1080966172666970136) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 14832853205) (lf 9150666030031676768320) (lf 14832853205) (lf 14832853205)) (node (lf 141304224653501) (lf 13153894448) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 882786900221427845) (lf 3326229) (lf 909824986230177840) (lf 882786900221427845)) (node (lf 12953329821) (lf 12886237248) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 9150512887853136592924) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 11946156082) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940485) (lf 3211591) (lf 1098992666073170000) (lf 9731940485)) (node (lf 15906201741) (lf 92368640737296) (lf 15906201741) (lf 15906201741)) (node (lf 1712335) (lf 9150404811357684154414) (lf 1712335) (lf 1712335)) (node (lf 7986913395) (lf 9127198728) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 9150548910053085855760) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 9150449851752004452406) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113643749955258445950943288) (lf 945837291111579668) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1286173) (lf 878301993364799516) (lf 1286173) (lf 1286173)) (node (lf 7010609527555859234970) (lf 1080977167783411736) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 17181671632) (lf 136353804124246) (lf 17181671632) (lf 17181671632)) (node (lf 1007727) (lf 11946229810) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13355901063) (lf 3490079) (lf 945859281344233520) (lf 13355901063)) (node (lf 56628540137479) (lf 14631067738) (lf 56628540137479) (lf 56628540137479)) (node (lf 13356277897) (lf 819747494782468136) (lf 13356277897) (lf 13356277897)) (node (lf 1639378441600868458) (lf 15839256684) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11745222795) (lf 3244369) (lf 11745222795) (lf 11745222795)) (node (lf 131403384971431) (lf 9297942718657935556624) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092925651) (lf 113261375242286) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007157) (lf 8707800026287440527368) (lf 2007157) (lf 2007157))) (node (node (lf 85771907383428) (lf 89619861889040) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 783718697226534936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120885273) (lf 9150449853951027707962) (lf 8120885273) (lf 8120885273)) (node (lf 8255135803) (lf 936830093333495828) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230805) (lf 1080956280485314600) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953559227) (lf 9150341751067296202780) (lf 12953559227) (lf 12953559227)) (node (lf 1876163) (lf 9298122896727891165262) (lf 1876163) (lf 1876163)) (node (lf 1153058960071049406) (lf 120958896275516) (lf 1153058960071049406) (lf 1153058960071049406))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 14093713490) (lf 1106053)) (node (lf 270363) (lf 105564055535668) (lf 270363) (lf 270363)) (node (lf 96716463925156082222497824) (lf 1134992876326256668) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906676933) (lf 74773770788872) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3375413) (lf 6936804531906789441586) (lf 1138699)) (node (lf 57728185999399) (lf 783705503086870544) (lf 57728185999399) (lf 57728185999399)) (node (lf 981897982089117834) (lf 113260972589096) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 1098983324787834936) (lf 16040943823) (lf 16040943823))) (node (node (lf 82209907429036952849055752) (lf 3195235) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 32439284441139) (lf 8043618164838932889616) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045651) (lf 954863182198259764) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135041812513980628) (lf 882782497342357516) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13745439023113) (lf 1080971122617221136) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953443865) (lf 426008) (lf 35737953443865) (lf 35737953443865)) (node (lf 990912328639266970) (lf 136352327729216) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 114852675792889672658288700) (lf 97867943788586) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 872488965) (lf 3260685) (lf 882796793409601574) (lf 872488965)) (node (lf 1237135) (lf 963877534855512118) (lf 1237135) (lf 1237135)) (node (lf 1614019) (lf 9150449837458353291292) (lf 1614019) (lf 1614019)) (node (lf 66528037642343) (lf 936830092729516052) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7453250302387237781643) (lf 3440961) (lf 9002893916859104002108) (lf 7453250302387237781643)) (node (lf 10994736881380117200906) (lf 7084252365015470014480) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 113813078204559) (lf 864786790262145070) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991998988336) (lf 990906273606893648) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286643) (lf 138548129792016) (lf 33538930286643) (lf 33538930286643)) (node (lf 134705007206611) (lf 14630469684) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781975) (lf 9932963860) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107127819) (lf 1597464) (lf 6107127819) (lf 6107127819)) (node (lf 94902964506261946789871642) (lf 1080969471201902616) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 121510733455517) (lf 117661569302606) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104127525053) (lf 14093533232) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2617319431) (lf 3473689) (lf 882806686598234160) (lf 2617319431)) (node (lf 1581217) (lf 981891934036115520) (lf 1581217) (lf 1581217)) (node (lf 12027664488512300269574) (lf 9298113862040845713436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726091) (lf 13154115652) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 3342663) (lf 1062970465587101788) (lf 1171471)) (node (lf 15839084684) (lf 9150341744470226436112) (lf 15839084684) (lf 15839084684)) (node (lf 14027448465) (lf 7822257252446690033710) (lf 14027448465) (lf 14027448465)) (node (lf 8255332403) (lf 107761266884616) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944596496403) (lf 3416479) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424633159703) (lf 9298140877041540218896) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151175) (lf 117659958689846) (lf 5839151175) (lf 5839151175)) (node (lf 1153058410315284664) (lf 9002812830075578630164) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129505521685) (lf 10469531676) (lf 51129505521685) (lf 51129505521685)) (node (lf 9224227823600260169882) (lf 1135023662652096536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17181573280) (lf 138553095848026) (lf 17181573280) (lf 17181573280)) (node (lf 909407) (lf 107764488110136) (lf 909407) (lf 909407)))) (node (node (node (lf 13745036271623) (lf 3309863) (lf 1098981670956531760) (lf 13745036271623)) (node (lf 96218610196615) (lf 16644333688) (lf 96218610196615) (lf 96218610196615)) (node (lf 114362498449544) (lf 1080956277062271016) (lf 114362498449544) (lf 114362498449544)) (node (lf 16980484331) (lf 891806191083634730) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892968591) (lf 3227987) (lf 13892968591) (lf 13892968591)) (node (lf 1071961176664260774) (lf 9664102416) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133604958691475) (lf 131953073193006) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727597867061) (lf 9002677717688710758412) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 954848892909928580) (lf 783715955024183312) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953558581) (lf 11274616856) (lf 35737953558581) (lf 35737953558581)) (node (lf 189124053745688) (lf 117660227125306) (lf 189124053745688) (lf 189124053745688)) (node (lf 16980598971) (lf 9002956945263654748180) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223348365) (lf 878307492130979886) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100906021021) (lf 6862972507520915324956) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 9298276019115222040654) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 111063828348996) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 134155183489116) (lf 1597573)) (node (lf 221199) (lf 1597492) (lf 221199) (lf 221199)) (node (lf 96718788228421268019740704) (lf 9150404801462079504412) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7986815079) (lf 945832893937762316) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885902347) (lf 3408183) (lf 846777891995222072) (lf 2885902347)) (node (lf 57727649128457) (lf 864770297587499024) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 131952670539816) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 945863680263340100) (lf 16040714415) (lf 16040714415))) (node (node (lf 88520417976457) (lf 3211625) (lf 88520417976457) (lf 88520417976457)) (node (lf 63225878454323) (lf 105562780467216) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327135158293) (lf 12482723892) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 91269397528596) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677893641) (lf 1135014318145765392) (lf 1677893641) (lf 1677893641)) (node (lf 106115288719529) (lf 131948911951896) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810525) (lf 9150512907644345892928) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 114360618450986) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630618117) (lf 3408145) (lf 909820588183650346) (lf 4630618117)) (node (lf 1318945) (lf 864793393975787578) (lf 1318945) (lf 1318945)) (node (lf 1459221260487139394) (lf 117658213859356) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13282160193960349040680) (lf 1062930883168428052) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1206973497100812292) (lf 3547567) (lf 9002956967253887303740) (lf 1206973497100812292)) (node (lf 12550758539) (lf 8043483056850111528976) (lf 12550758539) (lf 12550758539)) (node (lf 1071971074416623758) (lf 1135002771930906670) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 141303419347153) (lf 120953259155548) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5570453523) (lf 3195253) (lf 5570453523) (lf 5570453523)) (node (lf 64325524299827) (lf 9298086833846011674640) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704470319253) (lf 1080977167783411764) (lf 134704470319253) (lf 134704470319253)) (node (lf 2039929) (lf 747678908983590932) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 117660831105048) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648939) (lf 14227767320) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053717661) (lf 138552290541646) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513899808129212) (lf 16375513136) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4765048839) (lf 3440925) (lf 945857082320945200) (lf 4765048839)) (node (lf 417827) (lf 13825761358) (lf 417827) (lf 417827)) (node (lf 14430101703) (lf 9298239962830412316700) (lf 14430101703) (lf 14430101703)) (node (lf 16846250187) (lf 13960208464) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301739535) (lf 3293515) (lf 5301739535) (lf 5301739535)) (node (lf 1433647) (lf 6862972500923845558288) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 105564793733166) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662547) (lf 747672308155727880) (lf 16443662547) (lf 16443662547))) (node (node (lf 29138736029701) (lf 3539325) (lf 29138736029701) (lf 29138736029701)) (node (lf 93696104730989123407757334) (lf 756690501989793816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 138550679928886) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754200461496) (lf 828743702276407316) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 51131384569869) (lf 1116999920441557020) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311931) (lf 1135039055815114776) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 7896161339924160348238) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 12348883000) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9740061023700435124228) (lf 3195179) (lf 1098986069003108400) (lf 9740061023700435124228)) (node (lf 127004935774343) (lf 963883580894396494) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663051) (lf 7600878305864728363048) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416036) (lf 114355585286192) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 26939175854093) (lf 3227993) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416622121) (lf 1134986279256490000) (lf 35737416622121) (lf 35737416622121)) (node (lf 133605361344659) (lf 9298086850338686091310) (lf 133605361344659) (lf 133605361344659)) (node (lf 112434528969722038816768052) (lf 103363488743436) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3691192343) (lf 819744752043212816) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558569) (lf 1116985074618007576) (lf 35737953558569) (lf 35737953558569)) (node (lf 67626206978123) (lf 138550948364346) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250171) (lf 11140464678) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682637) (lf 13087653934) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980091037) (lf 7822203199355556839452) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 9298239993616737894484) (lf 1925283) (lf 1925283)) (node (lf 17249050873) (lf 13154189380) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 90117) (lf 2105593) (lf 13556842570) (lf 90117)) (node (lf 121508719730829) (lf 1135002774548742190) (lf 121508719730829) (lf 121508719730829)) (node (lf 516143) (lf 819740897712701468) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 9127583752) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731907719) (lf 3440943) (lf 111057654333488) (lf 9731907719)) (node (lf 8486322021408760414342) (lf 1135023667417153620) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328513094792527882) (lf 9150422822457658785832) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584210991) (lf 882803389875388466) (lf 7584210991) (lf 7584210991))) (node (node (lf 44531361882121) (lf 3473755) (lf 44531361882121) (lf 44531361882121)) (node (lf 62125695688721) (lf 8855256889685120040976) (lf 62125695688721) (lf 62125695688721)) (node (lf 8929206034056095482002) (lf 8855419035764380090414) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028053) (lf 115458116829196) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5838921751) (lf 13087408144) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136281) (lf 864786790262095896) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139091) (lf 9150666026733141884986) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889492541) (lf 114360350015526) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1204363) (lf 3211529) (lf 846767993437683750) (lf 1204363)) (node (lf 1319067) (lf 138549404860468) (lf 1319067) (lf 1319067)) (node (lf 9445602264933595545760) (lf 8855274910680699322396) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6912794663) (lf 860285395295158292) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3391803) (lf 936849884542795832) (lf 11476770955)) (node (lf 12349415590) (lf 1116971880478343184) (lf 12349415590) (lf 12349415590)) (node (lf 100949364644899552838074382) (lf 9150539916047970631720) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 70926084186217) (lf 945864779774967878) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7674566190327676371080) (lf 3195245) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 133602945163411) (lf 9298023783451228373008) (lf 133602945163411) (lf 133602945163411)) (node (lf 5704818709) (lf 954868679756480564) (lf 5704818709) (lf 5704818709)) (node (lf 7986667575) (lf 103364025614356) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 107214597963800) (lf 1269787) (lf 1269787)) (node (lf 1116998273120780456) (lf 1116992771199516696) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1567320846287716436) (lf 8855401031261475225664) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 141304224719085) (lf 11945787440) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000375941) (lf 3178773) (lf 828760191729549360) (lf 10000375941)) (node (lf 4362346521) (lf 1116994973108994106) (lf 4362346521) (lf 4362346521)) (node (lf 15369674949) (lf 7822347314543632957468) (lf 15369674949) (lf 15369674949)) (node (lf 7449976939) (lf 516144) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731940491) (lf 3293509) (lf 9002956971651933814852) (lf 9731940491)) (node (lf 8633913991695749628042) (lf 756683905725431824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 184723389923344) (lf 7896026214343152943150) (lf 184723389923344) (lf 184723389923344)) (node (lf 140753663541456) (lf 81372987424776) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 64325524299797) (lf 9298113855443775946768) (lf 64325524299797) (lf 64325524299797)) (node (lf 1098999269653364932) (lf 102266795671606) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131065) (lf 882786895388868628) (lf 8121131065) (lf 8121131065))) (node (node (lf 14698111115) (lf 878294296783290396) (lf 14698111115) (lf 14698111115)) (node (lf 102816351084699) (lf 16912449560) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248788689) (lf 138552693194836) (lf 17248788689) (lf 17248788689)) (node (lf 1056879) (lf 111062620389426) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11208351879) (lf 3408159) (lf 891816085010481200) (lf 11208351879)) (node (lf 30239724216359) (lf 14228676692) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023109831) (lf 7895990182247599030312) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930667) (lf 14764728412) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731956871) (lf 3490127) (lf 9731956871) (lf 9731956871)) (node (lf 91277957943850287122137102) (lf 8043564121643404345360) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102158438020455122562727954) (lf 8855301942174068244526) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 1062924286098276360) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840616371454885892) (lf 3473791) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135801968418983) (lf 954848888546885656) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108003719927611542) (lf 105565599039546) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389615675) (lf 7748515297854340235284) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736230924) (lf 11275624488) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723839311925) (lf 92369446043676) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892581) (lf 8043744299713359953998) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 111063291478076) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 90119) (lf 2105537) (lf 129756331606096) (lf 90119)) (node (lf 8117414157133615939724) (lf 107214597963828) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564847) (lf 954848888547082268) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 936823495659749384) (lf 7315693637) (lf 7315693637))) (node (node (lf 11342520453) (lf 3244337) (lf 1098999263142838320) (lf 11342520453)) (node (lf 26940786663433) (lf 1135043458626453624) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509461643) (lf 8855301938875533361192) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194343) (lf 891817741928415288) (lf 16175194343) (lf 16175194343))) (node (node (lf 82209907429028706310520840) (lf 3318163) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 62126769446929) (lf 102264245534736) (lf 62126769446929) (lf 62126769446929)) (node (lf 7852433491) (lf 837769590141796404) (lf 7852433491) (lf 7852433491)) (node (lf 1135043461982863588) (lf 134149814779916) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429642887) (lf 963859940119330832) (lf 14429642887) (lf 14429642887)) (node (lf 31339638497305) (lf 1135002771930857496) (lf 31339638497305) (lf 31339638497305)) (node (lf 138003542139035) (lf 117660629778496) (lf 138003542139035) (lf 138003542139035)) (node (lf 68726792364093) (lf 129753513033766) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1597587) (lf 3178765) (lf 1098969576328527910) (lf 1597587)) (node (lf 1269911) (lf 13087719478) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 7822284264148849655836) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 882786897200971796) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476885643) (lf 3350935) (lf 1062950674377801784) (lf 11476885643)) (node (lf 12349415560) (lf 702640710196887568) (lf 12349415560) (lf 12349415560)) (node (lf 131405666967751) (lf 9298275998224501112872) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129454063665) (lf 111057654505546) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 936836693155217544) (lf 3375473) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1089971177395601554) (lf 119856431841296) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672045589) (lf 13825065012) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 114359142055956) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107144219) (lf 286744) (lf 6107144219) (lf 6107144219)) (node (lf 136352328261800) (lf 12885426200) (lf 136352328261800) (lf 136352328261800)) (node (lf 16980353243) (lf 9298239982621621616704) (lf 16980353243) (lf 16980353243)) (node (lf 139104664527069) (lf 13288128560) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1105927) (lf 3375385) (lf 97863514603568) (lf 1105927)) (node (lf 1319069) (lf 12885450816) (lf 1319069) (lf 1319069)) (node (lf 56630687948871) (lf 7896161312436369653788) (lf 56630687948871) (lf 56630687948871)) (node (lf 7181262891) (lf 12819300408) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537279629) (lf 3227975) (lf 9003074071839315427408) (lf 10537279629)) (node (lf 15906349197) (lf 7822176171160722800656) (lf 15906349197) (lf 15906349197)) (node (lf 16174948559) (lf 9297978763947629002798) (lf 16174948559) (lf 16174948559)) (node (lf 7852679251) (lf 97865662087176) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 3219847) (lf 14161436819) (lf 14161436819)) (node (lf 11363716799950966136852) (lf 9298122862643030704144) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 9003002017000365523092) (lf 9298023804341949300790) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775554745) (lf 990873288056373268) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15944730714125) (lf 878304192388087836) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029098) (lf 1135020364117164056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14765654176) (lf 138552827412566) (lf 14765654176) (lf 14765654176)) (node (lf 1007711) (lf 129754318340146) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13356032135) (lf 3522847) (lf 990895278289027120) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 14631329882) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027382921) (lf 864783491727261736) (lf 14027382921) (lf 14027382921)) (node (lf 1639378441399517284) (lf 15838576735) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13892706443) (lf 3293521) (lf 13892706443) (lf 13892706443)) (node (lf 131403384971407) (lf 819734300642934800) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211795902611) (lf 116559910174766) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867123) (lf 1062924286098735112) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 954848892909928580) (lf 113260637044803) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 92362466721816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120868889) (lf 9298023806540972556346) (lf 8120868889) (lf 8120868889)) (node (lf 16980599027) (lf 8707800032884510294036) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386186381) (lf 1116999921246863400) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472891) (lf 9297915703657241051164) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876131) (lf 9150566958536455831630) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 12617318460) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 129756465823826) (lf 1138821)) (node (lf 270351) (lf 426019) (lf 270351) (lf 270351)) (node (lf 96718788228421268288241712) (lf 7084369465202851627036) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547845) (lf 12818939916) (lf 16443547845) (lf 16443547845))) (node (node (lf 1812045835) (lf 3391797) (lf 7305757431078695960632) (lf 1812045835)) (node (lf 57727112241161) (lf 79168327057424) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053955576127045770) (lf 116559507521576) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 891816086688284732) (lf 16040943791) (lf 16040943791))) (node (node (lf 79724190736521) (lf 3309923) (lf 79724190736521) (lf 79724190736521)) (node (lf 30240126951443) (lf 8855274904083629555728) (lf 30240126951443) (lf 30240126951443)) (node (lf 51132995624981) (lf 1080963973643681844) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982748884) (lf 990868890009862156) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1677910037) (lf 1116982327450206224) (lf 1677910037) (lf 1677910037)) (node (lf 66524816023593) (lf 113254932578328) (lf 66524816023593) (lf 66524816023593)) (node (lf 1126020867820241050) (lf 138551351017536) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 114852675792889672121417788) (lf 103365502009386) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409359877) (lf 3293453) (lf 9003074048749571244070) (lf 1409359877)) (node (lf 1564823) (lf 1080963977066709046) (lf 1564823) (lf 1564823)) (node (lf 1630403) (lf 9298023790048298139676) (lf 1630403) (lf 1630403)) (node (lf 66528037642341) (lf 945837291984273428) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155085) (lf 3473729) (lf 9002902924058358759484) (lf 1155085)) (node (lf 12550791339) (lf 85771570872336) (lf 12550791339) (lf 12550791339)) (node (lf 1071971074416656582) (lf 11677368366) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 111225898279995991730552880) (lf 114356189388880) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3422724115) (lf 3506545) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579221) (lf 7822347307946563190800) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330785941) (lf 16107044916) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781943) (lf 129752305074196) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107389979) (lf 113262784528408) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665770) (lf 1116998268757737496) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980353237) (lf 119860592590926) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345131228) (lf 14764703792) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764803079) (lf 3490073) (lf 891813885987192880) (lf 4764803079)) (node (lf 1335331) (lf 1080969474624847936) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 8043744272225569259548) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726059) (lf 13289119814) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973579) (lf 3162443) (lf 1099008059235991656) (lf 1140973579)) (node (lf 129754989936780) (lf 9297915697060171284496) (lf 129754989936780) (lf 129754989936780)) (node (lf 1974481) (lf 8043618181331607306286) (lf 1974481) (lf 1974481)) (node (lf 7718199347) (lf 9127657480) (lf 7718199347) (lf 7718199347))) (node (node (lf 29139004465171) (lf 3441021) (lf 29139004465171) (lf 29139004465171)) (node (lf 93694038668630720082395158) (lf 9150666003643397701648) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7986667603) (lf 119858981978166) (lf 7986667603) (lf 7986667603)) (node (lf 1153058410315284664) (lf 6936804515414115024916) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537050976269) (lf 13087506460) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548349) (lf 1080981565829988376) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 136355548954736) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 108863999754296) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13745036271621) (lf 3326247) (lf 945863679390810160) (lf 13745036271621)) (node (lf 127005338443943) (lf 16644595832) (lf 127005338443943) (lf 127005338443943)) (node (lf 13289160840) (lf 1134999473396023336) (lf 13289160840) (lf 13289160840)) (node (lf 16175177957) (lf 101159298072624) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842263877932630150) (lf 3277139) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071961176664260750) (lf 954842291477315600) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361377491) (lf 136351119769646) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305913909) (lf 91268860657676) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 116558702747780) (lf 878297594512916496) (lf 116558702747780) (lf 116558702747780)) (node (lf 31339772813353) (lf 927833887449874456) (lf 31339772813353) (lf 31339772813353)) (node (lf 189124053729304) (lf 119859250413626) (lf 189124053729304) (lf 189124053729304)) (node (lf 16846315739) (lf 9003001981259928535060) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638229) (lf 11677319203) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559197) (lf 7084333436405832597532) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 8855401042256591503444) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 114362363281476) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1138823) (lf 3293443) (lf 15838576744) (lf 1138823)) (node (lf 778267) (lf 113260637044788) (lf 778267) (lf 778267)) (node (lf 106115557171361) (lf 9297978754052024352796) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274567) (lf 12819005460) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033385995) (lf 3424567) (lf 9002857885863061717048) (lf 5033385995)) (node (lf 57728185999369) (lf 9663873040) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523139655) (lf 136350717116456) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 990899676537126980) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114908697043081) (lf 3228009) (lf 114908697043081) (lf 114908697043081)) (node (lf 63225878437907) (lf 7822284257551779889168) (lf 63225878437907) (lf 63225878437907)) (node (lf 6241820741) (lf 1080966172666970164) (lf 6241820741) (lf 6241820741)) (node (lf 8121147447) (lf 93468420816916) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825410069) (lf 107212852920344) (lf 3825410069) (lf 3825410069)) (node (lf 136902151184567) (lf 136347495333912) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605909) (lf 7896161332227578953792) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245789) (lf 120957688315946) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4630683653) (lf 3440913) (lf 93465468076074) (lf 4630683653)) (node (lf 2214830105) (lf 878307492936286266) (lf 2214830105) (lf 2214830105)) (node (lf 1459212463387459588) (lf 119857237147676) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13282196222757368004648) (lf 11140587558) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1206980094371930122) (lf 3178821) (lf 1062952873401057340) (lf 1206980094371930122)) (node (lf 15772115115) (lf 8855139796094808195088) (lf 15772115115) (lf 15772115115)) (node (lf 1071970524325265550) (lf 6863008546213539004462) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1153054011731837136) (lf 129749620686943) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10134659219) (lf 3277173) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 7896161305839299887120) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206597) (lf 1080980466318344244) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440393833) (lf 765693307493105684) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698127515) (lf 136350381572120) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648923) (lf 14362001432) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135028616763703452) (lf 117661971955796) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9335178535360133824700) (lf 101167015591986) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9597689991) (lf 3473693) (lf 990893079265738800) (lf 9597689991)) (node (lf 1368227) (lf 13826023502) (lf 1368227) (lf 1368227)) (node (lf 15503843527) (lf 783718697629237288) (lf 15503843527) (lf 15503843527)) (node (lf 16846250155) (lf 13959422032) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723147) (lf 3342667) (lf 5301723147) (lf 5301723147)) (node (lf 26941189349415) (lf 7084333429808762830864) (lf 26941189349415) (lf 26941189349415)) (node (lf 50033618214931) (lf 7600923345159537033262) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662515) (lf 828737101985349640) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 783712100156669976) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254360342726) (lf 8855392018564662329398) (lf 135254360342726) (lf 135254360342726)) (node (lf 2056315) (lf 8707691946493453205524) (lf 2056315) (lf 2056315))) (node (node (lf 85835946946058649289785356) (lf 1135014318951071772) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064504349) (lf 1135043453861691416) (lf 33539064504349) (lf 33539064504349)) (node (lf 942183) (lf 8043735292514105196622) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 129754720993336) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9740061028098481635332) (lf 3244331) (lf 909835981346619440) (lf 9740061028098481635332)) (node (lf 127005875364007) (lf 981897979403911246) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 8855256902879259574312) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 134148203995184) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898509) (lf 3277145) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941189333009) (lf 7084369458605781860368) (lf 26941189333009) (lf 26941189333009)) (node (lf 8929206034056162730178) (lf 8855392014166615818286) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028083) (lf 107761535320076) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838675991) (lf 837759150552727568) (lf 5838675991) (lf 5838675991)) (node (lf 35737953558553) (lf 1134999473395925016) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357961290) (lf 8855392020763685584954) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846119099) (lf 101166210285606) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719763613) (lf 1080959579020197934) (lf 121508719763613) (lf 121508719763613)) (node (lf 1135012671898730652) (lf 8043564128240474112028) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990851) (lf 9150666042126304673878) (lf 1990851) (lf 1990851)) (node (lf 17249050865) (lf 129755526299716) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 155653) (lf 17249018049) (lf 134153975529546) (lf 155653)) (node (lf 6936696433977169445004) (lf 1135002771931029550) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581247) (lf 837755296490618908) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 74771018940424) (lf 7852597349) (lf 7852597349))) (node (node (lf 11342520455) (lf 3457327) (lf 1098989367538040880) (lf 11342520455)) (node (lf 8486322024707295297670) (lf 1117010366271782998) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328519691862294538) (lf 105564391079976) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449927727) (lf 891810589130145842) (lf 7449927727) (lf 7449927727))) (node (node (lf 44533509398541) (lf 3490139) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416572945) (lf 9150404794865009737744) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 9150666020136072118318) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 120955675049996) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282159251) (lf 927831143100301328) (lf 12282159251) (lf 12282159251)) (node (lf 35737953542185) (lf 11677319192) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733439131) (lf 9298239979323086733370) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 115459861659686) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1335435) (lf 3227913) (lf 882796790993518630) (lf 1335435)) (node (lf 1319063) (lf 138551552344116) (lf 1319063) (lf 1319063)) (node (lf 1153027620231151776) (lf 9150422815860589019164) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911047) (lf 801722103908155412) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 3440955) (lf 8707800052675719594040) (lf 13624254603)) (node (lf 11342758024) (lf 1134986279256260624) (lf 11342758024) (lf 11342758024)) (node (lf 114912858300615) (lf 9298113868637915480104) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722695761) (lf 990900776048754758) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936828446616682632) (lf 3244397) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 133603213598867) (lf 113259361976336) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852433429) (lf 963875879145439284) (lf 7852433429) (lf 7852433429)) (node (lf 16712130803) (lf 107762072190996) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946378259) (lf 102265520603160) (lf 1946378259) (lf 1946378259)) (node (lf 136352328261814) (lf 1135007169977434136) (lf 136352328261814) (lf 136352328261814)) (node (lf 1567303803656110108) (lf 9150548936441364922432) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 141304224719037) (lf 12348489776) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13221601413) (lf 3277077) (lf 846774590507466800) (lf 13221601413)) (node (lf 4362346513) (lf 1135014320964337722) (lf 4362346513) (lf 4362346513)) (node (lf 14295801989) (lf 8043708243428550230044) (lf 14295801989) (lf 14295801989)) (node (lf 8255283307) (lf 1564720) (lf 8255283307) (lf 8255283307))) (node (node (lf 10537246859) (lf 3342661) (lf 9003002007648207601732) (lf 10537246859)) (node (lf 12684976269) (lf 6715371526736136437776) (lf 12684976269) (lf 12684976269)) (node (lf 1513271052884099088) (lf 8043600166933097791534) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 140753663525072) (lf 666607514862911496) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 14161207443) (lf 3506553) (lf 14161207443) (lf 14161207443)) (node (lf 11363464596172608782356) (lf 8043744265628499492880) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 990909030104334484) (lf 105565330604086) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8658034793) (lf 891794094777827348) (lf 8658034793) (lf 8658034793))) (node (node (lf 14698373275) (lf 89620667072540) (lf 14698373275) (lf 14698373275)) (node (lf 138001260109995) (lf 963883575726948376) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832771233) (lf 119861129461846) (lf 14832771233) (lf 14832771233)) (node (lf 1056863) (lf 114361155321906) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13355835527) (lf 3440927) (lf 909830483788398640) (lf 13355835527)) (node (lf 30239724199943) (lf 14362632278) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466157489704943750) (lf 8855220874082240544808) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930661) (lf 1564776) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11745239183) (lf 3539279) (lf 11745239183) (lf 11745239183)) (node (lf 91277957943849737030778894) (lf 8855220860888101011472) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102158438020456222074355730) (lf 9150449847353957941294) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16309182643) (lf 7674674271766769500168) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670547) (lf 3506559) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 1080949679992307736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120885333) (lf 7822284280641524072506) (lf 8120885333) (lf 8120885333)) (node (lf 8255332443) (lf 8117450179329202356244) (lf 8255332443) (lf 8255332443))) (node (node (lf 86322065875085) (lf 11274838056) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311901) (lf 7822176177757792567324) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 8855401038958056620110) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 114361826410556) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 155655) (lf 3162371) (lf 134154378182736) (lf 155655)) (node (lf 8117414155484147122316) (lf 102265520603188) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 963856087936040988) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 945830694914506760) (lf 7852564549) (lf 7852564549))) (node (node (lf 11342585993) (lf 3326257) (lf 134148204068912) (lf 11342585993)) (node (lf 57727649128487) (lf 702640708586242064) (lf 57727649128487) (lf 57727649128487)) (node (lf 129207314768011) (lf 9150449844055423057960) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194319) (lf 945860937456959544) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907429036952849072140) (lf 3514795) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11216124826914795094032) (lf 7822257235954015617040) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5704933397) (lf 864791188308672564) (lf 5704933397) (lf 5704933397)) (node (lf 1135043461982863572) (lf 828739301008605196) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14429905047) (lf 981874338628845584) (lf 14429905047) (lf 14429905047)) (node (lf 66524279119913) (lf 100059182432280) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003407855771) (lf 119859653066816) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658419804) (lf 134151559610406) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 7158066364012550996100) (lf 3195149) (lf 6936804525309719674918) (lf 7158066364012550996100)) (node (lf 1269903) (lf 927848737836482614) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 7896071240443822080028) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 891794096455729172) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624369291) (lf 3375425) (lf 1098979471933636664) (lf 13624369291)) (node (lf 1400875) (lf 6715317483540607893520) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 819750793317351470) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225898279995991999184944) (lf 1062960575552520266) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (node (lf 1089973376418857106) (lf 131951059927056) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135043605) (lf 14227767348) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 115458653700116) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959644179) (lf 1335320) (lf 3959644179) (lf 3959644179)) (node (lf 1531963) (lf 954868679756480536) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 9298276011418640646208) (lf 14832853149) (lf 14832853149)) (node (lf 139104664527037) (lf 13556596784) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1006706695) (lf 3408153) (lf 1062947375842476080) (lf 1006706695)) (node (lf 12953329809) (lf 13087801408) (lf 12953329809) (lf 12953329809)) (node (lf 47834057990151) (lf 8855392004271011168284) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040960235) (lf 12819333180) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246853) (lf 3260743) (lf 9003002015344788996178) (lf 10537246853)) (node (lf 12617859212) (lf 7895963147455695224848) (lf 12617859212) (lf 12617859212)) (node (lf 14027448465) (lf 7084387489496965791790) (lf 14027448465) (lf 14027448465)) (node (lf 7852679219) (lf 101164197019656) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 8855419019271705673744) (lf 1499191) (lf 1499191)) (node (lf 1098999269653250196) (lf 113261912113206) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303956283577) (lf 81370840170516) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 33537051025429) (lf 10469269532) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227824150620029082) (lf 1080980466318344216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17181671584) (lf 131956025983066) (lf 17181671584) (lf 17181671584)) (node (lf 974959) (lf 134152364916786) (lf 974959) (lf 974959)))) (node (node (node (lf 7305658333200028598407) (lf 3162407) (lf 103361072824368) (lf 7305658333200028598407)) (node (lf 88859811120682653817520134) (lf 16107462768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027366537) (lf 11274715176) (lf 14027366537) (lf 14027366537)) (node (lf 1639378441600868452) (lf 16376127604) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11745222791) (lf 3162451) (lf 11745222791) (lf 11745222791)) (node (lf 131403384938639) (lf 837748699420852240) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361361107) (lf 117659421818926) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867109) (lf 81373255860236) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 116558702747794) (lf 89619861536784) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653868811560468630) (lf 819747494782369816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 189124053745748) (lf 113262180548666) (lf 189124053745748) (lf 189124053745748)) (node (lf 16980599019) (lf 9002947938064399990804) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230797) (lf 1135014319756378152) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107357) (lf 783712100559470620) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 9298140911126400680014) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 129754989428796) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 134154512400466) (lf 1204357)) (node (lf 778273) (lf 1335348) (lf 778273) (lf 778273)) (node (lf 96718788228421268288241696) (lf 100066027552796) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134156258156740) (lf 9396019212) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 2885787659) (lf 3424565) (lf 7453331383668640809016) (lf 2885787659)) (node (lf 31339370061833) (lf 819734300642705424) (lf 31339370061833) (lf 31339370061833)) (node (lf 1053962173196812426) (lf 117659019165736) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 891820484734795844) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697059469) (lf 3342691) (lf 114908697059469) (lf 114908697059469)) (node (lf 63225610018867) (lf 9150422809263519252496) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327135158341) (lf 1116992771199516724) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 7674674273965792755724) (lf 2023543) (lf 2023543))) (node (node (lf 1677910025) (lf 1116999919636250640) (lf 1677910025) (lf 1677910025)) (node (lf 66524816023577) (lf 116553870114840) (lf 66524816023577) (lf 66524816023577)) (node (lf 1126020867820175514) (lf 7896134310629814681664) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 114852565098911132447113276) (lf 107763548586026) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630585349) (lf 3326221) (lf 828755793683021866) (lf 4630585349)) (node (lf 1564815) (lf 1116999922186387510) (lf 1564815) (lf 1564815)) (node (lf 1663171) (lf 113260167282716) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 990873288258060308) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 15944059559947) (lf 3506497) (lf 936852083566051388) (lf 15944059559947)) (node (lf 11745452171) (lf 7822122127965194256400) (lf 11745452171) (lf 11745452171)) (node (lf 936862535504150670) (lf 954858784151732270) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 111225898279994892218925104) (lf 990907373118521426) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5570207763) (lf 3539313) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864371) (lf 7896134284241535614992) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470319301) (lf 16643981364) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577650871) (lf 134150351650836) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 116561319460888) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 1135012667535654936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832803997) (lf 131955220676686) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345131196) (lf 852016) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764852231) (lf 3375389) (lf 909828284765110320) (lf 4764852231)) (node (lf 319523) (lf 1080971125838446656) (lf 319523) (lf 319523)) (node (lf 12027736550504384708614) (lf 8855419025868775440412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943819) (lf 13288333382) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973575) (lf 3195211) (lf 1140973575) (lf 1140973575)) (node (lf 129754989936780) (lf 783705503489703952) (lf 129754989936780) (lf 129754989936780)) (node (lf 1712273) (lf 9150422825756193669166) (lf 1712273) (lf 1712273)) (node (lf 16577896691) (lf 129751499767816) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 3473789) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855654) (lf 9298239956233342550032) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 131953610063926) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905708437688) (lf 7231952420594004721684) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 51129237020685) (lf 954870333855924252) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026805) (lf 1135024762163740696) (lf 35738222026805) (lf 35738222026805)) (node (lf 876645) (lf 138554572243056) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 114361557975096) (lf 2105595) (lf 2105595)))) (node (node (node (lf 22541129293829) (lf 3424553) (lf 990899676335603760) (lf 22541129293829)) (node (lf 100616656707719) (lf 16912769148) (lf 100616656707719) (lf 100616656707719)) (node (lf 13960265864) (lf 7084369471799921393704) (lf 13960265864) (lf 13960265864)) (node (lf 16980517101) (lf 105015708942384) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187857) (lf 3178841) (lf 1187857) (lf 1187857)) (node (lf 1071961176664227982) (lf 963849490866274320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410953375891) (lf 138550143057966) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329169461) (lf 9395634188) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 89619861766160) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 981877083783626776) (lf 31339772813337) (lf 31339772813337)) (node (lf 1794139) (lf 131953878499386) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 1062930883168501780) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682645) (lf 11678277678) (lf 121506840682645) (lf 121506840682645)) (node (lf 16980123837) (lf 95667980976156) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 9298122900026426048596) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 115461874925636) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 16375513192) (lf 1204359)) (node (lf 188431) (lf 116561319460916) (lf 188431) (lf 188431)) (node (lf 141300197728441) (lf 7084387479601361141788) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 9932890132) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033517067) (lf 3506487) (lf 7748515317645549535288) (lf 5033517067)) (node (lf 89464347826477860678582280) (lf 927820693310210064) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 61028197556239) (lf 138549740404776) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974385) (lf 107759119622212) (lf 1974385) (lf 1974385))) (node (node (lf 114909770817677) (lf 3309929) (lf 114909770817677) (lf 114909770817677)) (node (lf 92487031301390908245950482) (lf 7896071233846752313360) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852499029) (lf 1135009369000722484) (lf 7852499029) (lf 7852499029)) (node (lf 7986896983) (lf 9932505108) (lf 7986896983) (lf 7986896983))) (node (node (lf 2214797321) (lf 10939170840) (lf 2214797321) (lf 2214797321)) (node (lf 136901614297257) (lf 864791188308672536) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398294557) (lf 8855392024062220468288) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245757) (lf 11409358890) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 9463472261) (lf 3457297) (lf 1098971775351783466) (lf 9463472261)) (node (lf 2214830097) (lf 12483584058) (lf 2214830097) (lf 2214830097)) (node (lf 1459221259480481796) (lf 131951865233436) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860044840) (lf 12819152934) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1206980094170578948) (lf 3195205) (lf 1098981670956892220) (lf 1206980094170578948)) (node (lf 102816082649227) (lf 9150287701274697891856) (lf 102816082649227) (lf 102816082649227)) (node (lf 1712209) (lf 7084369475098456277038) (lf 1712209) (lf 1712209)) (node (lf 140753663541484) (lf 76974940848136) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10403094675) (lf 3309941) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286613) (lf 8043735258429244735504) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330671253) (lf 1135023662652096564) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147509) (lf 801722100888240148) (lf 8121147509) (lf 8121147509))) (node (node (lf 12550627475) (lf 136352529055768) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393267) (lf 14630469656) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 119860995244116) (lf 778331) (lf 778331)) (node (lf 9445872510601273245884) (lf 103366038880306) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 10134560903) (lf 3490077) (lf 101162049536048) (lf 10134560903)) (node (lf 1400995) (lf 14227767331) (lf 1400995) (lf 1400995)) (node (lf 13893165191) (lf 7084333443002902364200) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 14094426194) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301723143) (lf 3359055) (lf 5301723143) (lf 5301723143)) (node (lf 26941189349391) (lf 95667175669776) (lf 26941189349391) (lf 26941189349391)) (node (lf 102158438020456222141603906) (lf 7822284274044454305838) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 846751500763267080) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669491) (lf 864776894657298456) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211594469526) (lf 8855401025763917086774) (lf 118211594469526) (lf 118211594469526)) (node (lf 8389615731) (lf 9002839851673342902292) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280084) (lf 783718705078321192) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860085) (lf 6420223628153316507676) (lf 68723570860085) (lf 68723570860085)) (node (lf 942187) (lf 8855392031758801862734) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 134152767569976) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9740061028098951421958) (lf 3309867) (lf 108858631045168) (lf 9740061028098951421958)) (node (lf 6715398561535624495238) (lf 1135020368882270286) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 50033081278475) (lf 9150404808059149271080) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211051) (lf 860288695843356722) (lf 7584211051) (lf 7584211051))) (node (node (lf 26939175854089) (lf 3359067) (lf 26939175854089) (lf 26939175854089)) (node (lf 62125695688745) (lf 100065222246416) (lf 62125695688745) (lf 62125695688745)) (node (lf 8043744303020015894674) (lf 9298113871936450363438) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641320661) (lf 108861046964236) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3691175955) (lf 864780748316999696) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023607) (lf 95661001654296) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 9298113878533520130106) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 103365233573926) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386137229) (lf 1080971124630487086) (lf 103914386137229) (lf 103914386137229)) (node (lf 532543) (lf 8855220867485170778140) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 9298276037806919712880) (lf 1990819) (lf 1990819)) (node (lf 2105597) (lf 134153572876356) (lf 2105597) (lf 2105597)))))) (node (node (node (node (node (lf 286725) (lf 2105585) (lf 115462680232016) (lf 286725)) (node (lf 8117288054694580748428) (lf 1135014320159031342) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564859) (lf 864776894657495068) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 891787499385962504) (lf 7047258181) (lf 7047258181))) (node (node (lf 92918464454789) (lf 3506479) (lf 990907372917112880) (lf 92918464454789)) (node (lf 1384489) (lf 1117010368419266646) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 7600923341861002149928) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 936846585403932722) (lf 7449731119) (lf 7449731119))) (node (node (lf 44533509398537) (lf 3244381) (lf 44533509398537) (lf 44533509398537)) (node (lf 62126769446953) (lf 9297978747454954586128) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241820755) (lf 9298239972726016966702) (lf 6241820755) (lf 6241820755)) (node (lf 139104664461525) (lf 9396092940) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429642899) (lf 927848735286345744) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542169) (lf 1080959575597105176) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003542139083) (lf 113262583201856) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366077) (lf 120957419880486) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597579) (lf 3293449) (lf 909818389160394790) (lf 1597579)) (node (lf 1319055) (lf 878304194132918326) (lf 1319055) (lf 1319055)) (node (lf 1153027620231119008) (lf 9297996768450533867548) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911015) (lf 860288693830090772) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3473723) (lf 9002947957855609290808) (lf 11476787339)) (node (lf 101166412513416) (lf 6198808649475800924176) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405666967755) (lf 8855401018067335692328) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722695729) (lf 108858631249990) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 936836693155233932) (lf 3342701) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 837769598262853778) (lf 116557896908816) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045637) (lf 1080969471201902644) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 108861583835156) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378251) (lf 107214866432024) (lf 1946378251) (lf 1946378251)) (node (lf 136351858475176) (lf 12482723864) (lf 136351858475176) (lf 136351858475176)) (node (lf 12839492372788973043740) (lf 8855419045659984740416) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224653533) (lf 12616958000) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221666949) (lf 3293461) (lf 882803388063301680) (lf 13221666949)) (node (lf 10805813393) (lf 12885426211) (lf 10805813393) (lf 10805813393)) (node (lf 1026937276495052932) (lf 8855364982673246896156) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742795) (lf 12819251250) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321394720901) (lf 3162439) (lf 1062957271447568452) (lf 86321394720901)) (node (lf 15906349227) (lf 7084306408210998558736) (lf 15906349227) (lf 15906349227)) (node (lf 184725470322704) (lf 8855256906177794457646) (lf 184725470322704) (lf 184725470322704)) (node (lf 1990771) (lf 91268592222216) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 3539321) (lf 12013756563) (lf 12013756563)) (node (lf 11363716799950966136882) (lf 8855401004873196158992) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1098999269653364884) (lf 8855301946572114755638) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121032761) (lf 909808493555744788) (lf 8121032761) (lf 8121032761))) (node (node (lf 8043618171440365453450) (lf 107212853116956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260044443) (lf 981897974504865816) (lf 138001260044443) (lf 138001260044443)) (node (lf 17248690337) (lf 131955757547606) (lf 17248690337) (lf 17248690337)) (node (lf 1007735) (lf 115460666966066) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208417415) (lf 3473695) (lf 936852081955274800) (lf 11208417415)) (node (lf 56628540203047) (lf 14362894422) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027382981) (lf 9150368779262130241576) (lf 14027382981) (lf 14027382981)) (node (lf 1639371844329750628) (lf 852063) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13892722831) (lf 3211601) (lf 13892722831) (lf 13892722831)) (node (lf 96218744414351) (lf 9150368766067990708240) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 9298023799943902789678) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 936823496263729160) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670533) (lf 3539327) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 1116978477548142616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167513) (lf 8855301948771138011194) (lf 5839167513) (lf 5839167513)) (node (lf 8255332411) (lf 9002893894868871446548) (lf 8255332411) (lf 8255332411))) (node (node (lf 103914386186389) (lf 963877533915988008) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570810909) (lf 8855193845887406506012) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 9150548944137946316878) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 115461338054716) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 120960372670546) (lf 77978150488493595035746308)) (node (lf 8117414157133615890572) (lf 107214866432052) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738222010417) (lf 1080949679992504348) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443613413) (lf 990866691188293640) (lf 16443613413) (lf 16443613413))) (node (node (lf 756683911430455428) (lf 3162419) (lf 1099008059235991600) (lf 756683911430455428)) (node (lf 31338833174537) (lf 756683904919994384) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173398212802) (lf 9298023796645367906344) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194287) (lf 105015709335608) (lf 16175194287) (lf 16175194287))) (node (node (lf 82209907429036952849072136) (lf 3162467) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1466419) (lf 7896044212248988041232) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 12214255668) (lf 51132995625029) (lf 51132995625029)) (node (lf 1117027414004498644) (lf 846753699786522636) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 963870385950048390) (lf 1080953530431176720) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279119897) (lf 105557411659800) (lf 66524279119897) (lf 66524279119897)) (node (lf 1126020867820241098) (lf 131954281152576) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 114852675792889672658419772) (lf 11408900138) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1089541) (lf 3244301) (lf 9002857875967457067046) (lf 1089541)) (node (lf 1564827) (lf 954870335600754742) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 8855301932278463594524) (lf 680003) (lf 680003)) (node (lf 1108016365720617126) (lf 909808494965243924) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13624500363) (lf 3408193) (lf 9003074058645175894072) (lf 13624500363)) (node (lf 10994736874783047434250) (lf 6862891436130552741904) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532717255) (lf 837765192095268910) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225344864161882050265136) (lf 945870277333106768) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1543675923) (lf 3457393) (lf 1543675923) (lf 1543675923)) (node (lf 8929061901273685835922) (lf 136349106503696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785989) (lf 14362001460) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880247) (lf 120956211920916) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107127827) (lf 548888) (lf 6107127827) (lf 6107127827)) (node (lf 33539064487979) (lf 963875879145439256) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766869) (lf 116562057658446) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664395965) (lf 13959299120) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1543577607) (lf 3424537) (lf 846777889042399280) (lf 1543577607)) (node (lf 1319057) (lf 981890282822516800) (lf 1319057) (lf 1319057)) (node (lf 12027736550504854511682) (lf 9150539909450900865052) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846266603) (lf 13154902084) (lf 16846266603) (lf 16846266603))) (node (node (lf 702640716170477700) (lf 3293511) (lf 1062964968028962898) (lf 702640716170477700)) (node (lf 15839232170) (lf 8855193839290336739344) (lf 15839232170) (lf 15839232170)) (node (lf 16174948559) (lf 102266258800686) (lf 16174948559) (lf 16174948559)) (node (lf 7986896979) (lf 103363220307976) (lf 7986896979) (lf 7986896979))) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 9150566924451595370512) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 116560447045686) (lf 1761367) (lf 1761367)) (node (lf 140754200477940) (lf 1098959680723877908) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 51129237069845) (lf 10940022812) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227824150619963546) (lf 1117009263874179096) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752254009504) (lf 136354072559706) (lf 140752254009504) (lf 140752254009504)) (node (lf 974943) (lf 103366441533496) (lf 974943) (lf 974943)))) (node (node (node (lf 1122313) (lf 3227943) (lf 1062952873400696880) (lf 1122313)) (node (lf 100617059377319) (lf 16107724912) (lf 100617059377319) (lf 100617059377319)) (node (lf 13960265924) (lf 954855485616848936) (lf 13960265924) (lf 13960265924)) (node (lf 16175177963) (lf 16375513183) (lf 16175177963) (lf 16175177963))) (node (node (lf 13892706439) (lf 3195219) (lf 13892706439) (lf 13892706439)) (node (lf 855780147877691534) (lf 864770297587728400) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410819158163) (lf 119858445107246) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867093) (lf 666609713886167052) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 116558232961156) (lf 756694357259911184) (lf 116558232961156) (lf 116558232961156)) (node (lf 1515577) (lf 864783491727163416) (lf 1515577) (lf 1515577)) (node (lf 189121772027928) (lf 116560715481146) (lf 189121772027928) (lf 189121772027928)) (node (lf 16980599003) (lf 8117513229723985657876) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730843) (lf 864786796906020910) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980091067) (lf 6715398554930970476572) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 9298239990318203011150) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 134153036005436) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 14764802140) (lf 1335429)) (node (lf 221207) (lf 548916) (lf 221207) (lf 221207)) (node (lf 96718788228421268288176160) (lf 8855256896282189807644) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1892455) (lf 891789698409218060) (lf 1892455) (lf 1892455))) (node (node (lf 5033271307) (lf 3359031) (lf 7674692312553558081592) (lf 5033271307)) (node (lf 57728186064937) (lf 837748699420622864) (lf 57728186064937) (lf 57728186064937)) (node (lf 8634058124478159274122) (lf 119858042454056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 936856481008582724) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697059465) (lf 3178857) (lf 114908697059465) (lf 114908697059465)) (node (lf 32439150206995) (lf 9297996761853464100880) (lf 32439150206995) (lf 32439150206995)) (node (lf 46734814781461) (lf 1135007169977434164) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147507) (lf 9002920912068589207564) (lf 8121147507) (lf 8121147507))) (node (node (lf 31337759285257) (lf 1134996725959720976) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279021593) (lf 117653515960344) (lf 66524279021593) (lf 66524279021593)) (node (lf 1126020317460381850) (lf 8855365002464456196160) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 114852675792886373586534460) (lf 111062083518506) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1409392645) (lf 3375377) (lf 891806189405732906) (lf 1409392645)) (node (lf 855771900466610318) (lf 1135014320695902262) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1728707) (lf 116558702215196) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 81370840555540) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 15944059559941) (lf 3522881) (lf 8707800054874742849596) (lf 15944059559941)) (node (lf 15772016811) (lf 7895909104260166680592) (lf 15772016811) (lf 15772016811)) (node (lf 1071971074416656526) (lf 1080959575597154350) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507192107217) (lf 115455701016658) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5570256915) (lf 3178869) (lf 5570256915) (lf 5570256915)) (node (lf 33538661834773) (lf 9150512881256066826256) (lf 33538661834773) (lf 33538661834773)) (node (lf 117112149942421) (lf 16912449588) (lf 117112149942421) (lf 117112149942421)) (node (lf 9150697582724241866934) (lf 747678905225494548) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361547) (lf 117658683621400) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 13825064984) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353181) (lf 136353267253326) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 15838576688) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764917767) (lf 3391773) (lf 936849882931986480) (lf 4764917767)) (node (lf 352291) (lf 1116999922857476160) (lf 352291) (lf 352291)) (node (lf 98531217821735768159698950) (lf 9150666010240467468316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 13556768842) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 3244363) (lf 3154255887) (lf 3154255887)) (node (lf 15839232140) (lf 6715398548333900709904) (lf 15839232140) (lf 15839232140)) (node (lf 1728595) (lf 9297996778346138517550) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 134149546344456) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 3506557) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 9298275985030361579536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 136351656640566) (lf 135804116164759) (lf 135804116164759)) (node (lf 140754200477880) (lf 7748461254658811691028) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 51131384569877) (lf 963877533110681628) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026781) (lf 1117024657037197336) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 138555109113976) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 115461069619256) (lf 2105591) (lf 2105591)))) (node (node (node (lf 22541666230281) (lf 3162411) (lf 107759119401008) (lf 22541666230281)) (node (lf 127005875314855) (lf 16913031292) (lf 127005875314855) (lf 127005875314855)) (node (lf 13960249480) (lf 100066832859176) (lf 13960249480) (lf 13960249480)) (node (lf 16980484325) (lf 101161445556272) (lf 16980484325) (lf 16980484325))) (node (node (lf 9346855575561) (lf 3211609) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959233624260750) (lf 1080943082922737680) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605092909203) (lf 9150512897748741242926) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676557187077582389332) (lf 97865930522636) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1677910035) (lf 107212047810576) (lf 1677910035) (lf 1677910035)) (node (lf 66524279136309) (lf 1080956277062172696) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398278219) (lf 136351925076026) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 93469628776486) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638221) (lf 11677491246) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472861) (lf 7600842270470639566876) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925315) (lf 9150666041026793046100) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 120959433146436) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 134156257230956) (lf 1335431)) (node (lf 778263) (lf 117660831105076) (lf 778263) (lf 778263)) (node (lf 869299194305118368) (lf 102265050841116) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986798663) (lf 747678908379611156) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 3522871) (lf 9002893914660080746552) (lf 9597722763)) (node (lf 101716168335497) (lf 954842291477086224) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929465358) (lf 7822347321140702724136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946281) (lf 909835982755938374) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114909770817673) (lf 3342697) (lf 114909770817673) (lf 114909770817673)) (node (lf 102816619585683) (lf 8855301925681393827856) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241820693) (lf 12885426228) (lf 6241820693) (lf 6241820693)) (node (lf 7986896951) (lf 97866467393556) (lf 7986896951) (lf 7986896951))) (node (node (lf 3825410057) (lf 13086654488) (lf 3825410057) (lf 3825410057)) (node (lf 136902151184553) (lf 12214255640) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725718605853) (lf 9150539929242110165056) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180253) (lf 129753781469226) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 10000343173) (lf 3490065) (lf 6936804527508742930474) (lf 10000343173)) (node (lf 4362346525) (lf 13087752250) (lf 4362346525) (lf 4362346525)) (node (lf 11953940565910645915652) (lf 136349911810076) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860028456) (lf 11140849702) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1206980094371930116) (lf 3227973) (lf 936856481612562500) (lf 1206980094371930116)) (node (lf 129204361715851) (lf 9297861653864642740240) (lf 129204361715851) (lf 129204361715851)) (node (lf 62127843434513) (lf 100067235512366) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507124990160) (lf 630578717843881992) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 64325524332597) (lf 8855391997673941401616) (lf 64325524332597) (lf 64325524332597)) (node (lf 134705007206549) (lf 1080981565829988404) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147497) (lf 828743699055116308) (lf 8121147497) (lf 8121147497))) (node (node (lf 14698111123) (lf 138549404860440) (lf 14698111123) (lf 14698111123)) (node (lf 103916399583387) (lf 16107044888) (lf 103916399583387) (lf 103916399583387)) (node (lf 778327) (lf 131955623329876) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 107764085456946) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11208302727) (lf 3522845) (lf 1062950674377408560) (lf 11208302727)) (node (lf 1466531) (lf 14228414548) (lf 1466531) (lf 1466531)) (node (lf 15503909063) (lf 95668786282536) (lf 15503909063) (lf 15503909063)) (node (lf 9224444023324234301610) (lf 14093639762) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301985295) (lf 3408207) (lf 5301985295) (lf 5301985295)) (node (lf 91276186993368266130636814) (lf 7822203192758487072784) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102157552558725185994768402) (lf 7896071250339426730030) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880243) (lf 882780298319101960) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980732527781374738436) (lf 3408255) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 10469212184) (lf 101717107859607) (lf 101717107859607)) (node (lf 135254360342678) (lf 9150666024534118629430) (lf 135254360342678) (lf 135254360342678)) (node (lf 8389615723) (lf 7231970434992514236436) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663781805736280076) (lf 864783498371137576) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 756690502795198492) (lf 68723570860061) (lf 68723570860061)) (node (lf 876579) (lf 9150539936938691559502) (lf 876579) (lf 876579)) (node (lf 2056431) (lf 107764756545596) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9740061028098951421956) (lf 3326251) (lf 1098987168514752560) (lf 9740061028098951421956)) (node (lf 8486322024707362447522) (lf 963886881576763476) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328519692063694914) (lf 102265856147496) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211047) (lf 828760194346844210) (lf 7584211047) (lf 7584211047))) (node (node (lf 44531361898505) (lf 3391835) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416622097) (lf 7822239221555506102288) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929188018558074372242) (lf 8855401021365870575662) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 111060070252556) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3691175943) (lf 878307490117713936) (lf 3691175943) (lf 3691175943)) (node (lf 31339772715033) (lf 819750793317302296) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608357357895706) (lf 8855419042361449857082) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 107763280150566) (lf 2072701) (lf 2072701))) (node (node (lf 121506572181645) (lf 1116999921649516590) (lf 121506572181645) (lf 121506572181645)) (node (lf 516155) (lf 9150368772665060474908) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 666607518017028104) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050817) (lf 13288407110) (lf 17249050817) (lf 17249050817)))))))
set_option maxRecDepth 524288 in
private def p36617 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc728e6c30319c9472e21b814109fd47263b883cca1b343642948517201d451e3fd914688471ffc21151c7886e13fa8e2c61b00a618ec03d912d923a209e4858826910344b444051c381ae0b8a1e7c407079d47062038771079d46fe0dc820aa37b1fb43788790a377091c065812685eb102c17a441f880a092420f51b98c0e18ea8dbc2f1236b1a5c34985fe887710a421d51b384ae025415851b189a6201c2e844279016109a8d7c607087d3b06891882a9a5334a476d81031e1934a608281071d81345679f81991db52e368788b8d173634341ca8d1497370dec1c18d28971b43c45cd8b8d06fa2e3a8d6c7dd0faa1d5a8d5c7ef0f214446216864b2222469a8d4c0390881469e12b809d0561469638686d90a89110630584409187242c46148479216211a8d1c60f0f5a1c2a8d0c8c5109322ac424519f8bda17bc3be50f98c5a43e28cec15d03b91f863f087df0fba09ec1b6823105ed466e202880b04a2108a8ccc80b232f094421251958d06100c18180d705c1464e4a78951125946460728126a31f0fdc8c6c7ff0849462e3f88414a313093421247bd819603143de80630059461e214860b087946168b187f90fd1457e127915ea2fb202c8be5183833214940b0518185ee02a40788492911f0274157412b9292223a092c12b044e04928bfc1991e852b6e17e830715b545f612885d0a2f7039c09151798bfe1bec33c51778296140a1abc40106ad45d641188bca2e700d421e5171886601940788464a2df0d6c87c516d814a12428b5d0ff005a06d411b5169915a459e4ae888090af254442b51658d6644b446e51638eda1dac2ff5161849a457e07281288503096c140515d814a124a87cc25b21f1456e20288050736109a8acc405084d455e10c810ca2ab09340955153835615fa8a8c68304c60b8a409c0f11025453e0528494a29b10cc17a84b700d611928a5c77309da164a8a4c76903660ed28a3c6890fd145162da85cca287101c3bd87e8a2831b940a5832a841f1b542ff87270e1d08361068223041d44c62f091310cd544fe1c8837f1a8944f6311805908a944ee05585f30be217b416181bd0059208e4a58822a273010c0b44759827e1d6289bc24f101613542e84759808607f40b447558eb21f5c3aa5135901e22ea899c5e1226324844a4890ea2531924333511d887a19ac886c8bf124b24fc4924877a21a21da88ac735031a0da2469c8d3221b252445d510583fe05aa877c60d007614b42204efd8e6a06342af484592522112479c8d3129220aa463c227044a0bd43f1836a8cdb1a3c17a41738ede164a0b6c173002a05b2334c435118d175633685d50cd11b1607f81688d7f1afc3ec86c491b3191c33548c78cba02bc24940ff827a04ec11b4007806600bc06c807501fe03f400388c7222a10c47da88f3088e14147db82cb1f4e3c747d791250a7a119c7dc8fb311b23eaa479c6111f6d2366479911c9193223c4a4893690db232443648c7806a00c4019802f221a3bb477d8f01224a119c7858efd0c0a231a003c0fd01ae03fc03a80d901ea034401988d91e3a3ed4003911490271a6425b400790263ebc2188467005e39147d587bd000e3de2409c02f019e028c4098faf0c06119c7d588c78c36447489488c6a1c3102c17948738d3212ea3dec1e503e2031411b813b10e51eee3dd87d50f7921ce12d80cf005a07940f890e0903f097c8774009903e21ca003c009000e0004311826b08a621c4467c90b119d236607f807501b200d40188033005e3bb477d843111b2441478548d991b24432897c7d30d66256c896c95d125544ae4a488d2901f203c4635129901e245c3a0863aa24f001c000861d04d5447e46388c99292245a409c02f224a3e84806911f10f2204c464911d08ce4002892c43122093e5e32486471f2d448e4a48876a243446446a48d980623c043018031006a3bec004800108ce3bf430d84530e82231c4a489170c76186c46c48f38e821e2430288f3118d444e3249112a23f001c0018649055d23ce4078917126e1bda40cc81911e5447600480012237186c22949199026246237bc63b0bb61bda88cc8131191445e46b893f11e1445601a8fa8a227248433551118906443e40e887ca21b00c4783510b8cd6442646989491241441e3f786b2a20b184c2a0844685df102c17748d988ce3bf240ec81d11b1440e4a4886c90f724fc43d51018c3a18ea41ec931107943fe0c3818b005943f60c48185005910962028424a1f7035c17f810ea1f301ac14150f7914225744a6441787fa105a879c13f06551c4e040808700591c3638985e70e1943c687890f321eb0e3c1bb8b9ca1e743c46a48375176543c61c48371070e2e8a855c6ab0d5242aa877c13f0db60caa876c2250456082a875c227045a082a874c35b074927f612d85ef06420a124c8c9fd132243a2873cfd51fca0cc47e2499193223fba52ac7db0faa0ae41e749fda1ce0cfc1988fcc93e33e9419f8fb893230cd47de497392e629544bf830313e125ce4b989fd05fe2642874cfcf21cf3f7419c8fba95b30c041858ad8a17742ec35486a520d942ee83786ab217525ce180830b12e543963ed90e380c643860338236a1bf0c041858ae6a1bb011422350db808605c286cc5090a363dba86bc4290a4610ea86ad0d521ae00c477650d79d86435601980371d79) (ReplayFast.packedGroup 6 0x165225ac4590969492e0ab81dc8f87116425c86b58fc61582357c6b50f861aba924c23f248f1fdc20b5245907e22d2921c0e521c149062db9232a47f036424f523d925e1aca49ac8b7126948ee12785cca473215c426523789aa48d612785d0a467092c2e652318d021aca917c8dd106d48b634790e0a4571a6487052298d0e0b8a913c8dd094135268fb8d489083043c42086b2a44b2064460521591da4852911c7610af948861498fb4a40b101421351e78b32173243fc8c310d121ae43f886aa3af016c02e8236a39f003c43451c384422452420c841126946de00d808e927b183449e51af88b215828c5c7611261460e06c810ea3033ea43068fb8a2f303a417751738d1e0bc28a9c14b0dca0cb28a8c011003a05c28a6c93b0f2d451e3c886090f251ef602187bca23b102c8a642ed88160bb263ec25718f9446e3079178a22310a488e46f78c0a1bda179c25b05e543ee20591b6a1af096c8eb4b9b886a46025bcd1f723cd2b6e019918292cf0bf48a84965880e48124b1c035235d25863b6914692bb027488849518806470a4a7c40b239d252e1ba8b9a87030e045bc494986122b6a4a1c3fd231511062148440927f10a48b9488f8c96223a498c5bd22a5231e11488c6921b10ac88d490b8e4e1d3a20cc3fd08310b8620182e08563095c15842af84ae0aba482c24521f5113e215844e88ab10ac22a435988020d62136c25504d909ae12a826a85c7100c17142df88060b7a241c42d09050d56200835486a710041a943b387fe0eca172c40305c910561fe841488270ff4209441187fa104221ec429087922e601d90d6887310a421c44e1885e1382228c42b08a1114e215845288af10ac22b44dd885e1372272c42f09c9137e21784de8aff16f42bf449f8b82127a2bdc5bd0af5219645c8864916f22e445b489f9172227a444c8b91111210645c884084432434110485d921a2172471c90d11c522ae4868904907f243441f4853921a214a446c8ab111920d64558834905322ac414400f9216003a475c90b11d520ce4858832925f24c449748e192622382442c931110922564a18894927725444a748ff92a223fa451c9511145224e4a8889292232574488481b92ba206a47ec95d11f923764ae88dc91432574450489792ba225a494c92912752426494890891f724a447d4907927e241a474c93f11d1235e49f88d6911724fc445482f927e20ba47bc94b11ed239e4a588e6921f2524487480d92922032476c94911d91f4e4b187d292bf259c3e9495b92be1f4a48ac9650fa5244e4b087d29223256c3e945e192221782487c90f0bc121ae48a85e090d3244c2f0422190d20882433c86704412196435822090c32194110481b90c20882007c81b001d205e40b800e902b205400748119022003a406c80d001d487e023853d088d0ec61ff83b0876b0ffc1da43b787fe0eda2bec5bd0af9128e2e084a2894317042504481885a1202242c42d090911fe216847e89c710bc2715201886248028f7c40723dd108e2028422884f094421351d384b6474a86ec43121b9472620391c8a3b710dc8ed516f8c5a45ba8d3c64b234d46461269190a2db10d48b651778dca45da8a7c435229d43be21490eea28b092c8a2514987fe45228aec43522b944f6215913c8cdb102c33642f188160bc217bc40b05ed487621a90dc888f10c42234497886a125a248c4350921123e21a848ea1e7097c879436788120d9a1b5c40906d50db6204836c89f710dc27d43d1880e0f421e5c40707950f2620383c88507096c141427f84b609fa142c25b05090c9e12f83268657097c1954503886e140a27ec43709f909f612d827c86cb10241b2436988120da2197c25f065d0ca612f8328865b097c19642c384ba0b0a232c43308c9124e21a8492892b10d424a4501886e1402210c405084147ee21991faa31f09248c7514184be450288ac409222944960239124a43700fc8ea8168a4333c740cc8ec8a42f00f40475215926e1be2427c943109d0bce13e82830c4e0bca909d0f908e548467dc87851f65483e0a08170a41b0bbc07680e5011d218e4318220a41700ec21f52098bde1c2a43ac94310e9226e4a1889a9193232418e52078d1e1af2902c2b30791480e03b8eda927b1be421f88c312792e8e0998ba2908f211c49e52018c22111a8ffc1c302e547f602f806b08e50bb63f482ed046d47ee035862d08c947e607680e9005910fe214843ea0d716cc2e64f139e9641ac0e98f1294ab070452a51f78a1614942908f6289ff10dc27f51f5847e0f5c8f9c1a903b947c628c90c090bf22e442f51ef8ee20f2a7fbd0d91fea3c942898ff6a3db1a2c34485fe98eb06d40164941928625021c0c38118ea2dbc1be8b6c98eb0e541c18c7487030e5c1c08393173947ae02f803f011d47a609588baa3cf3d9c28690c2a3cb3dcc86285172199478e3eb87dd0f652e8e214803b02c2468421f44ff8dca13fa5bccba316f1478621b84310a91477e0db80c504094776398845f0ac1352683c8f4f0a2e422227fc14b09fd27ae4f589bd00ee26521e6c407079931f632480950bc20abc48a887f915621fa5d1cba307220dec63e4ba3991a0dfc6a44b7997462de41bc8bb2a3b7050428051d98032008404751d7a3a2474a8eac01d011d474e02f8282a3a318ac31387e8a39f0acc1e5431d84b2)) (q (ReplayFast.packedGroup 6 0x192c24253fb812e02f29fcc7410a4a1be29fbc6130a7643729fac4070812052c372832ea7e7194433c53f18efe19e29f7c88510cd4fb669382ff196d4fae30186a70ccd4fa636d83289a3b0f5c68e53e7812a02f29f2c53f27c707fc0b653e1804605ba9efc64923654f760ff90daa7b71b643d58710982318449e44c05980e30141ec8c10a7b3186c9ebc05308a94f563ed87e50ead4f4e30d91b8a7a31b4c09c84e0a79f00fc9e6c539279705040b753c98082111a9e3c6d923b50dfe9e3837906fe2e3a9e3cb6b06f631aa9e2c409080a0e829e1c7db0fca1d3a9e0c40908164efe02f827ca3cf1a0c8f353bd87c6250a9ddc3ff0ec624429dcc3d903061c8c188837106ae250c9dbc89711594ed63fb8245061649d29d9c8b712bd4ec612e825b05e14ebe27b8562a75b200435e46df8dc61b7a9d5c71b06220ddc1aa5311805a47e498853a98dfe1c1c8da53a7a1c20bd415b82730bfd4e963eb8560a74717449d0c227096d4c7e353931f08e54aee06f92baa73f1f5c3f186bca73b1124239539b838a1dec2c9539990061d4a071c0e101c600b29cbc5b5272b200c9195245a48a10629c9c1a927231d8c1da538f87de47029c6c73306d94e2e1f98424a7131f6487282f4a70f1c8c0c18358a7030e7c9c05385913622929c1c8a312b54e06402915892b30f7c4ac537f9d9a3f6414c8fa4a6fb43fc2b0537b870605e49bcc71b06b14dde2988596a46318d49185375831a158a0dac1b5040905160a48145046d4dce273855aa6e305e40bd8d50a6df1d8c3b08d7e8b371d842cd91aaa6d7090c9b5536d849616d42e5536b87c61fc41c38414a6d3101c0dc8236a6cf06e41e753658faa1b0a9b1c69901e212e29b0c46905494c960c19324a6bf07cc07f535d914622ba97dd2fb08794d6e0dc91c8a6b31b6c3875357848a46543fb9355a2ce22b420c5353835616748ce492b922224aa8abc23d107e21748ab535183061c8c110889d06ad4d3e963810ca69b139c2af40fd83520ffc11e80fd03b603e4080934b90c2213c0d040fd90b22154427881b01fa068299cd339037e0c9a213c427268636429a4c60f0e154d1e028826ca6531a649945339a2824ce41945345901617329a1c3f32331109e6c88427165d4d060aa823b03b9109e99d8426a67b1d843c951e786061ac2213c80b084e479c99e533f90a6227299ecd35187e08f45e08d571aee0554188876303520ed4993d31703b9109e6e9880b23ce10142138399193635dc61f8309080a109c1b78d350352495c5e0823d02aa01dc0ee885910b6213c41e932703414cee1f49198a6731b8c2c95337830a0d9299ac31122914cbe0c1932ea66704fc1935331831a1582997c5bf07fe1c8c188932d86ae227e44f895ea65747e417a532981e20bd2993c21d021d4c963918356a64700740b45321837e08da98fc06f021d48be917810ea63b1f543ec8595045a12da98dc39922b21f5c3ec9308a633217c0ef531790ba22a298ac68304c225424acc1a90ec625640ef531390be1e42988c2b521c14c3e13082ad05e14c3648c85e0a61709bc17882ef0fc64c1a40ec4a1093e186c40e8484a61309bc17a930784620daa982c4e71df920b688c882ca60706b41da52a587d24a92980c2b3245703c491552ff81724bf641a88c4834b003c43e415382a6069297dc63b25f3246445e52db8d1e4b6a63ac4b9046e117463a529d84964a7297bc04524014bd63bc82bb079d475e01f91d700594bce8eb808ea5e3037c15682e0a5df08b409452ed90ae077a975c13f02dd4ba60e283cca2bf02348af52e7849e1ff42e852e58bca17d438752d385724b4a971c45908dd4b862f2914ea5bf105c0ef92dd90ba22d296dc8070d854b6623c8812a5af089c2e852a5a54a0acc2128223044e4a8296ac7df24d14b4e18f802ca5a320248c452418ffa49020dbc1b5036e1c4a967c24701960234090529f83524a7a966c1b5036e00b2965c26105514b2633082d6a53f0f7c94f518d849a4632963c83d10cd237e47f88de925724ac35852c5836a059410452c38fae1f743dc4927906a249a960c7fd0ee21ee295fc7fb0cea1af295ec72d0fd14aee343849e8dbf1b7c3f452b990121092170c68705c14a8e0dc92a2903b207443452b7807202f295ac65b05854ace3bc83cea5631dbc2d587b8a55f0acc934822d23814ab61f287f1082d4aae3fd8675240d4aa606b82ff02194a9e2218614a54b0acc3ea87d9079e08b493452a385664a8693487df079d4a7e3b183b6a53b201c2e7529b8fe24a5a94cc8090d854a5e20b92958f264a4e49d88ae8cdb09bc1b582310cd94a4648c882ca51f16ac2e6528d856e197a945c7fd246d4a2604380c902494a1e87e836aa50b037c2505283897a1722940c77b0b2d06960d281dca4ff19cc2ff527d8192030c016527ba1fa0d9291fc681247d49e617f80d724e949de02180cea4eb105c922810ca4e747b4361526f8eea49ba938c0e3025149be0de832507a149b6269917ca4cf1a0c1809266a4d70394934c2b321c1499e92489350d61499647e8854a4c7215c43149598f26217e42f8958a4c306cc3b483b6a4bf0b0c16851bb81ca46ea92ec45b0bfd455e8ab81dea4b7134c4039234a4b3092c2e85257897a45f292ac1bb0b29494e340849ea4a306ac2cf924f8ec215fa926c1c50ef6) (q (ReplayFast.packedGroup 6 0x48f420c5461905e20529c1c76927064cd291ed23d1165517e9498790a8bb0d341d35177886e45da207c639081e01e2a2dc651091d51663bd81c5079d515e2e9843ea52f1fc43b09296a8ab191ca28c60b28a1513e12d82a2a89b20043ab544b88724fd697c863893fb0d6c4fe832aa7e3016413553e98d3a4fc29edc09728954dd645183b49d973b2c19d8ec2908b17742714831908a20c235dc8010e9e1f8c35d52df9d1a1372885c3ed065944163a0856c9cdb15dc6de4e698ca2124a732c5ed0501398632e84949cbb025c05c4e598c8e1a943334e4f9dfa0caa241c0970c8e120a725c35b0505391e30e93469c83186c31d4e3d86b60caa70dc73526e9384e232806108ed380604b86472216120a445c2b903820f22437c26b061a222c4374d11a44a10fa685d2ad103622b2657c23f25bd251e09c8946973b1ebc1fd49478da6138a2dcd4131229152e3078710881f0c0c13543338c1e4f6a198c8b7128d065e2a58e471c9e384c19881971c36148c72683371c9e2b6c203840b066639041d7840e8667393419b81330665065e2a58e4f1c26065c7258e4f0b72393c56d8409080a0e841d282870e7238f4732861d0d8346e448e88c3087116e602185050a12146c72e8e6102824412207c5b9195d0d3e3fa841886675134a278e690c82182c9fa43318a96391c7098adb080e102c1628e411c8a0b6c6678adb058a390472282db0812102c6598311197d065e709819706620ccc20384050a360fec1018e6086630cc472343339c8e0ccc198ce4d06622b6c1a78409080a34342078e448667391c56d834f0812102c28d8e610f5e39b419a82c5195a16e472041979c8e2b6c1a78e13032e182c73486c106662e7470d46c1a89a390436083af05963932360c4070812342a0cbce4715b60d3c7098409032e386c5ce8d111c8e065c7098e1b173a0dbc3ed84090fca1014360875317191b0656d834f0a72397409c86c0973b2b6c1a784070812102c2028331066a393473681fd07f60b147208e4505b632f466083890e063322360c5391cba1b4c18e91e90871065e7238e13032e1b025b6c00911891b0656d834f1c8a066c204840b080a2e745bf82ff1529065e7238adb069e0dbc13084090d82046c7228e0105420a240cb8b6c8d83391472c8e4715b60d3c3f387db08124fa473486c10d5235529f4ce4706662b6c1a784090816513472082db1959152e9f4854b1c254fd601d8407080a10fc46288bf109224940b1866b07ca0f7c6b14869901a210a2a5d3f51c9e101c204840b064e4ccc19480231c361b1c2fa86db058639b4720854b059639a4324945508522b6c12a88690c3a3992a2ac8c321dd152e20385f508160b0c7208e6d1cba393c70d851715b639341a1854b0b730b6c722454b880e102c2028cb5195e32c42a583d907ae32e42dc8beca7d34fa43068e4ea7d3101c20493e91cd9514e00a8023019d514621f910d0ccd513e203840b28415136203840b0ca65082a25c577090951268908482906721f441993e6a88f0c0c1858b82a88b101c20593d4a8871b642ff5441806a10fc8ba8078a7ab0b5c1668653058521ae325886b234d21de43b843c9c7b39943038e4e95b72b6c9ea8e3ca87f226c430543d8bda19e2a1dc407081204fc19751e78606479c4408950a8730c2c1818cdca86f19448ae54358c1e1eac384543391821b3449486f8a853160427d53d5a81a31a4a14847298d34f54a19437f86fe31a2a19c409080a2e341d28e4a974714b45d1543180a601eaa17c5f50e1550b636c81410a72471aa15c011003a05baa14c29f2781509e19483270bde509600e8284a84705c41fc8710a843028c161541f84060b3aa0ec09501713ab62f682849ca7197405782c295b738f4a06840908162b6c2f186010bca179c309861104fe0a14143804b00360074736840708120cbc72382590d9a39947298741080e102c161861b0c76390448b861b0856203c487890d0c96192424c84931d594c36986863a95b72b6c3ed82291c0211b42e84e8f820a2cb2711c64b09052b6e71e8adb1c453a2e00884469cfb0c2c1818cd895b71f6c1148adb243e173256dd40d15b64fd472985511cb92b6e73e8adb283939f60198e1a95b75034204840b080a0a1c70d827d033200445d58b9f088e0de49e28e8b1d1e2b6c73e541da81a394c2a8854f1c36066473294151cda397436c8535238e3a4600a84469c4f2c6456e83011659388e3f28e3d281a08cc2b08bbb080e10242058e23033a067c71384470022005414285ef065d389e3f28e3d281a08cc2b08bbb080e1f6c2048e271b921d3c37e83289c4710243f28e3d281a08cc2b08d51080e35c45dd819d0332067c7488447008e388a748c7e51c7a50341198561177610246a884071ae21f6c7138dc90e9e4494711cd2f0622388a713c4090fca38f4a0682330ac235442028d8b0fb608a43fa937b112e22b48359145082a372c1f28c3895b714dc29a8e271d22211e099833b27f2211c56d541b89c218ec48c88eea7f3181419d93f8a83311542ed84e0a82f1384746c81911993a2e74585511d19505630287412389504e2e080df0441504688c8810a81f066403d53f98d9a4fe2a06c4090816502e316806b05095026328914ea80f006c0675405a5ba0772a01c4a50cd1500630d844ea7ff16048a753fd813a) (ReplayFast.packedGroup 6 0x5576224955cab530a347c155a785320a2c7c455a58ad62c6aad1c93b2679544e3839512ab43055c0f05461a8c202f2acfc6b722f948e691c81a0ab3b134c35f559b8e3656662de9382ab27225cac9559780460074079559584025612ac9c8a106a60b6c1d95591831a0db2ac7d5912b1e303aac8c15502ae34eaac7c15b189956360bd80fc959b15a4566538388024e0aac5c26f054556261cd8750ab0f0a64ac1cf312b064072ac2d00d1e560cec7e2558386763f22438c87127e1227e2008723113e4e1aac0c2230b2555fe2d9854caafb0e94151557b830e1402abcc5990b2955de0bc94d89023208c40855758b2a163c0df91c6aae708ac2ca55718b561652ab7c89b06b155b607f818eaad74cc4ab4c4590d35559e0a38236a29b4534457556584de0e923c0c7811221558e0e281bd0a015586264917caabf06341b553f18c464fc2aaec8e30941556e11285d0aa6f051ca9b5559847e0f944a1555791fe22baaaac1ab26324cf2aa9c155034108463ec85cc83c3078410881e2aa9b1bc43f7885910ba25044ab91bd0f2e1f1caa655518b324d12aa7c7af268955363538748aa971bc40aa8f60aa9347ec8b882ee85130a5c1448f88aa8f551caa48a9306ee2a52aa4c383071e2baaaa3cb051a6a0dd45515545871e05547ae50a5a14a34d4689838317314296852838f06ee2e82852cd5f06ea2f5a851d0ab214a1a9c851554380ce0a0aaa0cb7719160dec63d500186763c6a7e0d0011e4e0cec7e0553f8b524d12a9ecb77195215a4653553b838a0f42035c06b050154e6763828d1da5549603395249d973b2c76b53b78fea090c9db55138fbe1f64a89549d8de25272213c4271bf954de1dd832ca44f03649134f6b954a15ac5a14f699ed63da27bac31129b13dae35586a91ee93da67b586a71ed154d63ec87e30ead54ce2358560a3871c6c0bc91c2aa630a3478c552f80be01741b6552d96da482aa95c70d0c2954a6413887caa4f41ac0b6487190e2233c89e552586be0a0aa91d5250d52548aa92d01b0d56402aa91c6a720114ede9bd93b7082954863668133063a47a421f551f8c924442a8ec20102d9546e30e8638a9f7129c33494fa8ecb1d942425519a246223aa8bc2310241545645a815510ba078aa89c5b30f6554461269158899b1334094550f828a140aa86c7d90fc61d3aa85c26f06d502fe2538668817702fc00180baa2eb00d48ba5509838a165a877c87f21dd45d603c9175127d541e07282eeaa07540ca838389070e2f5aa83cd352a0b0e545cc55039b52349c1c78bb0aa031bc46e954ff8ad2115212cc09704b153f6111822d024153ee34d9179092553e6253915ca9ef17649f551278c3a18e448b891d2206230c893843ca23b4fd421e440f80a222ec46288bd220620a448c840e8f7b096c3de4817a2e2447212cc259102d4bee30392fa90d710b44355311a7624c429d3d1b5274d4d462df9350a6cb1f7c9b25275848a49d2a7ac655092944463059110a9bb1cb4a6e5169848a45a2a79c0390879479e34191e6a4cf1fdc9335279848a49e286bd3c121ad2e6e2058b9aa9e31484a70520b8c0e482a464c33b119153be01c843e91b3182c46c4e598c063962a09c40328254d5e1859356a71303b49c452a387da4a8a954c2452551259e2018966866714c419954ed90124562723c2931c8d4ebe39693aea7270f7c9c952ad847e4ab2835c7fd20d546a621491a892c710a44b1488f84ae223a9e3c539278d53ae111822d024d53a69bf82971da5539e04a94e58c920abaa71c523087d5386306843ea9bf160424a54dd8bfa17ec87f802d08c21582a6dc0ff02e14cc639a9330a71709249c554d18b625342a6cc71b06ad51661599458a9af16b494e54d58146027c87054d189ce5342a69c023002a04740fc80cea9a306ec2c954cf8496172aa66c7e30fbe1b9c8f654cb84560894103406580ca08daa64d37f298f0a5414d8fb4a2d30bfc208916912a109ae30e826aa98b1b7c19654c381ce08da4dcc25b086618b48b149b7936e26e42ff4c07847e09141218a8c975b301ca618d2302aa2eb2a61c15d02ae2e3a603cb5d180e056c61554c186220d228c6c3f5231952fe34885fea97b1f7c25b54bb81b212fc34084a0a68b09449a254b98ff21d3aa5bc49b1b6952d674884fca9671b3418e54b18aa24f42a57c6d90a054f6e184810e908b1b6c38545778aee21149ed54ad800210fa464c1330d9a23249fc54ab85664e3aa54c61321b9529e1ad90f28df3146437c54a5853e474aa51d103104139b62878e6ca943203c89e549f86560f4297cd2f9087952763798df8a937008c0b85499804605a2a4bc0b305a1525604b81c90179524e09f8168a92309cc17a44538936114aa47d2f9087d523697e80bca8ff51fc45e548b807e47540b752c7a58e043aa44c7af0e21521e2a88dc8902f10b4a408139102d52168fd8472a907011c90054818aee251aa3fc9190c6d51f636d947b827e0cb2a3cc35b103d114e02c862308a5205e40c8816902b2054a3bc8d7090551d6323857708fd3a462f38e90a8e7184490f54718efe1c2aa37c0af0cba125a06ec6db0659036e06d80dd1019519618594648f1f4a4c3c7546d86da0e92885c13f22150b8606f82e0a34346840af546b8ade51a647b88bca8cf20bc41254658fee1a0412284bf28c7)))) (q (q (ReplayFast.packedGroup 6 0xe641f48b05162a5aee18893450b325782b5ccbab2d6f0bfc5c256b583720fb41e64ddd9bba2c8ab59c64d1a8319dc2ff4cc785560a8c02f9644997b32f41858cc693ff3504016499593fe2652b57d6af1b215ac661882ff17fd5abe17f8cf2ad5b342417f8daca93b05b4ac7949d0e1a3d72b55cb7d06062e62664c30319915aa61c78a90ad4f0c2c17f8bfd2d4b055479056a386160bfcb1856a1a8a644e2b19c30b05fe1fd45fe81552ca215ac0d181ab19f6340c2d496330b255a7eb058aa986022aa2b4ec45926615a6e2b490deab7f0e5417f95bead33052c28056978b561ecab4ad6952d2e2c841c78a98ad2f0e1c1c48aa2ad2b34d45778395152532f665e8d46ad0730bc6d5c30317e5339e6d5830319cd2bee57d9683160532f61818cbcad271bc43798b42ad2316d494e4a5794ae0f8c1f28aaa94af2afc1f08af893ff295c17f89fead1f088c2e7568d8ad63372b45c7f50fe62c7ab44c98f060225f2663c2ff198d5a0e1808ad6aacf559c56a53eda7da0c2c1818cb0aacf2bdc1808aeea88f33c417f8d8e93df294c18189ee9bbb2ba41808b5483c316640f08ddd10ba16a44ab8dd526de46f2607cc0f02f2344a8e6c6f12acd3dd63f18b2f0ad22ca42b0817515662166578815503c22164aa6889b160e3dd458b4ae385fe32dc3fa836f0ad615a40aa83a519f6337cb2893050356340a570c30115522b5456f8ae102aa4c14b2881ab15c5437e66f8b47968e2b8267fc3011631337e66f830305fe368a66fccdf061633fa5a3cb1d06022d1a5ebcbd721be36a417f8d04a1bf437c8e64bd7ad062d4a5bfcba106062dfa5c3cbd717120c0c5514a91970e511c54c830115215a1e58f8af72c162aea5c3cbb115420bfc5c356858c8e44c2b41d0df1641577e3f195df297d5a0616784250146088cb32567fa8a6501c067818f2c8159f60a08542acf751f42a25679802e009406754078022501ab3bd453065959b633986beab270c44af04d6987b635a2437c05910dd55f616591992af9559e0aa87632b2537be30786789a831f9c69cc1432acd346e62c8d071bde59dc6c24c0f996e303c69c8d131a8259b468d567787fe06a411d81550b8259dab36c403047606a43f6966cacef037c9a556758fbe1f643da87b90b661c3ab39c24f01ce134409356718fee1052b37c369053e0db2b36c7630e3617042dc566b8fea1052b34c17906a5599e0b6814cacc31c3c3d950b78fb248da85ac62508c93f2e85b86a721693bae1808cf29dd3407c799833b1f953b9e77386ab0d4e3ba2773cee70d523baab2fc6db06555936b30964b2cbd2576b268d271ace0f6c61743af875e2572b15c7df0fc613c4b1556658fbe0b141e6965ca7e30b6c9f8566389d6157ab30cc0f1a4e0f946a0565f9b560f9c617565d8cae0b0a123c24701960482a8bc2252a2d594e2f1965280db007c00d801104ea43f4036565b977e0c045c2537dabb24df2613c3d507c20f8c61355f9844a57e2528c6db14a1596612e82d0acaf1a6c32b82d0acab0f84b0592dd03c5594e2f2869a9b0306ac0d48d80a2eb182c8ba5651847e0f84b0592dd03b5216e470885aac9f2fb41f28cb8ac9b593460783d71a3559361f083d51845592eb2383012c930f841f18c00ac8f0f841f18c58ac8b1f9c3ef87d92c71590e1e883faac6f195424955f1ac6e57c2b20c7e72c7f028404f8236ac7b3b5c3a08ed2ac770c449925639a3a20a12b1bc627055158d638d894ca5df088c97742e584c20b92a84c4370862150a528d5d50a91293e015802924de47b251dc437086a2944a848a3a9473097412f8a4f2a7628e2b19c4e70ad233fab18c56b19f557de11295f6ac5f13cca66562d9996217c662562b8dfe1b9ab14c1ab0441217e3b0859f0356217ab13c56b167d58962b58d9cac471f648a256218ad63622b0fc59f1b19587602e818e9bbb2cfc6bd8ddd0b8257d2b0dc5a909da4e6ab0cc5b32689585e0ab8c6eac2b15ac57f561387c24d4ab08ce1308dd583e3d68710ac1b238c45a560b847e0f8420a560989e61b9aac9c17929820c44ac98890ac0f17bc2fa869aac0b08948d8485f83ba217c8de56038b8205e407e560189d257fe112855eabfb16bc8a555fb86d20d9c0c48280abf308c409455f78462049aaf6d5ed06d957d61ed80fcabe713a42af502f8b4240baaf8c285055157be2ad853508e557b611583d0abd711642ad55e9811a0aa2af3c25b04be0d9aab5c18d2ad557961b695e3a2a63bf2ab5d1dd2ad525369dd876307be25343c855e1a7260f7c0d49326abbf1164ae554bf8d2a52fa7adc6f31eb93d667ad86a71eb157761289380a2bf13548af55dba3f611d2aecc4370866156aaebc18d06da3bf4aeac25f086e1b942ff55d3844a1ad298dc399263609bc4635587ab0e3b2aa8cd5191175574612e825b2a0d573e36c870eab9b1ebc38655cb89d2156aae4c5ff29d313a477e4295a9d20a549bf55c780220a12ae2c0f3046d570e37986f1194957064a691bcab7f0e245be55bd870e34d2abdc5612af6156aaddcdd70de634daadcd33f06ad56de0ad8be4ab6b324c0ad8c6cab67056c0ab8beca1671d840d5902f8f22217c0ee486da16642f4858902f27e221b49e955b18dea34d2ad7c6f10dde31baad6c763076556ae44d8356a29b1fb49b583e30de24532ad4d5a92011) (ReplayFast.packedGroup 6 0x87ca6c4aad9b4e2abc5568aeb160e08ec0aa885f160254fcb0a4aaf9b4e551c5578af715762b9458991cd16a92abe33d8da70e36551c3f9856b268a2c5c5888aab156a2abc2d4959915712c462cc823b15e20554aa6885f03ba06a458685a916212c5e38d8af91ed62c5c2d4959916a1369e5c38d35160a2af458a8b5719c308ec0aa96ba95c342dc5eb8a91206633842b5856919be2b842d98bc899c340cc9f683a5216e2a441208bd715f60e0c7ba83d30ad2337c570859919c2341ca4e87ed0de216a485096831b4e055485950a185fe33c2670c24106160c0c54e968319ce16a40aa885f19c140ce85b8a9117ae3dd41e9856b206615a45a38ae10b6642b2570c7d90fc617242e682250ac211842358ae0a0672bec1c1968b2ace3774378885b2d0e2aec4588155112a0d2a7bad199198d3d6611285cc997b16cc3db4afb997a2bea619c3db07ba30ca0f1c5ad24a9076e0f187d903b63d647b6c6b724b13d66ace81da83c7076c0f191990596567266dc03d019d2c3e1f3885e83c7076c57181e292b30554b2a41e399b62eac66d8c2903b61f640f18599156d078e85b81db03c65abc66d82412cf202cc3ef959d0cc20b2c1648673161e00f406780a1079e2562587c4d30fb22c3c2e44cdb83b6078cb5782ff2b7e5adc3ec959d09a6198466d8d9798022fb467fccff2299336e05987d919b633fe2cc85c899b71fd41228cb32c925454b054c55ac3e364a4accd931ac61fb44ac4c0f85560d7c15241e383c6076c571c6752b39078e85b8a9b03b61f640f18ab789a617220f1d0b701662cbc3ef969503b61a24346915d03c61fb442c96790fb21f8c2cc8ae30d7e59b42e8866105960b241118225079e331c587803d019e009c8f68569156e157ca7484f30b752c3e35f847705560a9421893f725ee14bc87494cc95c7134c0ed4ae1874a57c20f1c85916462afc57c87f514ae0554b059651116a068c0d5885d16a255e40f14ab7961e256455b41db83b612f43ec925915c2495c0ed4ae1a16e5af40ed8a9115c62b8425e87d90fc6514c2b485d10b92337c11285b30b5646bc2af96070a012b8685b87d92d7a2a440ed84bd01665a2cb4a8ae12ace216455d8b1f2d0e05541f088b510ba17242cc81e295c342dcb5e8a912d36153c2b58ae095c742dc54887d92d7a2b8c0ed93ed071e12f43f194531cfa44e46838cc70de23dd4a4e85050ad217442e48cdf044a16a48d7855f2ad645b4298852f0c9a42847ae909f215e0564a2a4ae3a16e377454887d92d7a076c25e87e32ace1bc42b485d1168e08948d796072ca65b043858b2d0d561aa4869485b99fe2b720edd0b70fb2076c9c58a9117ae216c2b5914528725a8c6ce485b83b642dc3ec81e1a7162a445eb856b228a42b20edc1e12d7e42dcb5e81e118aa4fb4548824112e602cc33d87e32cf2501ca2991390ad615a466f8c0f07a60b2c1f78cdb198e4cc40c68efd089211648a9836915c65a0c6718d671b2e05540d4928510b6076a66dc2410cf61f8c185830328725a0c666906b2a2605540d482252bbe076c2b08cdb10aa11249134c0fa16e25cc6078f592662189422c96072ca65accb3a4f59a16e2a443ec96bd27da0e3c05987df2c6659146ce957d1a3716cc3dc4c0fa16e2a44b5e93ed071e25cc18594392d0605546078c178fbe1f642d987b90f6e1bfc2b496b3182e337a62ad0b72d7a0784b4a968b2ace2a4405987e30ad615a45a38ae115762c7c59f815520d6594411281ab269a2d32570d0b72d7a5a54b458a910166331c5708b18988f25cc3ef87d90b661ee43db86ff0ad25acc5a38c178c4a4cc2607c3a52c8a55f47ac4bc9a8722c0e7b68d9c90b3090c11d8ab083c32164b1a81e1216e46641f482cb240a0e6412896ab2d7a0a1c33d940728a6591489c8327054a00f4b3f854f268a45f42cc84c908d6581cb29870b1f82303c5d48b6517922f645d085c10fda2c0a607d583060640ca0f0d0b72d7a2164b1a964101660a1c33d87e3280e514c89c856b0ad248148cc8251268a45f41cc83d305960fa4b2282a5064e01bc01e846b2cfe13242b096072ca605d4385968d181e346cac187ed0e7e07846238c23189a305c2e093830b5231520f0c15503c15a361818cb32b063f04819c7410d4e21c4819564186de4812b1ad0b715225af442c93ed071e514c89c8cc71cfa3dd4b538d8e9eeb02cc54893ed1cfa341cb2682410ad615a466f8ae32d0636740aa930510be369a571c2ff15c62ff2683cce705fe341a663c3a5198d3db617f8cfa953b0c2c181968c90b33db485b96bd23320fa41e9920507320dbc12880b30cf6501cb2282a5007a033cb20934522fa05d42cc84c908d621645508a9d151a2a4c54a8aa5152e1fcc2e08b038de258d242cc67b10b23dd455d8b13181e2c0c865c23b21930554ac9485996aa216455f50adad862c6a7b6d0b72d7a2a44b4a96a10ad22d1c6ee95670de23db46638efd2662445431284590dca1a6cb29870b0c9a42bc85696c71eb93db685b96bd15225a842b48b471bba559c37883a526621164b0396532d821c2cb628f6d21964324b63c1550d4e2aeab62c46b054a43a476581991e695b0e59f830115bd5b063268678ad7b2f5cb5e96bf87ea4662b5ecbd7081a2e1cb5e919904a20f4c213830319e55af669a8abd16ae08ec0aa92052332)) (q (ReplayFast.packedGroup 6 0x27fa599c03b0a5a24f2591c6e52d312c763fb923d24912c5e3f3814509f92c4e7b785151ec92c463fb841896131fdc3584b038fee1ab2091c2250462048a580c2b501860b4257cc14b0a912bd615981b907da0f3a571d33f03412b7e15983ef059d2ae63b081ab0b3e15f2556c0e5259d28ee21b8019086200ac51cc1690a8921be311886e940f1eac2e64a03aca65b024fdcefd2bb526663078844932b1894ab4498f87b6452498b935293132254a6044a78caa129c24749878b5e592c1f3968292ff536410bc217076916be683830b19cd07862d787b283b71f640ed81e11eda25fa4bbc5ad246525ce1ee8d6283b7078457181e103b625cc269917d2d7125ce4b981db83c2076cacf897e83b7078485b81db12ee5ac44bf86610d6e30a43ec82ff1b2d25de3ec8ab1157a2afc555959d0cc21adc67f485f871e347a0edc1e112fe1adc56f81db132a25dc11d868b0d121f7c3ec8d1f0de205541f3885f13120fec16383ad198e28e451d89869313263c2e485a91b190b9678a81011dc9076e4ca82e503c21a2c34481db0fc60bfc2b589992b3a26241fd82c7198e27d44fc868b0d121f7c4c3c9870bfd262657689f90bfe33ac2b48ab919d9261e19089fa92ef07844ca82e512ee364a4bfd59d03c125de34586890fc60bfc5018a070ad234044cc85ff157215ac67e42e5932a0784345868903b642dc3f182e515be25dc4be897f0bfe15a458e8ab92b4925de55696950ad625dc1fd89891302261a4c4c437003210c401585fb131205a4570c70b0a91261e11d8943116222542b5868b0d121f8c57085ff0de205542b4834910be0c3c4c38ab90e1a58bc59e49879676586c5a2497792ee261c576c25d059925de00c802b0bf625dc0b4870b2a95261e3f186890d161a342b589870b8208ec4a188ad116222542ff8af915da1bc40aa834a95db1fb433d87e315e62bb455c93bb0e322bd257cc68b0d1217fc11d8943116222542b587df0fc62b8437881550ad2263c1a4885f15720c3c9748b4495c31a2c34485ff0fc62bcc55c856915e9261e4c38b330ad217fc55c8b3495bf07844ccc6732b390b9685b8aad2d2a265411d81e10d1a1a2c34487e3132e2c8c4cc8ae916722be4b3580df02aa15a445888b5115a2d2c44a885d22ce0b942ff8ab90e1a5a4c5a183492c260c3cb178b50957358048d842e583c2076c33d87e30ce6331c16b82d1031a0fec15683b905ca0db2556ca57153b2c8c1f38aee932b5abc4ca49fb87a227be11191b0932b42dcb4a90b703c21a344fd8ae701be27bc59083e50fe2264c2e0899504761f643f18415116a217454e84bd2cda47b469a8155155a2d242e885c90b32077411281ab0abe13cc5a74aad87fa08ec0bd82210ace06ac2e48b410b522d3a54ed0b713de2c841f2823b0fe2105445a88e31162213c0f0868d13f62b9c06f867b0fc612842248d35153a2d24b028560953b0554224823b02f6068403784d308e927ee59b8cf705fe36624f7d6ad16ad263e0b6870d1ec125ce85b8a9a884f0164136421f9ca60b420f0c1e1216e1f6410f938b15222f5c213856b228a2c0a213c7d927162f5cb118a9c83c342dc3ec81e1043f087c213897187324812213d0b717ae2a4455689fb2c4a109c10f897113f65a0c55693ed216e2a440aa89ef17ae0e3c4b98c1715720f4c1f790df131e359a4fdcaad216e2a445eb8427043e25c417f89fb0ad2337cb188ab98b662b82556d0b715222f5c213821f12e20c2c1819683153a4fb485b8a9102aa27bc5eb838f12e6305c2d983d307de2b8466690df131f16fcac64971a16e2a442138bd7043e4fb473e8d072c9a363c12082ff17fa05542b4856b10be337c67d93051a05216e2d0924a884f42dc5488bd7043e5a2c42d9695084e5a1c55d88b510ba589c85b8bd71522559c58f8569168e05544c78971162647d42cc8ae092e3263c1f78c46884f42dc5488bd7084e569485b821f1522216c213897d17ae16cc570969a884f42dc10f885b1572109c5568a912ace0554b4a8bd72d165a7c18088b512e221748fa85992d362b7c570c18d216e25cc0ed87d90fc64cc4af985c90c4a12acb59965695732a445eb83ef15720fbc5eb830112e2311c56fc56b15bd2ae64be8c472b49216e85b8a9110b22f5c10f8ddd2ace216c55d964d0ad6055459f885f0ad22d349828b46955b2aa4558442795b22c2210fd0b70cf63dd41e98ae107d20fd4556842715725aac5bf84010e360ddc5808b6517522f6418887630fda087a580c30316b62e045c583110ec64e4c9a288a10b32570255ccab91aaa09041818bef195a32ec6658155071e06a4b16953f19821684aa6919c957319ec20083830e362ae46998b0118b2308c3f683110ec655dc44c889b1146244c10d83b4960309040aa8aaf1b0a15ac42f8d7b2a7e35fa557c15502f20e0c5574ab98e3619ec3f9830315722fb45f8856b17f254fcacc8bfa95730c0c1c18241157215ac575815510be4d142cc954d03ba06a466885a919a52bae1818cb2957305e41c18cb919ae0554557c311035257d4abb87cb26ea2262213cb87084e33246af44279a6a1034557830304a2109a557c17906ea33545ff8d09062205549c995f5114a1f3cad54aad8cf6551c6d38aad15422a545468a93152e2a943f984010e360c443b1821fa7262294451889b12b6) (q (ReplayFast.packedGroup 6 0x17042de85bf097a16642a3929b14d236cc6e295df2a2a172a94dc5c10b7e13b42738a651b62172ca5f951491d34a1402084470a0a11a473784bd243e14dcb1795692c624fa4ae58ea309875004ad29104820757c473592851cde170425e929b243e520c28285372c5e55a4b1893e92b9638340819105098623a447c56318c9e19442c7562fac5e3ad2ad5d5ab2b954a6eaf88e6b2c6239bcb25929b0a0a5956882850511ea23b4ae58e5f0a5e398a94dd5f11cd658c4b2580b31cde1f2c2e085bd042a16fc25e96551b7636c46e284d122fa59345948d8b0b5a16ac0828c391b960f9494d56558b8216f422c8daf1b6659342d58db90dde589c6db564d8a4a38d2b25c431250a39bc2e085bf097a1664b1a851d1b7647dc6d756358b8216f42df85472c6a29946d88dc50b92116c276931d2c8319442ff56358b8216f422c963389ce36cab18c4bd08e957c6af88e50ac5f572c47788f7220957c673786052be158b616c940aabe71ff42e45285abe6184425e86bf2509589e40192cea50b399c73787412be6589c35285c10b7e12f46e38db51ba6543494256278c2239aa882c5bf220958962df88f52209587e8958484ac3716b4a6755f3abe63942b0ac5c10d4a1302aedd5db087d580646084388903232c40788d711761204001843cabe739bc73386012be316fc29087410872576ea34856caafb17042de957c8b4716f42d152258a2a10fc91295cb8b7a16fc36584dcab870464a61514f807a453c25880a50b1208dc08c80ceab83029401655bf814600b22d1c7850b4556c62df81990a1a15bcabc95ab91da23d2ad3ce8d2af1569647d88ccab3f027c05284b688ff17042de864708fd56660cc856ea80317042df9400ab1b23ec2b7557d812e1202abcc5bd0b7e04d426f5577828200b2ab8c80f27b155a62e085bd0b7e36cc6e285cb08b208942ae5567900e1722aafc05308a14fa62e085bd11de23c4473890709824fa42d14099a246026415881ad10190c76369831caa9b1ffc21044858c8e1212aa5c4090e561fa2aa3c7150fc60d64a9cc26105e949fe337927eaa531a3c6ee4e61815e39829d0d3a10b95545611384b8aa27438c14255118e6215827dfcf2506763efaa7cc6df06514c9e0d49327253d2a0ea7c8a8315161bcc51254f9a9e22a043788a1c81db03b414154f18dde56c2a71c0771d951b7637086dd0fd152be39687e90dc2158aa50cdc31a5a1bc46e0549d89a61b0aa1cce690cd24fb607490e0a75f0c444c75383847608f454d53758dae1b543f4522981be48a29adc7270e4a17fa9a9c68f267f19d49d64d418ce2350298fc681097e1ac2913c245244d4c5e127880b22b14c160c695e4a5d316cc2e452cf8e521d3a942c729249711648d79249846212e2479ce5d11e6120a91ec24500ee0c14913d245021d48861858b10a3ef116423a51cd900a54428cec76f0ed61f74a5c87030e0255ec22f9162a2f71c0ca5c50018ff21eca77bceed06763bda7c8d0011f2145b637d94b8a21b14d422344f98e52158203fc4f90b2d01f603f800100f9434e4018c6589921722560cac118ca2b3c17f8c8aa15b422c28d907897932f2485642919f4a3ed41488f78a16f18a43f450a98bca17d48544cabab8632aa62ed3ed2acd2b0662e830b06022b0262ecc5d06062b1a857c8030b9942a63b69660a1434ec401691f900be0bd2655cd3519461bd46554c8d991a2b441858ca8a13f09145f8509d8a9a52bc2a2506787ba0f8c6b25033848a105a440c6830d6222041714f75a48a04327b7c6d909f5308e6119075211614b47a54f6d8c6a51927b5c4bf27693d5e1f187f128be4daa7aac659091d085e45888ad1136228410b83569e8f50841674f158faa1f743a74ee5a176419a763c7dd0f3652e2736c7df0faa1af2711c8030ba1377640086c29b4f2f745f3830117c136660ea81d91e81365e3088678970310cc5c04cad85d232b26c2cc67060232326bfc03329c5359e30394f29a0f182ca794b3d83fe2cf22e7c7fd0b9d216612088589a071cb4af94cff8ede55c21c1c3832aed33f639695ca99f71a1c9424cf7806a53c2673c803246d337e39a955e80d718b40354cdd8caa53e266bc187275d0fc61f8935a99ab1a9498f4cc9860e0c0462f4b818c4a17fa1cbcb81072e33246c8439787260e5c5d54cd3a21a10e2668c11b08dd33363a18747211933261c88bc0998f16140e34b45968a14842918f4e998319542474b7996f247dc5a44cbb8a123dc265cc2f919e132b602f8b4e98b308ac2c94c47a94222ea5fcccd119ba0f5c5fc4b4996923cd2611cc231e9e149c7a14c238a5614a483c4c17847e2c22268c24f09a245ea5ffc4d502492e2e0728120926b24d45884b3997162ce25fdcb7716de0c045b44b0996122c42581cb71190a0dec63b44ab8c4a12ac34d4935926a2c0a5f8d247161324d45844bed813a388a5d4d1ff1cd12e2ead3953880f354a403c4b878c1a40725c0cb7119360e546424b7f9eaa3d7428a8f56851f0a3c7698ec705223b32147cb7f05360a3c7c44b7f9ef60a4c7ec4b558c16181c80d4b4f8c4e0a025a6cb4d0a5a145c8544b4da13e146484e4b498a2e40525a3c6a51dc52d1683c85251e852cf60218533241d2ce676492211ef12cde7a38f4b1e8639b47a44b359d9e3fac1498f7c8b9f16cc2e749ff84be) (ReplayFast.packedGroup 6 0x2544064831906205826f2d2ff127d2f9e2a893d892ff18449f9458d808a033a2c5c58d0b161512448cb7717ce0554638437786ee0c443b186f112fe22441a3497f912e22844bf4dd986224e4c0ae8989931222926cac1bb049616b41044bc581ae4d3a49cc7290ab51c2638286fd0bfd118e20586970fd10cc695c86130b961724111880325061b6429a87088207040c2318bc6820712f48be846302061ba43e585c1043608543e292b9127236541118bc525060cc42739284978b118c08186e90f96170410d82150f8a2f126cac939020612f495c917d08c61ba43e585c1043608543e285cb178b16a49424939897a118c2e0961b18690cc625e92b922fa118c08186e90f96170410d82150f8a16fc6ca8de9178a0f9449c8dd90b52172494d8807072a0cc46f252b98ffa16ac2e452859b0e36e45db89391b5d4a0e2c987d50b9149762d581728387070ca04524b807a57028d7c3f3257144162fa87109bd747b46ee47cfa6321e42231c7cf08c6202c3fe88070b7e44146f58dc71b16372c8d785a9185a36ea8d7c1030dd21f2c10a87c50b7e12f4a678bbb18720e541f2833186621e3cb354deba20a118c40185bf1b911f3e8828dea8663040c37487cf042a1f1435286a90661441688284629cdf093c2e54dc5a526105a243ce190bfe121c2ca4463a506371423185a91bd5118e6e284632979371625e85d1044a089c3e14d2584521742616c56b177530360e2877b0799118e23185bd0b7e12f48be85c924b230346e24959870e2562606c59908c616fc2d5925d1776118c08186e90f96086c10a87c50b7e34946168f5718193496374869107ce0f94692493987ca1a42231c4bd25ae118a474c729235d216e23793c908e90cc620c83310e911a462d0931310b5118e08184bd08c61a4447486d908b24e82474c7e30a0a1164abd4691897a1a4234ac4350c1e5902231c4bd08c61a4622c84b888c7040c25e84630c2624e4257846e88c7040c25e88e90db21f8caec86910d2a118c2ff4939927239bc23f8e569cdf235447396151ccd24e6081860f1cd523a63f193a10abe12bc9f444638a0a005c22384bd25c5040e25e8e6f250a23a4081924b0ba2089c49c8463263a12d2231c939097a492c2e88229044e089447485c90b52040c9428a6314be118c9fc87e3297e5266279855ea7f338643f484b70e5a121c2ff493991d212f492585c90b5217046d784bd249623a42e485ab020639bc2e092cf1271492e25e88e902061f5c9fc924b0b8236bc92587fd100639bc2e08938a7f316a49a682250b95492e0819105897a3a663ec87d72495118e2f785f308c64fe2081c5bf220a040c4018dc8820717042df8db111d212f42e485a90b7e36ec25e85d1044e23a42e49259246a45f408192851cde16fca4c95091d32204c25b868d21be086c10a85bf1b1630e45dd83e5255a4b7442d5509a43e526aa4cc4bd11d217242d5925d8b7e372a882c8e9250a39bc2e085bf097a441492e86ef293217242e885ab044e37a498e84b6a93339bc92e86ef0b7e1ff46e5531da9323a6292ec5c10b7e36c488288e9250a16fc25e94bd0b5254242e485cb263a088c1138487229612e4532925ca97b16fc6dd51058e7223a473785bf097a1f642e485ab0b524412a4dc5251c6d52662828447008e1474b2685810a4a142c7195409837e00b274cc5210a3a142c74d85811d3133f60099498891b139c67e93730aba1f74398822b21fe17fc2468596a7f352fc25984b9090e08c4a8885fea7d308ac11894bd0b2d4e862ae855b04621f8c25c48e991d237aa974ce230e5257fa474c5c10b7a23a46d95295a52a1052474d2e911d257aa974c8e9097a1f5c2e882250aba11645e3c5c1178d492696e841491d323a46f5c5bd0b7e37126edc7fd25d123a62e084bd1cde23a422c8bc78b7a36ca474c8e9178e172c297846e978f17042de8225044e15843f184b91b6523a62e085bd11d20894113856109f21f8c25c8ddb1bd615ac5e348e99c4617443eb87d90ffa158492485c10b7a23a46ed52818a423a72912c1c525013bae3fe8eeaa20b37246e586ef1b7523a62e085bd11d13bae2d5968f19fd38663b987770bfd385e7758dd29bdb18349124a7b802e00a40b54a798026526a49ccdb90dde36da474cdeb0dde37b22c7c045014a033a081ce6f02061a9430285c10e82130447388eb1246247431b85d90ccd12062e085bd090113b6a008e06820757c4735810309da4bdc70a44ed9cde141427685992ca913b6737850509da4a142348041086217042de84bd0e82441447a88f7101e545449c94010a6e385c71693f91d0a097c0a586e50b1e58cc94d458fa97e12cc25c80a501de00b2276c50508624a1473784bd0e82441447a88ed2b9613b42a38e192a2a011c53d963114f2117422c845b11d217fc3b9914b0b1e04f4056802c94f34a6c8ae858f0b221f74115855e89db39bc282910511ea203ca00874108624a1425e853709da58d470b44ed8862011423a8a7914f613bc27684e725361174a5f959f00594a6e2e085bf1bce2a1640185c894f717042de94090b921f6440193a11bd529e62e085bd11d211642738a7a91d317042df8a7921a62a12081d5f11cd6040c21892851cde010422384690a0a23a494d93e90a5e5894a8ac80f11da5004ae58ea2a7d3130c752529ba50a))))) (q (q (q (ReplayFast.packedGroup 6 0x190e05180130a0a148c0b78f391e76177e16d8cf082bf057c35490c70a12148c28d90cf1ed22cf486844a3aa46128a0afc505217e148c0af44a38d7e128c6788b2d05fe45f46c745dd81b61754053809f05a1138e06d84e301d21756282846900c210cc7fc85090a4614848088f31203a1b6401f811104ba17aca1182ce89c7036c234806108660bbc12e8ff90a12148c8088f31056a044206dc0bb01b5128e0468127049a32e20afc16f1ed1036e23586bf08d201842198ff92a46406c5aa8439117e2494333912901b6191c7ce80890baa400a06dc46b2012018421986672252191c7ce900304ba02bc925802d1e0e022c0828ace817711ac2348061086602ec35f95a92b922d544a386a901b6057c21c88bf124a138c01d84a30bba00f40448e8f1e0d17764a38b5528aa44a47c08f9d0bab0974057802c892f11942f684968947005423495c908d656a405d894716aa036c0af8439117a239c354828700c2128a271c4692b9211acad480bb128e2d5406d815f087222f447386a9050e0184798803f0947023c07a84c682bf141428485232022128c79840db851a11acad484692b9202ec5aa89471eee3e3471d86a90206036c7be85df087222ec46288bd117e23b44248919124a199c2ea8e590bb2177432286430efe1e0c3c586371f0e1ce439f870d12b614c429f88ff1f0a3c6409a84e109c600ec2b4918b02bd177e28285090a463e1478c84a382823c3a06dc28d08d2572406d85050a46146c78c951d1f0d036e1e9846b2b5211a4ae480bb16aa251c7bb828d1c760a5c35486bf089210e469988bf124a22f44738919117610a408186671cb217642ef86450c8618dc3a2873f0fa6256c470889306960d1c01d81330982036c2514f778d5214843a08439117a22fc48c892529ee18da4a3d01b051a3e2a05dc46901765724284851b0a42251c1469011202e0ccc80e49479f1a3e141998f8683b357dca7596c481773ddc146828701760b247ce82db007a4834143846b00c227d4675843322fa32e43398d0281773ddc14684692b9211acad48f07007210ec45d88c511da20d405d8feb283a0b1c7ce40bb820a00e403084330172507405d8091012e3e740ec81d31f02097432990171e62537c01f8e61202200b42ba813f128e3f227bbc4692b923e243038439118a22f441a88e71f1211acad486ab08d25724b3a8f7705923bcc01c81050172131404b84990cd23e02b3ac4692b9211acad4828700c25074779803d2cea03d404756759f121aac263541d80720414a0e55c99efe0a347fc4f81a0060a347c04ce38bea59d2572c43308be57224a4c94919c62b92b65c3091b1d5b2618282f915b9338e17d82f9163d2b96572830519c55b1e07380e109255b16219845f08b217fc39684f70abe038c01684f328b602c227bc43308be061c2af84f70bfd5b0e01c911d8c0e187488e56bd9ef60a347ec56bb9fae044479056b99fb21d047ee56b78d1e076ab59c2d701460b3ab58c8bd117e246449294f70c715abe15f90e0ad5b1f5c3f186c28917122c25b56ab8f5637bab53cce7011d340e8d88807044a49cc3618d032d471a3485a569f90065a663948756ad271fe43da968f8fba52e2b46d44d0fc63772b45c0e505e95a1e0b68f4aa3271ca42af478d8e124b3a356c78d23261ab2ac8c7352b2120ce41993dead070aecb3fc77907a159d615b90faa70b0f741889335270a4c9298cd31923f54b7e96f93d8acab14c4b2a4e65892a3994b30ce6124561242ac6d58d119912a605484a90921595e2d6816c9eab161c7aa56558db258a62c08500a213036411f83fd0b824884a3288b52c524422b26c1cb02114426459892f116a238c41f830b0fee091498f868101b2180c24f810d0c8e02d43359109090950fe0bc943f0705592e1f386f10f2d59061bd8301161155562cf9554a20b1794882563586162bca8d2d1a50e1552ce55d8bfd04a20bfcb414c1d8a765732602cc05184e30cc60e42698a4e53ba12ac581278d04ae09582550d9a04cc487880d04d252cab19c3f5084929e629e8a78ac630c44848562f8dbe0cbab12c5e70cf12fc618584bf17e131f638f872118f946be12491aeac2b1534a6f8548abff063439a911506da57c613783aaaaef14ec109c613088d044601f95768217042c1098110abd710040bc8864abbf147c28e8f4ea033147c2929018ab831bb4332878c995f1fc40d5859f195d3dae06c8f6aab770914185922f81b248bca5d55af8f8e0ed2ad2c8090841567e15683b0aadb0fd4aa6556986763ee2a20c0510c0e5102a8ac805271554262f185ef0e21517639c945c86ef0f741bb4b7f87361cac3ab4b4d969a2dfaa5ed5af18e55286a5094f12b7550265268a49005926c64d889ad00594fe69fc95bd17814fe61c4839517210c7609c831ca7d3194424a53c9975635141ba8d1e999355b411b4cb99972321466c82fd1b1d32e66648cb919314e869a796589beb080416b4b878c0e2e1a5eac24b1c4630b25e8cbd10aca15ac5ea4bd19bea15a45e84c2da74230b46e48567178130b62b28c2ca7432ee46dd85691b814d3e2fc85eb0cf14c762fb85e90cf14c6677e90f8a6274cc40358cdea5ff102c403868f0fd14b8e3958368a53747b435e528587a60b5a941c0ff1e1f00fc0b74d998c9219aa0ebcd991dde075c7874de984ae) (ReplayFast.packedGroup 6 0x10cc71d848b043e0a5c045808d054650342518a9117ae502c88a8efd031a31740a59153071e00b485196b305720fb416894932c7e5a94a5944a3852e0a8c235826f0baa087c2ee818700460a5c151826f281a02340458f3300c210cc25183d305ae033c16792cd05ce205a2eec43300c20a5c0458f33005a0a8c137846b2d660f4c25185d59ebe428a251c297054609842458e3b08d61afc6e990a51b1e35549db8bbe852f087c22c8297263243e488a814b00d601848a984a30566485c16844a39e6601842198089160200b214bc21f091638ec23580610176000c66f8015011e061c35f8381214632a4321856b1b05087e2458e3b1e6611ac0308433043e1f8c85a869903b601ac05d8003002a008c550421f891638ec799846b00c210cc14b80bb00060a8c00a802309462ec42ea8409250e17740c28629063e051c23293292b86087a5d8c4a3052e0a8c05d8e3b08d61afc5609329174319a417844a3852e000c0118015054602ec2458e3b1e6611ac35f80610866128c232862915434a1c2eac6bf0702428ca9e44a3a65212dc0738ac0852f11ac8fd829710263cec0354297a3f62a84035922b015e1264799846916aa11ac030843317420a5c8518fd11faa130447388bd087222e428496ba852f0a5c2359523201211a47fc8b550982239c45e8439094617525d0c48b08d61afca91953c954347ec2588261091638ec23586bf011a3cec1378f5f2146344c55085691aba34fa550caa117622e845e98245270e159444b8bcd24d222b49b6895d2cd535762b4856b1aba368c6f993b726da376cb234d13978234d45a98da91abe37ec93482410ace344a7afc48b1c762e3279dc08d091638ec23586bf1a8d36762b48df29ab712dc646c2271c4531d64019258967f388c12580ce89173d7c0458f3b2a6a46b403084330916200caa5931128152b8e4018756902f092c11b44e389c632341bd83751a4d122e245846b0eaa3cec316940d2a6a46b479984331c46200c1118225044e1d5c9ba954b0b921ca4a05881721c219743849429029a0acc194448b9ed2053c23587551ebe022c04695231e7654d48d68e3b1e661afc030843300de122c63a8f7704c236745e48bcd167e091413793111ab63c3c1bd81791be62b8c9c34c758a723d82245cf5f01161d549e68f5f011a022c79d9535235a1d5471d8f3308d61afc030848b18ea05b47bbc8030a7e1722245c62d0866008c0b7870909163c042328efd2d5e502a63ac62d281a10cc016813b02ca3c3c5e491fb05ae45c40f98c749ed33d7c0458f3b281a54d4799846b086614140b6816f0046050409f813b1e1e4b8c8fd940b01e231d49af81f105ad3d8603084330222483c9e38b3d014a49527afcf3b2a6a46b487c88032a953cee03082a300060054b534f3989d63c3a799c25b0052000a787c18723253c161fd82d69e071b642804f01814e02a432f4eff8e52598a779c0af05a1122e075848a894753cc21c88b91e0e142479884a3167a40425aacb551ff6180c7fc4eed8df61c042ff4e8f87e6107a5bfc80516fd38ee235917c9b07328491b84eb0fae157a6b5c24f024d351e5eb969b1521344e6fb8d831bb64ee46fe4ca797ae2a442b58bc8991b2e641b88bb099130c146384c67991a319c18483071641319e5a983051b5130ce59f8c331941318e6318f5f0a423d82631c5230a4a42c2619c3051b39256e1828d8e9237347c6198c0507ce35aa475d0bb1f951e2eada8b708f07329c631830119111d16633830315a11cfe3948735074d18e600a808e8bbf018404745dd8052008c00a927a89c7344c5d083871a8d09ae7b3851d1ec9057ea238b2c81b7000c23580bb08d209ac0af85dd01b6138ca7945dd8a12148c80381411e55036e0af80db087a00ec25185dd1e6614240a090128bbb00ec28285090bba050478c8eed0c3a18e448d89250bbd190e0468b768bbf4fac72c864127fe3ca22eecf2d27c63c0a251c5090a36403c0a08f2e82bf3fec0af8ff284d702ec235846904d6128a271c4e3117a3e2c48c951a89473fcc7c184390c3a4fd2135c0bb08d2036c21c8ffb02bf3dfc30e8639122e247448d9123220623ac492826b1f2a130424c8e590cd23fc206dc8bd123218e430e96b11f15000e05d80db02be181c2ee86ab0bbe5ac421c80bb01b6057c2ee85df09c6181c355851b00063c147c384a3224e0b6c7cd400382be148429185090bba177c05d80db0c0e1aac27196b1230e000c3218ef31e163c0c776861d2caa4f1c31c8eff0aea587c48b464382be148c28485050bbe02ec06d84a30c8619249f589212246440c1358f85167a3c62321d3dd1e35177e06d85dd0d56057c30380bb1f16187431c891d118653cc78484a31f3e0b6c89345dd81b6057c235900b0c0e02ec23586a71f06187431c8917123a448c88188c304d63e6425194f31e01138e35386072d6253ca262c6290e5211920afc46902be3fea251c25d00c210cc01e95be82bf036c353860308d602ec234815f0c3a18e448e891b11d62494262825d1fe6128c72c8ff0898b02ec06d86a702be180c30e8639122e448c881826b08d23e52135c2db0c9209ac00582ae894711a42358ff300c210cc9258efb225204147ca84c5093219a20afc4691efd036e235846901b6138c2ee85d50946004c0af80a30d7e190c81885df2081)) (q (ReplayFast.packedGroup 6 0x4e022b1c5fb005610cc21b92a5065a158c70d8d1d13664a9442a9343139521562fd802b254a0cb42b18d1d2636476442a89d9151627ac1f983dd1d9d21562fd85e900564a9419685631a3a1c2c21984371c3621542b48a8890ab0f743788855126315a44eb485587e63fba2b1d34313910cbe52689db130616646c285fb005600642198437039208f46fd92a513460cbc19681691262279c5168a0b144e170406c83dd02aa0ffc0d4876303ba215442e881b12ae05d40bd91bd146228d4394856293cf17ec015832d0bd210cc21b8e1b263634748ec870b13da01dc4f5856913cd27b600c81c9005605a42fd832d1d9626ce50f85691a6924c62fd85e9144a28dc98d8d1d23b227b438594e2865f268c95289831b0a00ac2fd834d065e07244d98a7d148a170449849b3936628fa50cc1790802498c9a049b3847a16648648a189347260c6c289a301b226ca4d1d2a51306166473289a3263647644d381a913820f7c3b1823d039217ec01585e900320cb40b4899f1a3a26f438587ed0de23b2c3e781011f7139966c28eff254a39940d489a69dff17044d94e65a54a100411e89c1134e399411088a927260c444cf4e658bf617a42fb85f1086610dc0ba81830aba26da71dc7e305e137eeb5f8a4c9457386c5154df386ee268a211c5fb0bd210c421b870b0a850fde12483f70845276e9a28a4c9263289418889db005600644e0816902f205541ba95f51e79237e92988df126136a60ae86f5205d368e15982cc9b0b1a64219843501e212ea6c1c22b044a08226afc7292bb12ade4038ab690e703c4439417381ba454c0a381729abb0e6c2104d1d87361cac1b4822522b5344e2f185ef25351b8637084fa9a0743e49944c0587ca3012613cc05184e3472646c76f22f61402644cc891e6a0ce478f4c89866e0d0c7e64bfb8f4e1e7c3f44bd38c1e18e25e6d6c919b20bec58c49df8dba14024eecbd315910ea632d83c105850a2614496bc843f3efc7fe41d9991231aa05dc24f1c4502264f489dd0602277a001c06108d6000c10f80bb0752323440086c30fc6193434596a32a6a1d3c30795d7179a02241d0860f1002462416382cb13c607625e6c003191a11ac10f80bb0752200436187e30e9e19d430780610d1e45f45e68bfa991b01841d4821f1a064ca471d800308d6344c64682f49a271f8c3ec864d2a6a42d43a7860f17420e82681c21f017638ec1d48ce715813226638830118b531be1e693d4986710cc22f94432325177e326864f0fd10ea610f80bb0752326492d806108d6177c00b8003043e02ec1d48c990cea19cc5fdc4331a0646c4403822504961b0c2e492730fc65a8ca4c85ba97a7321417f8c5e979b277c4b782ff13b92da6b1f95c48f072da41818a8e875311ac8be83a88c53178ca1e43a9843e1e0c31483a88f07087c05d8d8507520eac34e821f01762fec98985690f050ea6235838107522ec67ea86ab1fb118a603083ab0c512e8622f8b1f8e6a575a314d32919be42d423282f50c524c1a10fc46b00d64b6c10f846b157745f440bcabb102e2cb41828c989577205c183830b1591256e4ad8aba95df183c566c6d90e212aee6938c8915ed2a86637830915e5256e4ad8aef061231aa4adc30706162b0a446cacd151d18e68da85ff0ca64382245d58f16ca05745cc421f88d6023403580e51ad6023487c806b04b60184219927d030a087a186c7f90ead0a5e32686532485087e030802301ca0234205846b02324c840a28e6510264c6206dc2e905a1000e235821f000602348be8ce70755000e001846b2a45000e235821f01b6018401f808f053e000c09f917d02760a5c63a9259074a1f5cb37429788d6087c06d829700c200fc047829f000645f401180cf05ae0b44159816d1bb60fea082c1ff299d036e235917d08d61afc596846b01b61afc4ad40db843e11ac35f80db053e326206dc48b052e0b642348b552652036c5aa901b1e623fe4291803b230e515446288bf20062234492830d0cce0414320915d1e0d175699496371741122e10f846b09160a7ca91846916aa11ac06d90088917018431c848b052e087c799846908d6018421980030c5a45bca52834d011e47ac00982d705a2175415b841b1542402435f95231e563f147f98523119230cc384900c95430b5c20d83aa902f2c64b658c848c871794a1745d5a3d652941b0952508160b5c16882b705660b9c65682370baa0e6c1f983f5083a071c3f48e190b1654aa2eac2d70d7e0eac2ea95852a4634ca2eac74d1dda552c9ba83fb03761df2245c061242d0a5e2359523043e0a5c001801508d6018424585d5011e45f467383a88bab11ac35f808d0c8611ac8be85d48bbb2aec17f8bfc8bab087c046846b0d7e175486f848b074a087c14b8003030e11ac35f8f0f1dfe31d40a0958f08d22d5406d8f308bab023410f829700060dbc23586bf00de17741cf8a9118ba05ec2ea85671c46200c63a8bc9296617240aa85990b52514c0d082d7109a0f4c42b81dd035637322eec08d08d61afc2ee8643a2fa2a422eec56922fa2f5a2eac243048245f458f448b843e0a5c001846b0d7e128c245808d07320e746a3448b843e0a5c00180bb08d61afc030848a894756440a58efc8917061400a848b02963bf4b53953c89170db4ac8872b2a790a5e14f806a843f3ccc23586bf00c2) (q (ReplayFast.packedGroup 6 0x27d46af82ff0606294a6afd68913e932ee07384b6947f01dc08449b5936a490451f49b5997626d269ec029002e05a2685c15512d932ee9458a3e984f27d417c82fd14a5302e3fe92b097e308941b64ae18b3e4d02522c3d5148929de26491f6948b0dc4b184a3f97e229d451f8c0b148a2b841f18a7698172b841f183e513893016403914497e328fc5244ae184b63e9c7be89f504ba0b6c7c94ac193c6096c5708b389483167c5344a3f948228fa4e4c25f04b6272251fc25d158228fa5a4c39f13452bb60d48da893930e6c4e44ae1803e005c0474ac190124e2c4da4a678166299a545c6350d652a2606c9226950f1a045844a838a06151a540c2430722259253fc0d914610e4e1c9863512c929f69cb83aa934f17f42f589a694ef284451183d9141929ce0f185ad14df1f54919402b848a00aa535c391247927d612e825b13ea0bbc9d882270fb245ccae88a6b2cf2173453785b3274129be4fa95d104b609748b993b10fb20bbc1138a6b0b9a59e453785ab274129be4fa95d104b609748b993b10fb20bbc1138a6b0b9a59e42dd965904ba1ec41664a6b8fb248cc2dbc5b7269e4e8412e941e94cf1984b2c4a6390ae22bc2084a5b84be09741f791ee949b167c4f54a4584be09741f689c0948309748c692d1147f4d3c1674a3b848201dc0d04a39ab5e0d5a4dec23b247210c20e2c1c5137928de127906a946b1a4c17b4a318fea489a517c24b0b6a081a3cbc72b07411e563cb87bf0f2928b60ab815b18110c7e18f83d094571a64b1b4a278e065a3a50fc68112c91ae629d92008d6f1adc35c9374943b14347d84a0f8c0e3ed24f6c03b13d9282eaef8f4a93f31c9c31749eda34210fa209c7f128be104a4ebc3e318812756290850b2181274e28e851b0a0e430a0ebc1d71e2526f612f825d0ef60f424dbc23f047a25f24dad67915d9266e4a48ac09307260c1f183e118a1260e69e83e5181525963fb946292ab006437e8705274d24c6400920690ff49a41168964902320043a747938cf20b3a3afc8010ea11bb63ef87b68d630ff40d58d0a8d231cac1b545fb8ebe1d742f045f78dda1bac87745f18fba1eda010c5c1004117a6408807a8b730e5412192208ae7447c720444b8896136c8e744bb8c0e482c30d887e886f5adc35e443584c248a2219c3952ab103e60d587610b7a55543c9895712aa088449780f90d6110c61ef91f280431a1c2dc4019886610dc00c855d044a0084aec84238fae17320b5c7ff2c6500ae3408bf0803300842fd85e90bee17c421a89b7003249049ca8423150e15ac53f4019804200ac2188019086e28e421a89d70bee17c42f485fb136e00840158431003210dc53f816b02ae43647b285071ec510d601084351476287a21ac021086a490421184bb136a15944de44bb8ace275221ac02127290fde2b9946908750cbe3f89226804f0b5c16883e9058500860108027141e29cc2cc8ce707ee13244cd817b143a16d42d985a914ee274c5378983270629ac52d87ef0ec206ac49880d90d220ff4201832e804f10c421984d308dd00865338d5f0042282c539402193da00ac0108027003226c44fc823b086657643f18435086e157411884bb04561f742cb8401044a1f5c6af8a7314d6296c53b85bd03561fb43b091b1246e29bc4c1893101b2470a4f6c02b0042009c00c85b3136227b45314a2587ca4d0496e936a943f266c50ec56714c5283e2b4899a91ff501481946918b7a0884431891511fe1a42505c99b141616d44e94a0b8ad6298a4fcc433086e28aa4f6cd5f0ad629ca0eec23f035607724f5c7610fe21e424f3c8bb2246469a4edc72b15c52766395939893ab15a454049cba91e4f4a4e4c72b06cd271e88184269387234c24149c183720f22272c5bf0b7a13924d9cc05184d269e38593970e21268e4028420933f15243d78544927f182c49f432f865e27e24cdc02b0042009c00c89b092631a0c34089f91b0a296a42ad135087d188e3ee87d50ea5109e311842685230a2414846918aa615f21fbc431086611ba197c32f07ee21545269199049a00842f886912702456c1419507058a13548c84691803200ac0b485fb254a0cb43488d3513b226f40aa8d350bf617a43858431043e47842fd85e90e1610dc5418cbb15011a461e98019005605a43488931133e27542b5899a933f2a0c2fd85e90e164a944cf8a410ad6269a4cfc5fb00564a94196899f134637cc4e049a3835208ec0aa8f51062228bc51b87630fda36a24cfc5fb00564a941968433086e386c4cf8bd1047606a43b187ed1b5215a453f499f8862087c21b8b49177124c62fd85e90e160064015816923c11a462fd85e90e1600640158169254a271c5128a0f133e1d8c3f681a923c208ec5128a830d22287242ac32f231a00ac0108027003250221fbc32f149a032c8d78930865f29344ed832f07ee4d0c42a493187e6463c98e82d690ab0d3401085f112620a0c42a89c2926317ec01585e90862006421b9205073e27644cd81690ad627542d98ae090ab476459c4841848201dc9ed45638fe6158a1fbc32f07ee29322b1c0d9097e1a04184863510810fde1fb934313350fde4c18563126221548ec89b307ee0e6c4d143f787ee271c4e1807707163b324d9d18f13b124c62b18433086e268c70d918f1261268e8c789c890ab4c6c4e48a350492) (ReplayFast.packedGroup 6 0x132c4fa8a5306060bec519897113d1132e2658025936a00941fa93a0804b26d4012801707e6033a265c34d04a6294c8788351874a3e92129c00f04a6294c00f83510b6e434a1a8c029002e05a436789ce803f00a400f8025002e26c2129c9c913ea096c1a882fb04a628a21a8c9e3073e513a17fc68d09961b0a0b8c53b08ed037e2cf90c8801f003c06f817084a7098c7bc4171804a12f4014801f002e45f4a0440df81be29b40b8898113ea0bfc00784bd136a17f401485eb002e0fe4b4894d7253a269c2238a5f0a0208046a441719302273c50a800f02e2297c40384bd0052007c01280171362376c2e48a750b3216a451281ab14d105c601289f505fe00a400f80170a0a05c436789b0838b564423240df801e260425f8a5880b34ff48959112801f0164012800f130200a400f8017038a5022007c00f00b226d41f9869d2cf24e82007c00f1abe273a007c9f500b21a74341800f0be626144bd80df04a6265c3f786c914a60d42364c9f504a225d4364897906220ddc9c98993114e4e04442896712dd1b2612f825b2b2227244c5896d0ad2264a1a8c1a913ea037c2e089b507a6097c12d89b712fa105c45a88ad2826459c9dd817505c61c541a8836d12f1094e4b481c913ea1a0c34e89b507a6097c129877f07ea294c4db897d12ea34f458e87f724ce105c6858603116a22b44719167257633ec170864b0c3644c418c8f1e8be726d42f983f513ea016418181c9038a284469e8f1d02aa26a20e2c9f501ae0c0c34189b507a607122f9c059001e17cc52c89f50606072401480170d92288c0b486cf137d1b262e0823d13ea035c18186830fde2b043648763035207240148017240a57741cc816910d626844ce8377137521ae3678d351e262822367c1551e391b260e485fd005217ac00b8a0d2bba05a44d2870b148605543788f4e8be700a400f8025002e50244da805907a627d418180d70d06071684f8a672769003e0078a5b14e9003e0078975001e1dfc0e489b507d217cc50d400f80b21fbc0e283ad13ea1a0c34e89b507a6100c1f48a53136e003c4c2898d12fa170406f81ab0ec2167c94b841711be199445a88ad1156238c8b38911244633ec170861f0d91003e0e28a41075a00a400f8025002e003ca0446c98d9e21aa007c9f501ae1fbc34189b507a6094c84f93b52066198c05a80b7116a22b442e883f11c6459c0a98905232a0b8c02891b310fa003c21594bb12d502662b4943080b329b402c8025002e026433a80cf2cb1026602c8099142917ce4fa86870b82271411e8a23136a0f4c20183fb14220eb40e282ff0fe24ab451088b5115a22bc3b0859f252e22ac4719167122224ec3c8860924a233ec170861f0d9221aa04cc8070bfa007c2f585f301321c2c38884d30b9214c429d92e908ca11ba04cc25f1a7a134cac24059936a0fe44d38a6d00b202644ba4059936a0fe44d383f300b2284404cc4d3136a097caca929c80b301644da83f914e901664fa82ff136a0f4c3f89279206622d4456883f11c6459c4508905006229644da83ed03920f4c4fa8253257633ec1709229085a02743258059147a28549f38763105602644068317076943fe307960e80d313bc0b2854480cb01a403250fd871209141858964a1f7404c103498993124cd2877cfef06763ef2077c0ef00592bb63b18aeca1a303340628f80a19f1ebc36c9563239143260d592232aae5562396c55b26621cb419550c78fc61f643a850c18b521734112934ca17f043c08680530062025c03d9467017942de1fc820ca167011c0a0853702dd247e36c8535238d18fe355810700fa20a448f863d8c7e174c31e50b18066503a6f5c625216d006600c8dea8c73006431c4bd380322f4a776c0191dd9350600c8d409a27006468950a580324caa671c01919c51e3600c878c82230064088470980321c22850c0192495121e00c84869c33006470c448d80321232820c0192535070e00c81c2a0630064939501780324282809c0192599403e00c919ca01b00649ad500b80324a1a804c01924fd27fe00c89fea00f006496941b7803206da036c01900d9400e00c94be9fe70064a664ff180324ea27e5c0192621038e00c80e29f8b00649d34fbf803246d27cfc01923ad3e7600c927c9f3700648f64f99803243ea3dec0190f793e5600c91849f27006488d4f87803245aa107c019041d3e1600c91629f07006487e4f81803243fa389c0190e2500b600c802c8bff00642ff4f7f87ca556494987949e170f7499a4a39916222b444d88a114713306334966119824fb277bcef71e153dde236936c9ed355a47d14f658d0645a27b0ccbb08c910ee01c843a984f08bc3f44a518bce2942526c3e51499275628e89d4936710344d94089984e02227afc3ef255d3d4625f95ba995f0f946574f3d95b64dd20f0c76f03c13cee03794c89e67028cb32431f837a0c7a6aec8051ab909a63068268837f0914910407f837e01fa718c72522d9040e0818e309cf3040c73c4e9782063a5a705c1031c153ace0818eb29d63040c7584e8782063a1a72dc1031cb53abe0818eae9d43040c7504f2b80320b644fa91f89e2710048e14aaf87b62aba528c5ef14a13bfe2cf90b292b3090c4ac489f8b7e227a435c25710d5399620093509bf708fcb094df386f64eda6c2d22b2a91357e1fc89b494a7)))) (q (q (ReplayFast.packedGroup 6 0x483412d83648a53144c29490c287730b441dc82d6a64319a4168531d9b420f9c615510ba216524a805d5e720154c4e18f83fa933f0fbc8a9899ea6230e3c6cf4bcf87120e1c5e750f5871243d2983c311035228e296ed23917811fee33a87faa5a724a4a2652d187de0b0a192c9b5064a0f3a966cd910de2364a1bccbab06f22e7a0e0c0230382527a95ecc6d07c6327295dcd351a3e26cc7a74b7ba2d62dea146d02d209e0a3484c52b1837a3e72957c39f07f54a563f892948f1f1fc43c78942a5431fb437887489ad335a469a432585760c941e651f1a8160a928f2cf810abd3d8e11b8e8d81560b0a27bc02909ed14b68f2852d23e22722689c545028a42724b0c14513bd1feea2787fb1ec64e7c6898e8d12c23bb2437c2db10dd4a761ca95bca537047c08b8236a24f449c3f45293a01a45ea947d00d2971031e80691e10f321fa2056c0ad0921030606080c700593d064f8904f14ce3d02943c23f083149fe3b787e899a71f7c3dc44178f1e105a14dcfcf1fd60a6c76746678c16334c33351d195b6474293ec76108251bde37b9590949f475c52784fca4f726d4105820d007e404a0b1c51302c549e611580b11f0549cea3d8546a4e313fc5bc5263879e06f436f83caa4ab10247c1802d046e051c1b6524b805a39a403f5249804639a23cbc7970e9d0a5614a937ea3ef52bca8885fea3d3061c8fb502199362dc42b48c9496f73c3482e905105225b0c8104b75936a3bb43da4b6f96b22dec5b78caf16e9192e07f81450a910c768f4831c813b192c04e849b2892114a8ecc407078647621e3c409031a1cd411b83c70fd1063e394818ea47b3bb4a86523997862e9c1bb8b9ea4472eac6c885691b15488601d8f1ca42f5ab41b45215981e0e920cdc19b033e3b12906d0f106d147e6878836ca3ef13ac2ae51f5810649c25add5b316b605745be4f73a2023dca8f9d3750dba15228f6c2e9054108ce3f282330ac11dd63ba83d0a3c340343a751d9846e050c36f51d78ef654ea8e7d00d1021470e30786b70e2142f631785fe8d131a2485e4ac5958a0dd45474b0f82aa2c3a11ad1fd050904861148235024146de8db8284937f20144df51b787320aaa7c3c0f31f0d46d68e89512823b4744a12832a822b047408a8236a36755d427d4a43863e290a8d0d0f10fd1467620582f121c2018c8b14dfb803637ea8c5cb7117c605546364fbb9f760cec79051899dfe325a567c6ab020e2b3a8c3c3a12a6946163fc954aa2db1a3c16c89f50816200480687e8a2d7000c2375163a3a20a0a2fed1410bf914a629489c88a5b272429691e4a263193c3ba85fe9bf700446fd5127a57a1cc42ff511fa94601ea57fcb2f15362c646f98afc95e72d0c5798b4115fe0ddc586511b900e527288bd26f07a21de42ff5113881637ac8b8510d9c325822880c5230a4a147c86250f18e661cbc2ff4cc983ce3322877ce1903861652864c2d913ea1a5c34990bd8e12543284fc7f905b227d43a584631dd9420632c87e8a0f71d2c3a687e8a04f194c2ff4e65835639927b8d58f09162ee212cc05104b13d9e05380f29e9f3d3c3a3874321793d8e3ed87e70d793d3e84d874121313c7e3178f849d1b431c9d64e5d8ff21ed26fdc01d202d357e1168227041127b60fc81ed046d261629181991afe27b4462800d13093526af883a4864b0c942ff4cf78f464dd22f9c7410a4217cc67b4d3da22e5202685c7411fdd049e126812697470d6ca05434186823fba589c08d05552b86a2687550c1e4032566c13f00591f3e0d587610f9d2b06309853515992aae5608aab152605745464aab82ae056c5554ac1953e2bcc0aa8ab494eb420483d902712da4122538cf850f65299e1a08fb88cbf0aec32f4a65a0b607547864a63a42a138252dcf810ab9296647d856c8dbf1b7c1954843878e0b0a0b1c13503aa00dc2bb884302c5294e8a9924d22ed20c601b88311cb9290e0e0802c9483172c2e48225274928f60c2814c946743bc7914a2986ea58c215ec2bd03824a82512c6110c71288e1738236944316a4211934c94371ff49474a15894a47ea372c14b0dca38f2508c605220128369c681850a052826309910c881f0a6430e840e93d314fc9ee49e3807e1b124e4c9c913c63dc42938f6293c7143c2888f6693932c4c7b949c5815608da4dfc72b2b1126ee11f83872aa526de24984910cb2164a4d4c23720261b1214ac36f298e0a5476449a5847e0f5c92491f4934308fc1f08a631bf5267636e950e932f40343a949938262072c0b1498d8e82521a4c5c19912eb18344ba4985905242c24c0d52d084d25f629e951c92f72a440ad8bc892f3004499148db807e524a424c84911b525d619d8ba28aef44ac476857692db15444b68e8d27a125c616b82d105760fea4b7c03f02d125b62a8913c90bf4fe46c8885f175525ae14f968a8d9f014c367496991c62272494c7270e4a1f8c80493ac8f231bd42d08790914f59b4818486b802646da396c03d25e51bde03593308d9f15440cc81350ade23d440788ed28311b2629b94828bfb1cb40c3855c8be7230445e892912321bda00fd1412449003e50a800f003e16de40382fe899720ac9f342538ec2167c209402583562b8200fc98104a629c4265825304be096c01285b7003e56441d2401f803e15a453245b79f4a0e241c789a88997) (q (ReplayFast.packedGroup 6 0x527424b8abb08de12bca1794a5a35a200caa594a386f23e921c2c38b070a2eaaa4fc2d10cba009a93fc7ff24fd52760019363133552663818deea91f4bec3885447aa1a1b7c8fb52fbac0e4dd2840d2fb1f69195632a90809e8b101436f8327288e0caa093cabb080a57dca75824d2986049c0708f44892f45f424b54878fde0f72a40c86b1e8a2aeaa3fd3e31f693d163348e6905a11a56191836c8cb34d8c65c44978756509440185c9092e161e0209576892f0eac1d094251006172455d80bb23aa595477e8e23044e0894435800f0e5610242378061092e12bc22d907b26ea19643cd85870d2a1df4a21836d24d201aa788cf4520fe0d0c8314eef9e2200ec01c8eeea8d32be437353f3a7e640b47d4449788de125cb0885871bd5519e30e8f78a8c7190c6f74aa1954234eaa2fcc91193212fc5644a6794ce3c7265bc3431f710be669382f9196d50fe8828dee95772aeca1f917d247e35ac0728cb8a87f2aec05d943ea89f0e047d250ada30a0e82656c05f195a42b2a26c79d1e2942b6aa5916298e30acc1fd4c5b9c623efc0634af9828225ba57bc13f15f12aee91f8abb21592b5656a8c7115860c0c62d4ad595aa0bec1848cb695ab2bdc17e8ad4a89306ac50c5447a54a581aa1ecd3315e20c24636542387720cb2856d23f215a0104047805d00be016c8be943d10061724abb8f152a1a508c3aa543da2fa0eac14887c387560e5c3e150ada3aa003c91f90ad22fa50cc16882d710061724711822918ea45f4237943d0f5e0fec15982bb078237ac38485bb244a1b648e38729132a1fa232bc65b0cae41eaa21c3b901b942b6237917d247e50f4307943f1c46200c11485c90f5642b43a59404a87f45f4a19543da84a50ce1d5942f872e3e92a12d50d10061d5478a9423aa960e82a0fd3c520f550760aa8efea7e746045a293f2a833102439585dea7271d349c9540fa3024fce9f991f79ed23c7235ac6b523ed50162ef8678a7fb08cc89351a1881246829fcc7e327e94f6e32e82c3181a39826d3ce311a81340e33b80c68eef58dc24984910eee41ea5fecd0326c52fce5fe8bf3060e369a9d2c2b727b5425602e805f0d220a44aa0509398fe32141ec8c9c9463424ca5b9094921b135440b4637897a417c786905120ba414c01c860b087a186c45d88bd101e246448684550a9e4ea406c86370ad228c45d546378c6e4e946c853f39f5210fc7dc94331f454e963518a88990f4e9461e4c799cc230347294bfd97fa30ba5b9c5610ab6061cb2a4b0396e631e41bd8c868a2f414479f851720b10de61bc8b0281134dfc04450ad9006018423595350eae13149f98d5aa133426485653f590d6475480b899a818f1fe406350998a42147483a4a1d943a3c72628c5231e3930866108c5107b230aa505d5df141614948454ccd99d636fc6c48d4f219e2ee2573c61d25f51d16573874496a7333482e874120c12b9e5a982fd06122b9a5a9cd0505f62d4a3a2c745195140fe7df82f49e233c4401b8f42a05b00e477a486f85f60c24678428da126426484b902d207e0a34355886e97fb369c17c8bfc97e7369c17e8bf2a7db30f431a8c3e938f3eac7bc89c711754f8e6e08c930c6a36fa9eec23d0ac50bce9e0805f277e039417953db84f617fa0b1d0591e1a415482d81631e7d1f0e40b8c9919362dc456490570ad212fc64a87c319214ee6a328c34a76f375c6c883e5187d4ed66f793b18ca60b329d6c5f52c494ea654d8b2f0ad22ca28eac01523a94e9e2a685490b52140a9d2cdd51b1e037c6e6535b80d618b46c2493d968a46049ad86351f5224f47dc535ba11a41dc7a6935b20954e863238666a4e31414938539f8c0e4e7a887c88f221e4ff29cfd47f087d4e4e3a585df0e114c9e92d800f20161cbc3999009273d48fe2698018a0734f9c05e809720712bb61128204944b4dfc512463f853218fa1eec3dd15d91e461f3879092ab4dfc4aa46b1847e1ac2646c76b191918e69bf863897a74dfc5e950cf84864c9a6ecc6f51bb11a263458688932700dc4c945b18a62433a034c5b100d142969d890a499c717946714a518bea29427e2d37f1f893e669bf8f988ca31944b6342bd81d20af23b9c4bf247d01fe3b9807ea6ff574400744958b0214bc2f284950046179c280535f81160214046800f0059474613091d0a6b70ceca9048ff847a23fa50cc23b143130ce61984f8a21312fc88446ad8fde1ab26f2c0351bc9008620180208d6316f43584da987ce36a2646c7dd19194d463289614a6571004a1f53278d0659026ecc3df1bb148c63f99230891714142454ba197424cc2803c7f32b812f363f6964a96f70f7c993481184be401a396cc8516e20e1c63641ed83f207b200cc6bf24b621ac00c803d011e0184067867326da216a0f6c1ed0e59006635f86730cde19d492d800f16f6200400c900d0d8617bc34686891022216c577846925d2384a5bdd17d0756496c5bd84690082023c02e805f05225ab42b0968d20412dee8be968d0d7e19cc337869d072e16dc2378b7b00c201ac316828323f64cac98c49dd979a2772995d11504f65752880c02d064b06f419249b38a3626ca135d10104d53dce7d58fad1ef23ebc04e8f8e936714847b9491b9366246a89fc5490a9a16c42814379a27e0de2587c23b161d4c8ea979254a41b0da4af38f82a187) (ReplayFast.packedGroup 6 0x4e5c1fd44bb824e012c91f890c8667088c67f4027804e012c91f9205102d009e199923f024e012c5538027121a46649a28599099247544018b7f1e8a0dbc001858b09761ce43a78725238e2de4550821f1f82560c30d8ef700724e7c3538ee88b1748fc093804b154e009c48691d510062dfc8cc93450f620b1c9c5943f0c5254343a791d305e21c9456a8691238e196478d8b7918c20b6e16d8f1886672a9c401802706de003c0258003247e4cc439486510e9e4d148cc83330b3212ee25d83f307d20fd4a1e858b192631dc64e8be31bb231fa2c5c58b1aaa30f46ba8dd521962efa32cc80516fe1014a868f150dbe435ca9895828b1719644a386a71e61009e55391d510d6003c0258003247e4f14562874b0e9a22fc5bf934514ea14c449c961d0e061bf43a6874b05a20b5c32b841b07d21c24013846321921df44fc858b144522fe9e2800f13360e84864941f16061c249c988be960709ec4fc4ac5a78a2a9c8ea950d0a9a152440185a9259e47cc2814abb85a231c416b4aa78096000c1d39331247e4ea4810830912791a4632c8690950f3ca4802833b1f8519161c286448c6f4094823896d20e5012e025863710d529d62ef949894cf00fc1d383a1080a201421280ff13c633240b7872926e624e49e392ce9123537c2fa96288d470bcca83464597220e4468f463789aa049a21ec3971ce90dfe8cc83aa8097049c26a8127001e4754236804b080a0dfc01f91eb291625bc047824900ba016c7cf936903ce07a420f84250fae20141d3836d01ba454c2a1437f80961a8c1bf889114ce10f453a44bba3a6435c2f185ef1d8e1c4221ec805024e11b45aa8eef247e01bc5438fa91f6a10f446088fb0c6e2ee464984bb07163e9225dc36f08521ce437484bd1772324c5938dbf14ba353c120840102f213248cc93450ada36bc1e985990f5e16fc39180d90d02460c6e1883b106e20e441e87ef109e237449d87d3147612843ca86450eba12ea543cd2d172231449c58a2d1e8529d61d3956d0e19299e09391d50d462244b2f846d1f520dfc282804b16aa3bbc23593450a6210f4528c8bb11da1e0a45fc65b05a12246025812708da2d1445f86a323aa34b42028891100a511a45fc6a3024e11b42a4914111221ce49f94891874e20d65a98d350783299c7d2437f8d46012c093846d247e0f0441a837f11225aac9a24891880a193c326910520f652ca1bfc405001e52642f6939324090cce402840509f25a6449c8729044a0ccc36c837f21fe109241ac60f074e20d4a5991a487831a8c0258405024e11ac23691d5247e0f0439c88052a1a1b7c9f943c1874e0f045a98d350bfa47da3c1cfab1f6252c47d146a39122012c5bf86a30e1a553c8cc46a38d46049c235933100962dfc91f9199268a16cc2da8599117e4ea47da893d20420b441f482ad27da08f431a8bc11bae1e0c6bb493d977e371c2b48dd2917f3ed46368d350c6a34ca448c12708d64cc40258b7f185a049c2359331069a11b477791d5247e4e9c3638a5123ee31b449e8d328d47012c5bf923f0d464d1441ad6ab0f56190a351c12708d64cc40258b7f08da475491f83c1968a51fc02bc54d0b664eb49d3404b9122012c02b948b23aa4e5c4b740579122012c02b95352949015e448812700ae0b44264866880af049c236889108d60e841b7804b23aa12f491f806f05a20b5ca12944300ae13241e0863798a23ea21e0cb271b7e362405ccdaf0fee2a2202bcfb50812195c3a686e907a62d543958eef0e72003c28287030e12185c9cb83fb078232b47d48ef506da3edc543843d273e05d429888bb118a22fc3518a75225620d449280970906121405e80b911b203643588d1f07ee015642c941c8097049c235846d097a01bc1d583971cee39cc8288f0d20a6417c31b8d070072002c025805500ae23140478835007e3cfc05e80b9047a072c9634a878e564cc484e87090dfa49344fc832d0fbe55cc1b648918cc2049c25e923f112213246428c9915922dc46368c91048a0e1c5434891824e11ac23691d5247e22441488fa907560e84a1288030ca2506430794990cf25aaca4590b71c621eb48e381d721b230da448c00f247e50cc9e09425100622442f6941923a5224630786791f26197631380c68ca3200c99883a12d3112be28d85231e950dfe8bd854d0c524e4a093cabb11223bcc093865115764644448949e824f48fc55d84af024e2244234837e8ca32aec44884af247e049c435804105a21974047805f0ca21754a4f4127824e3eba448c4af00822aec91f897f0c22376c223478382aa2dea348cad511221e0c0aa8aa706062f7232ccaab06123dc2328c86b293a124a17cc2f9060e0bf465844978c0e4f4c01c92f886ff32e49b19320824f049c24b94b7092e0dfa093c691024e19442578469247e196434894eb0ca212bc0208abb247e4c84044897f0c22516c65c84472bfa3efca1c46918ca212bc0208497157648fc435808f00be0a24a5c90ab1931194634896730d222aec99086511ad51a4624b8fa506ff4814257849708d20104047805f0522016c02e923f072e4254a9a869109722c0c1bf84bf158952e64bf92b927d152de9028ce7072d2dde3c18b76a9671eb4aa654af8db61c42257d17d095d520630787ad0df626d480180c6895f45ac2578ce7092e50ba257d23f2902))) (q (ReplayFast.packedGroup 6 0x301c5844ba99752516a6ecc4fb238e4924aba4bf9a3a235023f2c7e50abd2c365fc895d0d062ad458683e107b635926d2c01327c12c6e8e8869a961b3134615824516112ad658d8ab507ae2c326d0c0b11f011616a2f8da085db18a42dd82810b0a160c1764da197c6321460b8c989a531b9c6a04cb59a4632d469d82451a512e5e2b2856b172d1b8e99990f30dc64d9a6bec9b50cee35f26cecb430de2367c6fb8b410056377a621cc4d18562ad40158c429b373e0c1b64d7d8f6e1f7c78f46e18ede1b825a1cda11bf237840158b428d5731345b18c2b0d56216458449d59b66373425f8b2a93a7274c4ea4d6ba0ce36841ea8d7c9a2b1f5c68a49d593aa431428490cc9a531a0c5844d218376164268ac7dd0fc6449a683c20d237e51ea5e2c4031789340e202874b268a177cb554ce595e231b46998d2b27ba3022668cb2328b2454a627cf31068640725c3cb8729dd2bb65768c4e9993183c3388ff103b1331e2a4914105111f963ee87e30fca449a439c0f121f221ca65bd50d0dbe0a22656cb1507ae2af25c9cd3517260e546904b83996233941c78b82995732aca5e8d349917514c86d49c59b2243d468f40a7814e2712644c13f29893206b51911a93bb496c4ee4c7b865631c600e80f31a712a766c98d5906f62f0a20bc7f1082d295e52b8a9d15613186324945098a34af46424c4b846249e2610c16503ca01940164bfd8dfe1c1c2ff4bf7819a03148054bf3a0262da25eed63f019d2ece36e84fa911b22345684baf82ca3f2a5bdc4e90a912cfe00e81c69677134c23b4b03977e2a6c25f8bb68337066c68a499d8a924e9cacb899c95972b44565856b151d2bb62b48c4a93e327c47d342e59a520b9482b463d8d4a18f2078c69901e20bda56ac01b003a331c03241c78036071c8714ac5a1e20d9a553c5210a463d72550c0770482158a52cc8c10e8229624dec17913792a7e07f90da94f7090c5884a758f5e2b02315cefd21f2156c2ae862b2a85299e19a8fa2948b1b7c8a0813f0a8d25ce4b98d9293670f541f18d789307260c98e8d2289771d349ba84ba84d726cc1354a23944630846d083df1ac928c660684fc944730841f283d71af9278e3fa935505c1275e59d8a9f0ad22d024e4cd9d1bed251e28585251e59243625f8a8890d73efc17b82b721e242f23e1cb19097e361a0fad465176d07a601f81f503d24bca3c9c7930f8615942b48bb88f872ecc2b38d9e8f2736945d7856b1b351df66db8db10ad22eda355c6830d022fda351cd891b860f8c696462582ba056c5af42498492347c60483e51a6d12ee3be907a8917213c4dd443da6ba4982063cda70c4a031a179c6711a050a467fe828d8a163fd2144cc89146509261248d9307ce30a2124c3e113ad07b67df8bfa83b31e8c3cc91a083871a6485a41199cc2204a089c22b15d9023e3ec8dfa8113070c2cb4027936a07f453d40038006339c01340839c32164a02fc4090741009e013886b007a033c001805f08da02cc0cb81ed2729017e001802710d600f459f404b83ee07ac11b4003809611b48be800280332d4c69a4003804e0064041925b009611b402f8089011e3e741d5800324b6102c65c4003804e0464089811f0702496c061808908d200f40a28d390006428c52d82892a79000e06582c90596000a08fc4091a724cda047c01924b6017c0138083009611b423480cb0756023c1c093bf05e62ff415982c9058a19a4851895d1462425a047c0270232044c9e0925b01123e7469c80c3011d017e0138019009611b401e83ab023e513c061805f2015047e1d5843d289e009c00c81190226096c0418f9d1a72030c025846d011f00f4906805f8fae48d200cc04b08da45f4013803d011e017c025846d07560a4400c8027007a023c02d805d0f85012e02583a7240a047a093c5e32411047e0938027023645ac08f40038512000c92d80f50d460a340ec8bf321ce3f641f086ab1915049e02583a7004e00f443581271d1e033a093c11f10d6009c01e80cf024e4fd43ec87e703da48ca093c04b074e0e5c08f84d3004e00f4047805f00b6475400c895b13360bbc15982c9058a0c9c14890a318f6322c5228c80823f0e5c02583a71f49012e0138127000633440938027007a003c43591d5011e3e0c0258249024e047c025431d865a581ca62404b8756012a093c127004e0d34204811b0106046408980cb13c644dc065925b07560e5c82e90511e7e181c01d848b136a413c7ce81451a72145c82c9043087e0cdc18e448ba0a2415c16282cb206a417c32486a50916199a093d433004e00f4047800f10d63e0c8ea812704930924a0343c3996e3c72124c05b007a09248c791af27164da43eb87d92a5e405c19685f50bce0b0c3c94127a866047e013803d011e0fcca0341179a7200b2025c027007a023c02f805d10d60dac99393f8804f0f0c09384bb004e012c001880516fe243408b811f0106299c8e6490d8976009c8ea938b12dd0f0e09384d5078514b612d835f13510f0e25d8405004e00fc007886b23aa47ac047896f00ba016c1248e8f27160fcc11b83a70fae1f649918dfb0785009e093846d024e135401345298a5a27242958528917f200c3fe870c8e4b0eac1d088030d231cac3a746599f223e821e1d3d507860b3217cc3bb03de0fea0ecc2f903b1194632b87088b17) (q (ReplayFast.packedGroup 6 0x2c564eb8bb906162722576c30b189a0f5c6bd4a97952e2a642b58b20952f32b42b58a8d07ae2a5a56acaed16c52b2e0f88c20851b148414643bba2620eec19083d0952b0c8480b4a77a13254745a240af936a394c057910092d359f42a642eda3420e920e2ca7723ed03e66968c5d1689017e02f9199059603e426a915481f3017c9a1919905960fd41f4934f01f209442028969152a0bb49a28629275a3bcc239917d09922b2c58a854922a62b540e24b1592f251ec0e24acb899211cc1ad93190a6647dcac18ecb05323bdc0808ac885db0e6c33082ed268a2ce48be8599099211cc2248acb162a08f464e8bcd1952320ca438ca2979b2f344ab88e317ca3284a5d8c9e97cb15ac5b84b1597d22f942b58b5885db0d841af82ed26892a561cd8d3501f245f42648af118da2e4403b8ce485db45f473a91fd05da18aa4b4d19907d209444059343080a0e9c9a28d0322fa11cc3a784c921f21ca42628b39003a25e456a805716f2324a07cd25722fa0a9413083992bba46641e9866106de132407c93450b3211cc2248a95162a25a46ab8dd71782432c6bb4b15a4722c14378879512a6255c44d88e326f63534a5d8d54960b31046bc8db91ab206a42e080d914312a5654a8ddf157a2d5c58a90cb1609377e57e8b0b06ee2cc20ceca951556377c0ce8abd16ae2c54ac98b0481f313241cc95dd23320f4c3308d35268a1664612953f15e2343c5c88c091a6634dc6958d31080205e412087f30d0203e2612cb910ad634b260cc4050732544c1524b67ab0e47da4b4cc4918ae2d9c4b494ba96cf2d9c60c8c25062259a26efcaf30ad62a526becf9919ae2fee79582ee95d72bc45758d3295470e648f84a95952a2a8c54b83771549192e325913e95b32fec6be4a7797ae437c2b28bc88b0b266c2c28c990d06317a063c8032a1a1d3c78a82f50e52444a054d17105e9017e063934f00be02a42c5d3ad1de650fc8d184070b1502a685a80a9054a1c92054c0a90e490bb62e185c505d902a656c909d04c2017c16382cb018e0dbc239907308ee502c5d1909714ee3bf40c684bd1bbe092c6fb81c92302098456d820103ce426481282371dea02a47d4902d1fbd37866958d3315e200ac68f4ddf89ae0f4c33083fb23ae321c6f08f630d06479c6ef87f31b213d8e674802b19b137de5a28df695b34274548805f058e0b2c063934f0cc211cc8fe907308ee502c5d1909714ee3bf425e8bd71ec60fb456c80490ad6404c5178bc895b3092c62e8a9104c22b6c1e9836f0402079c91990250faa3694a6885af0de22b6466c8b190606363a56cc2430f1e4dbc3b18ad89ec7135c1e9866106de0fec8eb8c871cfa37866f08ab28b5f16bc5984df7a1aa503c7dc87411f6936b66c48bb91be6353a6cfcdfd1b5a0c2c5ab4b419682367c1858df6878f0c2c6c4405f9ec60f1c063934f054a017c7794f638e4a0f1c1524d0784964e5c8a285b51a0d3c6e548856b17ad103e2078962930f31744c38a56878f42f41e349e79ad634b21e3c725216a031c85183c7059a098456d934f08ee11cc83991fd09922e8c84b854f286e279c12580c5019a3e1a4f3c2cd1aca0a2469a8c5d23023e9c5a2891b075a222c067802f13ce3c6c83c874120ed0f1e1e387249d1b200c8f043c78592428c063865304c22b6c23b847320e647f426a84c9281612ac84b818d1ece0f1c7b1824b04164da47464f639ec643161248fa69ec72f5c1248d0a878f06342e185c5078e3d8a851d0a3217b098456d80c7269e3bca85bc4d524ed428e8518724a16b135423b50ab8b865012851c26115b6031c9a78ef3213b09bc1d288030e9e1ca4839ce7508ed3ca6ae985d09e4b41cc83c851120e93c6e01d843f118223ec2b7856d033258f24f3cf25087e3c6c4f38f289447288c7d34c5b8cd245e2063cc5b0ffa48dc239800f0ce219dc0634a0d8bde45dc5064c5b8ce219dc62d82a504b611dc23984ab08e611dc3fe8e75281a427262dc6710cee4dfc62d82a4a13b26e48934e619cc2502a84bc2a5073a502a5d7c167175d2e3e549830b171d425669d96351a4528c633b82c704ba28c4373411784c22b6c12e82e704e20ad408b5081818a419e066802ca0af0d6ca135047866e3e8a779d3ad0c523bcca1f4d65a2723526b50813b027a045232ec26115b619c433b865c98b7098456d8c5a818f0eac1d08409018d197632e8da698b7316c6a44c2b9a4635941ed8c2aa073502c2385025a1c60d7cae246e79a823e1437350179116366a802c26f05492db65b68e469a530b343d086710cee0eac1d282a521e209dc1ad8d289ffb266471dc64323f20e92102c22d044e081234ace3b0d293fd6152839d2a253fae5e58aa5176a00ac5ec4fdf887e4bf481c4fc3854a0eaa1ddc22b07760db27d0d0c905e13e7e4cc91410a913e4e78a83d09f2340b48404f45a1923cc679590e09ad335a46184f1f9b4a05bc7c1813f06d91a567cc82ef04621a547954f19968a47dc6964ef3a7264d22763c405080e246a683d0ed1a0e1f5ca364e8f9d1e342e6858fea9d1f3f7c5c38feb1efa3fbc73bc8bd1232284273ac4c9290939ce1f38c8e9cc32b948fd49158d06245258dcb1b0fd103be07580ee9c33347c61483db1ac506f68f7938f037a597a376c7d90dd937e669c962e9bc32cb458c926715b917c63eb85f09bbf) (ReplayFast.packedGroup 6 0x19840018287053e03cc9a48a2b07a60b2c16382f1133a10141cc841d07d253e45498505162a460477791f7018e34d47bc856918423ea258ac505275a4d2457586591f82560c10f861b1dee2e1c45d88bd220624648dc874127e23e32549cf1915263f04ac1821f0c362c345dc8ef7170e22ec45e880f123246e42b48741227a3e32586c5230a423cd2549cd351a5a15ac549499d874a10249988b0d133a13fc0e280f8961b15245bc80f9179213246ce8fb89457466405793ad269203cc02f800301160a7c030846f011a0e942049331185a28ac4cec54d0992170c2e285a9133928ae9d693490a9a198499482f1214a0acc2da8af712360a246f049c78a922de466640f3815e4eb49a4805f0006022c042829f050e0184046800f01e6044457c93cb018a2ebc282853313fe0fcc4dc83a51dea0d347d489c7170d27fe042824b24f503ce02f8003053e023405780f305920b2cb5082f1018a07fc9af896913a604fc4e0919913cf2f244bac9e71f4d03ce4ba805f0006021414f806108de02bc9d6866113fe0b1c17883d3011a3ee4a508543040225bc01191e9127a4ea426485c501e61df407f802b080a488a4ffd1991f4e0e949988c2d1a0e09224bac05f0006022c042829f00c211bc0468975058e0bc44dc840508360fcc362896f0046132407949b9874a2f5c54893312d3525d602f8003053e0a1c03080af275a46641d29331185a1414683824903873a3c77c40a9880e0c9a030c05f011a017c001808b053e003c054846b0c9a1f7c3ec87e3015e37bca868061132a254c01191e509d6070a4a9c08b26be24d615a8bfa8387000c14f81c315ea4e2c98283a489ef316c51541c38ba2172411282270b76157c17784f517d1018605480af0c9a37bca86805f000611ac3ec867b00c219841b781c303b63ee4616893d22fa45142e885c90b52488c11c8599126a2c443fb8741115e375c9db95a31b9d02a602f808d0151031e8fb80c71a6a1d047dc40c7a0ee3d348468975209502a60548ce5015e031c00784f71de5031e02f800301520e7c14f828719ca018405793ad12a6031c4dc88030e9e4b3c26293a71ab6008c9a849b98e72018463a8a8510061d3c39484c51ab61e7ca148b7917923ea47da94671f21254e054805f19ca01844a98c75150a200c2d4896f0e9e008c26293e91ab5254e63a816c8f2b54740ff8c6e815302bca3180a919ca45f2054c0a900be000c14f828719ca02bc1b783a5137227fc2a685990a0a19843ca91811f723ea47da84390e8239dc7bc47958d5631745488bd70b5e45349b689870f2a15a44a990df112a56441878349141b055461449ff99ca02a44dc83a500be000c14f80af0c5227fa503c00f2d42031456549ffa6da236c4b79591004606144b48e132cde16a43eb93e9274526e602f800301160a7c05789b9179a2f244fcd4a11f7126e61d2800f1e3e05b435ac7d724b1075e8be83a481533394057917d00be000c14f808b214a0e942518629015106f658a8792817f0e94a49966e815f017c046800f017e1fe405786710cee19841b78e312526478432e846f1b4e1eb43d58799213e12f44fc87e720065afc9208a0702da088c11280030d6a0e746ec8ba924ba204459b81d715560b247fb8cb5037a2c347d341d782da3fdc0eb48119522437c2b38bc88d2b49541d240bf815e11bc264805f24825afc04689b90fce1f643f186710cee000c14f808b017e0b2466e80cf28a61a5405096070d364e3c67f8b1720d608941d2831d271902fe02f8003053e02bc23784c92d7e26e43ec87e30ce227fcb03869b017e1eb43d883ef074a17341118225271a454c92e8543162d02fe33889b9015e11bc264805f13fe1a6cb038003010a022c14f96bf011a003c3f387df0fb21f8c33b82cd017e44ec67f8b170b6641ac65e8225074a1ad49c68811141a59ea58bd57b185927fe001808b053e5afc046800f0cee3efc66b89ff058e1a524ffc0850116023400787df0fb20b3417582b526be27fc7f88cbc93ff132433b8fbf0fbe492c34b92410fb227fc2e687b70446089436d8f6f2ccd27fe3f186770f56171458b89ff0dcd1a5634a83a499af022c6be8cd717d30ad49af42ed8ce219dc3d082ec937302bc02f808d001e3534b5f87fd00060a7c4dc83a48f3f003ca2990a0815f017c05786710cee11ac0468e31001e2e0417984f78452388a057c05f00c219c433b846b011a003c3fe92411bb617242e887b10f3e08941138229000637ac14f808b1a8202bc27b82c917d235ea27bc2cd09ee35ee4ca8c2c811b023400144f78fc6070c15a84f729b93536338867707ea1e843d482ec8f4f0a7c00140af8f6211ac03086710cee1e9c057914f096d1e9e3cf87a7224e37acb0840af859a116c9948f85015e12dc07580ef064a4f52672c46b00bd331e3fe923a995b3fd43924ca9a8f65642503c7f9140e4782651cc1518522d7c61e90cf17e932861f08e7295272e64549830316f91aae5eb8c5d0de216ba0ebc16d03ae1aaa56cc54312d2140a4dcc6710cee102487881d915b112ae255940b1372468264fcf9924de2fea641cfc706724052631cdfd097e37c2626c0cb17fd015e5e48c5d00ae4cc46634c4798c6261c5a24c21887e311c7d54be985e22fec6c287e309ed2f968bf8ede979b3c6c5a24b638ace362a590c2290b99)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8c16582891a6a31742e3936d12360eea2e3c00f0992171c5f98bdc86470b34191936d07f512d65219682864725fc22286110c5e42ac2e3854721de43ec989850283db098456d86711bb61ff47c284c91635052e0e280bf001e015c308840b074a09bc1528ce312a619e4878818506da052c19181ed0a8d0fc63fe8f85197907161d581c500ae18442238041054a005400992f7017e0e94607835b04de0d841f8897f0cf24eb432781e30a02329c8fb8d2d1a6a157c5cb43f187f20fc49ea41c580ae18442238041054a4bdc05f8661074a43a41378277096a19e432982cd07a60fecb4191d7044616ec2e5862f099207146f044b5874a0d84874826115b6015c308800f0ce23e1425a87a90f62319458d44b58c22003c7c2867104c22b6c223801500264bdc16693d527b628c48e4822d0c5e12d43fe8b1a8c5f119c9984519a10e3d2c28c908a895b12b42b58b5d151a2d840158b648a5b367c2b58fea895b2af46188c57005631220dec30b185102fe05f872481d709c47e540bf837a0b1c25680570d92011c308844728e6003c33080bf0cf218a49d680eb054a11b48858679299e18ba075d4a704c22b6c14f83d3001e18bc0b281e703e61a5487183a5005a14b40758fb91f6a1d042f8cb2f05db36446e9802b1b6d02fe16382cb0ce21ea41fc929305da05a469487e3017d06f602b8611037a19e432985f108da0b3408296a08be3015c30881bd0cf2194c023844704160a9221cc91b087113de7e58284895b12b416380570d92011c308844728e6003c27b86790c524eb42f88ce3054a11b42348a85137117c6130829f15b617c41ce869521e618ba34ac16503ce07cc7a28ff48c5f05a41fd813d2cfd17c61d28efd04de351a27bc6710f520fe494982ed02d2524c0ed962b1f7d12b602b8611037a19e40078047088e194c1058ce30d9251cc25682a508da2a12256ca91074a2f5c77e969a8417098456d82cd2d4205943de41bd801e015c0238611088e19c494994730d920e9425681bd2482524a0dec4090be2003c1b681bd045608941188a0704161b12256c3a521d209dc2f886e68873418c811906912da41120dec6ed03790eee836874120e10cbe0a08a5a837b17c431786e6816338f42f78e4a815f3e64177822d0ee9018648d82b3130d017e30d80f880af02bc02b864d1bde017c02b8061015e06f202fc05f0162000a148cc9d192e325463b8c7f270a31b2058c05f06de01bc0578061011a015c058829f01160e7c1cc895300461f8c007937d254a1a6416c87d927164eb4b6084f7065218048cc934507a60b1c61685050b520a44175821f0cb210e4a8c8a8685d734d4697856917210a462cc814f05224ea41758dc91b9e375c6ab93851aed0bae91c8569160a090461c8d512b2635c2148cd0f1a6e34645c889bd181102c605780b100ae01840deca03099211ba058c057016202bc02f808d00c2000c14f808b037a254a05fc13b02ca02fa0dec0230d3219346f793ad0fbe1f643f1800f2a1a25a49be8dd90b9a48cc4e9822705de0b1c15981bd144502c605780570c9a37bca8680b083874ca427b40b180be000c14f80af00ae1934314806108de53ec05881c3052202344a985b528a5070e02b864d015e18a402f8003053e018423794fb01620b2c1648def0fbe1f8c1d2933103860a462648a028387022c046800f1e3e254c18f81852cde49c40de89748163198402f80af00c2015c32686291bde070c163829108de000c045829f275a1f8c046800f074a312cb37953715ee4d7c4a980b1095a280a148c3d308de12f4001808b053e1f8c046800f00de0dbca8e84c90d360bbc07480d104624df41d2966f24e22d0c3c981bd065e275a0e1c06108de017c05780570c9a18a416680030116021414f87e3011a003c26485c50d360ad4175869482930b1c1dd83fa81f3181c36040c795f2150a02bc05f018e02bc9d6806108de070c02b82c7029254541f683250006023414f839d05e20ca49cb80f923ee087c5868bc8829312f400193ad011a003c330829f073e0e7495782f1080e3bcc78a89c7038245049af814907a1015e02f8003015e018402f808d018e015c19281c3050e0a7c1ce8290864b4eb49cb854a85230a44a8a8739275a18a478a879522820cac194854916f20c949b380f9179218041648fa91e223ed477789ca8f2b5454144939701f10a4617882f50592081202bc05f0006070c02f80c7015e4eb4314808d001e018414f808b073e0e7402b854b27263b1c726405788de12f49d6808d05220b341789453019e311c195888b1236015c7d34291a75a1984148914106520acc4e3429185120a4462e90c485234ca443f828d923637820e1c05f018e02bc9d68629011a003c001839f073a43cc0e182c7051a08049ca428d92de0fec09e911707a2183c78a41c3815e4eb4063805f00060e74879839f010a0a7c046800f133a070c16682f1138207fc062935f02220594a1f89d313cd070e02f808d001e00fc0018085015e0184063829f073e4eb41ce90f3133a404c14387390592194c4ff8def1e2a0f342da8da527961e5416c8a93051a35ac0e1428d85220a342848c8310d92a4e6968a2b852214242909014933b0a1c04696a102da25bc1668505027a194c6f78f15079a246c0e140f381de12e2063c06108de02bc9d6805f011a) (ReplayFast.packedGroup 6 0x3efc870406180c20a6e8cc809c836b145c69640ff84c22b6c3de406192924eb403081b506820a6c20f824b0f120f6437b895b01fe0b2402180c503ca48ac73487b703c634843ea914527951ede12585cd0fb24e245d7948323b6274c84a40ff88160b3487582ab056a03fc9af46f7a09e1bdc83043d98f12102c125841f03fe16d47d283d905991e2620f8c5d1f491bde82d87891a6d0f664ad82ab05460b9c941429b836a25249d68061132251ec09f90f32876107c4f8829b05721f0c9af82aa85370b349b387bd0fba2fda108c6f71a6906d64a493ad0c52018419e8d35083e0d04125829b036a0b240668fa50f2a0f6410886e687b334d42da87b6836b3654125841f067a083410281b50b6a28942808fa5169a425214dc41f067a0a6a1a0c061083e217a19fcd371a3e0f6468c433d92ba0cf41a08f22867b0cfc19e8f3492bb3f3c7ee83431e4125269208060928f0e5cac58b8c84d3416c81a8f0d20c241441348095111700e4a46479380060a5225ac8db05550fc689883ce853731745a94061a3320184001806107e2027414a8397013a3e944ad8be319423f3a030c09d05360fc425a806086cb0d9c1b286398fae3d6225ad58b10be12d400ccf41003112d63558987213501861f88639010a02749d6862905460a143c98061096a336a3c9c32b0652514c6d1429b813a0fc43c996a100c204fc4b7824905363d3c64d486d88e611dc26484648f870acc4cd47938c720fc4b5088db00c302744c882cd1a6a3d3c0308b528c73027415544b59322222c95d43f18ffa465c04e86770ffa003c42f87c3096a0fc465e85b30bde1dc44c8915324e512d604e899113e219dc338800f02da3f3c31c8cd1096a0acc8e082cd04564bdc3f28b4d0f2512d643f84b510da35a243fcab515da30aa436c16d0de612d45d68f5c8f87027469a87c312b62d4a3e1cd35013a19dc5a9800f18ba1f0c83583f1044e1a5ca4847c38f2a1ede2b590948f2b2e3c5cc47938f260f8456a4775ad522f5a37bcb83072a2df2329d5051a4d18e65eb8bc912f63d6a2d7cd330b2f2bc41858d1e898b2e849988ba30ded114e04e805728e64d1221cc45f0ab50d7e6ea84bf1b710b763e18d8e851b315461441fb96622acc2cf8b2a83df2c842ef411d928e40542868f34817f0ca4204835d0bbd027614682c70296015c30884391006027454285cd272a11b46cb8223044e08a41fd8629275a3c5439294192cfe18e408e82a4813b052c21c828d00ae18a4262809d03f616d40f78c11278632b204ec14b00ae10e44bf86112d820be416e84c51006365ca0c828d058e0f4c39c80bf07f60eb42cb83a1050e0bcc23a829f1f5e0d7c04e84531f59165e9d68d970c9e070420386610b8a31ec8fb8de085f313246ad42dd898a10e402b862902960a344cd93c305ba07ec2da81ef18223fd216ec0570872052c262899b051a0bcc401874f0e2a365ca0c8afb152205e462e85af058e0dbc1fd885905ba388c23a822300de59fc1878357113a225c42988ad03424dac50642dd88720a3402b897f029613144cd82f310061d3c39490df0b7e4f0c5488c5d1292365ca0c8afb0c52166416382cb07a602fc33084bd08da17147fa81a305f201e432c8ca305ba2862262c14b1006015c21c8d972832193c9d686112d8216644bf828d058e0b2c05f800f0cc20dbc16c840b2456338c870919d0bbe098414f827101a208b414387150e5213143ca859707da16d42d694f909f647dc50e8d2c8b2f0f4c1fd967f061e45042cb86531bc21dd45d58d87185235146c685c12891194e7f588590ca6364c6dc802b1ba91e562cc83d30f2a0fb4a7c8de100f3435432c8ecb1f82014c77b8a87020201e4447479587a60fecb3f830f2282165c3768775175630a46a28d8b1b1a21647324775980e250c94a88b10ec2226c1aa8d528ddb2cc46c9830b1ba9194e55f8b0716a239945a542f388d2425a146c14b10060a3402b82f30c222a149ca8d972d8218a4392865328320b34022940728a613dc2e346e7a9aa43846af80ce85e70a340a587f91e2a1eda146c14b017e015c308866105e610e44bf96c10cf24eb432786531006506416692f7008a4db4a2980cf2786356c65b81c1051910e602b86110dda052a179c0570296184417987752d8219e4314864f0ca61b9c97b80450a0a14bc23393c3100616d4aa5940728a6498c27b94f908711dd630886ed801e19c494742f380ae052c05f800f0c221b9c97b82c9008a54349e182f30cf2200c2da941928a632dc7a28c5c8dcf015c0a5800f0c2254349e182f3276219e2360c30b1b5503b633c8629275a338c07686388d2b3b2c5b39583159e56122e3c46d054912d64ae830b152d07b62868525217107169d4893d244600ac3be414b87560e9420481ed02960a1c0e280bf00ae184433082a5008211b423480852662171c4bf96c10cf24eb4259864f0ca6351c9b684b506ba177c34a83fb075a3ebc1af809d1f5a1d04229cf791422245c891880f234e114c81b409da07a40ac83f809d21091a5616680cf28a6295419644b5801e47dc25a828c8b8f015c0f682a508da376c0e2435fa10640a481d809d20f90c8e191852f14810c8e2ad855d0fae556a0f6c26115b6052c0e280bf001e015c3088445074a09d41ad836104ee0d7c0f68679275a193c32985df096a)) (q (ReplayFast.packedGroup 6 0x40c200cc00f0032183c08c86710f321e8c186840b066e0f640ec84250e1e33dc0da89e7088e0ba402082a0836b003c19b801902320c340ec842508c6003c19b80190c1e046433887990f460c341ec954d03b2251c3d584250e1e1b6436d894f0cea4904373820b03691b9e7fb887f1f9d118e920816c884b19c44f78bfc83b3003c00c860f023219c43cc87a3061a07641ecceed201a118a0ecc00302320cdc18680190ce2183c00783d9084a076438786990db62b1488a82e923f6279c23946b9808605ba212c1190cea0cdcaa68817289d0f6618681190032183c007896f0dfe1cc4113906a866f046400c867500ae1e641868671213e1e8c3d5800f066e46641d2826f0b8e172219bc7990ce2427c33a80570f46183c19b81d921e233249ac89e707560ba45f88424866f1e64338909f074d0c3600c81190ce2183c0078337061a0f6232ec22b239117deae3844687b3003c00c8119066e0f642fb860f0ce21e8c3d582a312de1c3c36d8f59218517de00c8119066e0f643d187990b0b0aac151808523a20a121ecc119066e553433a899b285d0cde00c81190f4619c433a87ab0c1e1984007836f00ae449419b87031a06197497b8447041a004c0209445054a2ce4a408584866f046400c867500ae1e8c3d5860f06fe0cdc97b844726b2004c9ea91c90446173219bc119001e00644b785c71bb50c36806830c8417410c82783371e7d07be35c8a8482330f640f782ab01160a8c4bd89ef0816046400c860f275a5b04a1f820b1f8a17dc1138231059a2f742da86e68417183c9d6943f0bee082a4bdc119003250fc0f783d912f61b5c00c81190a762a14a31497b87b207bc08c80190c52518c2a5c2a313b608d21ecca03001e006430783d9023219e4076880328310f660f78119003225ec386854b13461b6c1ec899b294525ee00181ef023200644bd854113fe010ca3189a313363914503847292f707bc08c801928c6268c4bd4a038232518c00c49ff82324ed400c49ef84e60a8a4f3d2f70599272e5d58bbf138f0c2c54d497b80060a544bd49b9801e276c076497b8006266c0cd8b708daf11b415541ef8232006402b81ef287d1ade3a68261053e3cf423a82e9212d07be307853b0cf2518c3a5874d03dd046635b81190cde006400786d68fcb1d8c3b08d728daf2b8438646b78d6e006429d8ab68d6f006408c800f0cde13c457093490dae1b5430782a304c22b6c35b846f100e4bfc17f8e6089e3000c59d440f8c5a11ca107c607081d0466107866f0032183c08c84f110020bfc2a58aef2a121b5c8b684d310b60bcc329d2e92c2113c608c870d00310a6e14f96451d16117208cc00f09a604643448ddc8233003c10784d30032466408c853b2acd046630781192c0a3ff2107c66f0032183c007829b0e1a152c577820f0db6134c8cc911b23624ba442d83a10d1a08948fd836c8537003c8cc911b0d120eaa030c5bb2acd006614d80190cea01821ddc245248a0422088c4d30143446cb5184748033466400c800313ce006414d83ab01425a844bd40a180320a6c1cb83ab13ce26e426982e514ae3f3a00cc653137219cc14d800f022211144e5801905920eec06780a109e211b49b283cf1236446cb5b8fa689e3003c15282ab09a6559c88d90e90a5e3fca1ddcf77054a0aac87483a504ee09d42789008803327bc4e58653022211144dc866f0ce60a6c00789c72d5a201c8d89567223616a417f88a7044a14bcb5b945b0fca27fc2348019053e0e947d78a951236419483483bb20c6126c2a88de693ff26e4403800f0cde19cc32989c705fe5ab49b292ff08ea3984152497b92f627c619e8d3493df194c4e585b50419272e3298111137214f44e39566822326e4329800f138e11bc08889cb1372271c23b8085190211ba088c9e71372271c23b808b010a19cc0078cfd0222524c7f9911a93cf271c9b6865293972dec22f900889e303340629013005a13c451e46538ca60a6c1bf89b90ca60a6c26989cb010a0a7c8cc867310b619bc1d28ba11901272e4dc86730ca6134c42d89cb13af4a643478aa2939726e4339829b0ca6134c23b844700260a9497b9365074a43a480293d513de0f32329c9b92b4a0a6c4e583970006134c403925902da194c97b8b3a939726e4339800f05560a8c04289c710b613ce316900926ca5ab41308adb100e446c97f956724b258e4b5185bb09e63bf24e3c4d3137126f6a50909a93730a6c0304515a10e1454845429b801e267414d8754933b19cc33791ce8ebf19cc337900d0ebd26460ff8c8a9117222ca79497b84923d3a3c4c7890ab925d629d87ab287d25be37f87990f462fe2207c035081d1b3e28686ce8f3f501c3cf49698ffa32f2398d37f207d10e6398843892bb101493f495b8a7e57324a4d37f19c5220612f8acc8bef0974813444b801e496c536442f885e112a095c33b025510a621485f68f9f13fc52747c38b3e1f3a33fc7f916e919f633e867f121d1ef6a9982aa8f2b15ac3ca47b788e218b4152445da0720a92079c45d01e51e2611582311b411cbe04a93e71d820aba37bc16702ca00b2329c2e51556295c7a945599a6a5a5410886531726035c3f984bf11010cae2ac823682330a7c23b40f1823203c20a3c32b0652051c8e0433986723e8a28bcba30549107e1378cde87b317bc39795fa8683) (q (ReplayFast.packedGroup 6 0x19c433b87a901da265c00c805f01da1ea43d8807900c21b5c2e440618032017c3d487b100c21722079c1191c4d02fe008801d01e5018600c805f01da1e843d486770f6219c43d683f50cea01e416383d30cc2003c15191d11a82018491585cd044a089c87087e30f7a0712030c00f054612ac1308adb0992581c9fe91a10dba2e342a188111f49017e03c806100be052405f82ab011607bc3aa40bf80f201841cf800f0032017c0a481b5013a0b2ca1f80bf224a08a42038111255d06d630895291bba0bcc344885a8293018402f80790dae0e7c2e3826115b6134c05fc00f1de6027202fc07900c2006416380bf0c1e052402b93ad0c525b04155808b00be11bc0e38bd31b0a3cc411891931e722bba02fc149017e50fc282801900f2018402b82ab08d60a1c16383d30cc2017c0e3922b2b1648149e48de1070e06d20e3c07900c2052402b86290a95017e39c8fd11fa6017c7ec41b5976e2efc5d5802b153506766038b5c82bf1704340894c8293018440082ff001e02fc2698ddd114e1a2c36c8652817f018405f80570ea902fe0308085801e2672030c08500c2518a042c085017e3e94902885e817f021403080bf010a018400c82c707a619847ee81490d5648ac0af86ed0de217c20afc019058e48ac1e986611bc105260429204817f481405f41199cfa057a05fc9470eea3172042c06128c60184105806128c6006403c8061010a02fc15181190292098456d86d707a619846d2816d2a3a0fb40f981e721c6132491993ad0c5239a43ea947b0b2a476c4e9819d2b162bcc6d682ec833b0a1488a8c2c82930fcc0b64119803201e40308085017e0a8c13086d705960b1c33093ad0c524814264811903920fb48a285b503e6079c0b2816728f61f648728f3109ee44546a382691f72299c2ac411980c201e404280bf096a132404289790032018405f92050c5201e4151826107a6198408c81492b16251c7d28fdd0dda2bfc37882ec82930a1488a81c4817f0c3402b408580c201e400c83d30cc2021436b9463017e052426493ad033a0f040e38b7903ae09ac2d681b483af2c8c27d9115043e2e3455341c796822ee46ce838f1fb906d60ce8019078201e403082c707a619841fd85bb23ae06d42568b790a5a05748a086f52b161dd47ae41b596822ee46ce95451885067603080191a6a067484a8d23172a0e547d2419d8f2a29da0a4c085240902fe030801900f2021436b94630546153490284c90b6a170c1fd80bf0232052488a8b8d1f763f720a4c26115b60ef47cf958b06c6177c58d41199a6a217cb5c40bf80320f4c33081c4810b018403c801905960b1c00780570c2211b4233897f1b2e171c2f685f50c9a190c130809d15b60fcc1f483990836107405f85df0e6e02140a582d9268a16642dd85752942028476591f70cb20674080910f1e2d02866128d34810b098456d8445091a47a40e384f680c301e433984d30142216c03082a30556021400784f2814301e426993652d5a0184155800f0142046460295670a7e236ca3440a180f2006426993652d5a01843378673001e0284403811925fe46c46028585044a0fec19090c281434a6405096b7133220d2050d36529da202494c82250d1e485c2c2406180f219bc33984d300c20a7c0508ba103ad0286050867300f2018404284d31902216a030c07909a65ab4050870d0ce6003c152814910b618b480489d721d24434403925900c1052603c801909a60284386866f0ce60b1c00782a526ca5ab488d92ff0d1a0a6c8fd839906b611c47f984470f9e004c00a83fb0926078c27e40a180f219cc00c800f09a65ab40da83a501420a7c88d868b1f364db40a440a1836a0e9403c84d3001e0a9413a8277201253a405041b5836a00620a5c5f7046901e6001827f003207641fc807902960c943aa427f803201e40ec83f307f20e5c0a5946305423e920ecc27f03b201e40a5875508ee25d4542427f83b201e400c8295059609fc1cb82e51591076603c8019052a052c00782db07ea1eb433886770f52265c0ec42db85b612f403c8019052a052c1e98661240a1d5430789b918be2f8c642926719310b6e0a59463029601e414a827f03b30e5c0ec82a1ad72319a13fc079240907665a98c9a829719bc03c800f15c2052c00c80031676307455b414b89a601e400c8003052a19d41658661001e1d7c902839705ca201c2e48ad3151e2b445618ac70b324532088c53b1de608bc10340ed8cea03b203cc111003203b403c811103b21844b6086790c9e052ca0f8111041745f404e414b83b21844088867900f2006400183a70756052ca318452829710249d683e9083a518c05f85df06c22ce4636869523ed01e6088801900f203b61fa87ad013901e60ec8111061a04440ec8629275a365c4bf814b08ce184400c800305960b1c00788030416506468183e901da0ca413f8b3918da47dc32c8ecb00f22ddc0cc82da82970764088801902960a84186d12508a5052e1fa87ad02950a860ec8019074e18bc204811100060b2c6cb93ad04160fa420e9463017e177c1b08949167231b48fb95831d9622343a28b770e8204040cc8ef08417003c2c5809c8223082c400866f03b21844001800f09a64d94361916d0d12111c008917d022213148c3420b89a645f41d541d989e2015a0dac41b2361046626988070ce6) (ReplayFast.packedGroup 6 0xa949e2419d8f6a21640ce41978fb63492090ce45032e0484046801908161f9c3ed84050d7a03ca090c12115b6098415287e70fb6102c202899b00321af20cbc0b3032d25bea0b93d692cf1fdc94349618a6a573a4a3c05121621d044a3494f8d2a19a24a3d12d1249249e315935a924b0a4c508490d8f0a37521ecc1f9014a16049ff8781095217d41ec428b851645d2475c23f069d236620193ef12cd220eab78882914f1a0c17148918fe62a2a446c15507c20d2a2efc5ff1f0a177c3dc48818db6522224ac4950a5e111c0098015112121fe0ff8d4913d121ee6a490da90d75acc06745e7808a14dc0a084470bc6179c8e5933101fe501c14148459e1e393a2c4c53d02d908a611485888d13097434445fd848617f20dac01503691dbe3fe876e88a71a3c88d422f844608ba1a0d241134d09f6339845284b70a0c2f7825b0bc60d0413e444d908a38ea217c44d085d01561f38054881310248124869a6fe21aa42dc043159500a60148f1e9087425c1554407880e498a41ac2291ac920be12e93a4867f075c19f4811a1a2532a404c70320010b362d490ae85930b5c16482cc8edf1dbcb4b47e58e4e1d5a3e7c47919fd1ef620087ed0e361f4a3dac23b047a08fc54c47b1874a40141d542c9811a135416447ab80f20e82164c2c902491b0e3618c8f18e60f845f5467988a619e23d4ca3700311e8e0468bfe8f434a2c00c479981ca3f123cbccfd110104c6098886913251e563ca87f70fe237523cacd8f0fde364a3c9c2d725a20b423c0d3ff0b0217d4254850129a60512243d14b090d13069b6961b25c2111a24dc6a50936396449188e7098110de029941127b1019e403843680c7098456d940700c6019c4f64775818a33f2346c6930d19174661786c1156108a605981970fb608a42e685d103fe29e485b47679d5a0b0a18dc76706364c0a064cd9b06da0324a8b44ff823213fa2c5c0e50b151d7e122894288271f9420944b1896211ba371c1b90dc60f223accecd1fb23f44a208f7a86570cac3f4474580f20eaa39bc649226644a219ec0dd06791cc639895b717bd1cc60aa96168e5b4b544a746f98d961be2387c7f707fa0df438d93b3037d1b9e2648ddb07af173c61643d59c320f5c60f83d518110f5e1eb83e11a311b7e68a855a8133390404c93d88daf023400c46c9812a21ec417892527be02f41ef8d988d871b0c1f383e518d51b0e5ef83e317c10f0e1e18fa68d57025c46c8927256d1a5623984a508ed1a363b6928c842308445c18389070e2e22345cbb90d162f3c988468b9a6a0e5469146899f7e597233bc08d048d19d606684468ce317b42f292e514e114566c48d6f07aa34b2262c681098901b61d2806d0755018679280610a29188e31187b28cdf0a1c3c9465ba7ce249c6cc4659843203ec0ef46538ca601e43cb83aa8ca710249e183a48c9b496c00c45f1a2824e6c99c45cf8b9e17c2325d25b03b11916af195908c5353a4654418faa96063a307c1ff153d08ce2ad82330fd2160c4b046058e564c222fec307072210622fbc7f7121917c626484591d324b5c25c45cf899211643ec8f288b8f0fb492f40818102000a2c8c0030249162e00181288b1307fc6b24559aa3a46622a5d2412a4d14ce01f804708e500a600b802902dd14b623680568a4f14cc9e5450f8c8a1cb227ec64905610ae616896b305720fea27bc37b070e343a27ac7d919a513ce0a2965489e316a427390c10b9a1f74ac0435d8fd20d74a7c44cd853e4ca2246c48d1dc103be11680ee898b036478944ad8c6a3ed2246c1991e99117678a900080f3339c03c433787e60b5a03cc07917fd09d612785ce849b1fa41b0963880f30cdc126807904ea496c02b82a50d92117219bc24d00f209d402180cb227225e4a49814108ea4bbc15282cf0c5a0cdc1d290051dfa3ccc63c8f6088bb466424689fb0749093613a80cb1ac904f670b8d9080f309d40fe816d227233f46b28141027a04ec25683e9231a107412694c322c20e641528337236a467c03c853d08b912b60fe875902da44e409e82c5095912d68888fb6895b093c91a85cf0faa590a255c4f50b75123612780e7099911c66c48dbf060233aa13ac4d5024a032c13a4337a5de09348b08c1884eb4a2c26a8471054a09d467390e884eb0cdc4da84d525120a949779199091a401413a8f9d147a4bbc73792350faa0f3423b852f084a4bdc2f28f46891b02ec1d2433789aa4bbc162833707320fec1e887d524690cde26a833708e345845518474866f0cdc1fd44538c22015a212c52f088d0fc61808cf487b315344f68f810c950e3e3048603211909b630e826c866f3e4c1d243258c2a4782190c8eb1dc90c363b887fd0f690bfe7df907a815702ac613865b10850bce61e830117e90bb64da83f085cb35541bb8d7485b736cc6c380df1b7102b62c480ac8597015c16842a1944e3972117c22f045a34e4b2f429b8536406c304901c85371814301901e84ff1a7c3c040ef84620534077426b87720fea134c2bb059d08d600c86be843f006416b420bad420b5a0f4c1e9243507be0fe96a083b30064ace41d7936625ca0e3c241178907165078fa8836b008c0a4c4eb23c9046699885fc822309bc99440eda452254459240a981521b7a03cc9b70b210186293850f2111017e88982f48033003c00c805f0f5a)))) (q (q (ReplayFast.packedGroup 6 0x44c271808f07a6272c0de83fb02aa04ec09f830b1aaa35d40bc81a9062203f451c87c52c1504fe09081551a8a358c0bc8311155e03f46c88e291cfe1fe4644413b837a0674271808f07a6272c5968b1910de2bf458593072ce1044e04780e105660fb493480e90b2e336c40b408f9396038408981bd02aa023c09d82491ebe0f5209dcf232d42087a047c59705ca03843f1808f04de4c2c1b3950b0fba0acc0c2803f0679023e07086991396044c0de8155011e165c037824109c604ec6c38d450b8203642008179269606a40d58d6328b2363209dc4e31396044c0de8155011e038418583e11aaa0f3c74481792d4203f46d18d748227023c2cb82e501c24904376813b061604fc3f187df15ea35d40898d5506ee54d46e9411384de542c5fb87dd007e044a09fc9cb02760e1c92086ed011e09049de88b1109e0c2c102859701c24dfc6fd813f1e46056c10682fc827f03846fd924100de053c01f8baf03424bac225817502f20c0a09dc2052482165c4e582e501c21b8c01f889f1bf618140758baf027604fc22583c921224b8c6b183111a89227e17280e10fc61f7c57a8d630fba35149998a288fbb09bc98582b520151b8e102859713963c8c0ad82fd2c4603849bf8dfb0419181617280e110be18149e44205a4821bb43ca82e501c24dfc1f1833f1b1e0acc95183c9057a2bd4915930b0dc608148a087dd0eb61f7c6c384e31a8a0334178868123ca098444f8d8a811f2c6404783e307c22cc4417d2411565023e4e5886f0b2e01bc58c838704862cb43fb80e1082a22c4427882f156606840a7815b05fa4dfc106808f228921be17280e102f205ec57e841f165120be03781c9079e26ec57c817902f62bf477e8b28902f0064168478f9396055417280e124564c2c6c384e32c0635120decc3d037a2aca329c4450091083612585b523be4b14833820c8897217c22544e389c64f2427b89c68b2f0aac17244aba5ba2e42225c70d13790f1e011893485fb0bf46df43a7aa0234ca184c59706164b3217ec3c7164d03ae07590a485e730e42b48b5e85cb0b9421980e1240a205c12784d50b150b9617287390756000c07082f309aa4582179c2e50e720bcc219844b06122a6cb5f84ab26860bf2184c43305e6112c1728739074e0c2432996bf1ba9194e2198bbf05ca1ce43bf85691b8e06349a18251187a2c3c0798a211b9912ae59883091ba9112e699830915e10bce172873907562dc4172873918da5afc9a18c9d05e62f8a182d25b060910ce92d80e1100e0c1600c920685cb0b9464d8433165e0c241828dd324da3642219c2e51936496c6e98307226e3642172c2e519ce03842198c9d07e2112a042d1c30109112e07088172a2a4a945b88be318fe31b4902839b268a31dc2cc90ca8867038421988172a2a4a9425583091baa2efc61e8d751a660904aa88bbf02aa564caf0844b1aa912ae5988a9b15662c2c578938302aa5544ac995e115fa112e1878d1c886703841f8c01912610c063c786e901090b9617292bf05ca0c041f896bf102d0fc60709243055a000c07287f91ebe4634123850f07aa10cc1f88c9916e22f8c63f87f7047606a420a88ad11420edc1d8875b2a9631dc1888c6c87e30384001918d2d160fc4921443381c2000c8c6968b248632141f8c29507e21bec380882f07410fc614a918d0ff2194a172c0e10d1e0b94180cdd319360c1c1848d91231a2cba172c0e10d261a5c9bf923c82931a7422582e481c3038412891b102910bf655980f3161e54fc59542f381e62c3c17942e5873e4b4a0a4c0e102920bf4596886f19320c046ea8aeb2bba48148cc8dd307320fa41724303a5c63552180d6bf01c10bf607082fd06025afc67a430185fa052456e830918be038457583012676333a180d5dd240a33cc1cc8377197d0bf60a480e106060bf4564830107d20fd45858aeb166248141cf8399165e0ddc57e4301a3320382179d53f192d077e23c9224829344dc07040f3839205b409e94a101e504f60e4813d177218945c8413d82aa055c69640f38e1a3cd2070c99d027a11c4070899d146e03ca070c1df01c226741f88dd4827b25d44ce813d03be15ac0a441df933a03cc070928b1b2503864ce80f309aa26740798975027a023409280b3019603840a4824305e610cc1f2856b116a11c442e8e6f0b3216a40ef81ab1b9a0c046774149933a596a094c1b50956157a070c99d12e603cc944824f011a04a407091f528122eac5248975027a488c2b5923508e21f5c0a444cb9bd2132a4ced25b003225cc4ba8066933358846c84997835636324c9c7091d1925ee090948e92eb192c67380f292e7277465c4085a4b602124b7d64f196124561598b9c8bef347c6998d2b0bee2bc2447c28700062ce243bc27322612166a058efd23f51cc609f89e88c17182c43b888e8517014414543cf82aa1cc2138c2b321c20bbc13887df1b464ac41e748319062216468683e51a2d21661f383e11a9520c66098c0307c6306a40ac2b3193d1f9e18592ac8e5b167c3b081ab047e22d4457885d115624ec0ee81df249e15f48de813510610c361f7830c8807100c48a43c985660f24116872c8fb75acc66d82d68f6b518c04e4731870e3d4a35ec73117722d640ae8b6a881710b404b8814880b1b2c09a81978aa225ba090c12115b60984634819708da) (q (ReplayFast.packedGroup 6 0x11402b8ade8193085c0e180a1019203846b18b0b06164aac6ba421785ca457c07041c38142070c06482e501c209246bc8dd70566085c3769507043a09bc6ac421781c20acc0508d9305ca45cc130826f1ab237cc5e141c38242032405082e501c24dfc0e18217049235e4159821d0dda1a3c4008931125245cc3f4867310ed087607082b30142364c1b8823f24b649aca838dd50f2a2f0c3ef82612ce205540bc88b1109e226c4dd966900de0c3c1e881a329fa02ccb284217823e028417280e10ff24d4c10b821d05420fbc13842a18242038407283d51ac635d45d3823f06e259c40bc88b1109e226c4dd954700de1eac3a9421d8e021bec3cc421781c24d4c08f80a1011e085c10e8d63045f0c2c6ba421d85660fbc7af877129560f2c34b8693045e027433f4217814203849a989cb02aa2c2c58c83ef07c20a820e1c11f01420b940708d431ab20fbc9a9827102262bf2064c2c70386032408f8b9f0192047c05080e126a6044c57e8d451aaa1fdc0aa81df134a166466340c98142038442f821702aa03246a28d57074a1fd44d28599198e4aac04740c98142217c1d682e501c209bc95580c90c8a0b94070821d1ba60c2c8af8b2e843b05543fa8569134a371c2cc830b198e2ca2064c2e501c209bc0aa80a110be4dfc10e8b192a0e5a2c15682b50fc603241ed81a90762229444a8344843b0b9407081111b0e1704137815507b60eb407e817502f6362c39a95e4842f02845d580a1041a217c1ed81a905ca03849bf8b9f178209bcb3588ad11424aac4e595072d160ab415a87e30762032618780c9010e366a0e1c0a1069a0bfc1ba820d03860dc44e2420d847e2eaa0e1c0a106ea0cf418883db0352038416c8383041a2eac597871b29b259ac9d58217043a22d445682610f921da447188a126522cac1d88b25055a443c24f82f1097a070c775433da4b60cf2106c1a907b602841ba83830622038416c8389116a22b447188a107624cd41da82ad221e1f1c915835504c245cc17882ef038608b41e7830b04190f3e67f8dcc87130f6c0508375071259ac5e0438981422eaa1c1c3110142226444b88a3115a0ed43df841517550dd618883db035205540bc894b14720e0ca6c83571b221f04b0542ff8622028417280e105fe1fec04780e5067a05541ba83832cd20984a9a82f487070c441ed889911260d1219ec31107b606a40708bab177e08fc1b89671116222b444d88a107620ed415687c72a0e09841aa42ff82420c441a683db03520284070836f05fe2eac11f833d07061a3c5df89cb2ce21eac45687a71142567ca83438382420cf405080e1267e272c3d587a72d150cf605082e501c24dfc38086fb1f7e1e6499f89ca85ff04841b78311069a0f6c0d480a101c24dfc0aa817914720a8419e87a107061e7438086fb05fd0e0e070893104760dbc1c1838901fa1f1471c8e37082a1a9c6c74389963259c45964383824202343d5433d82da1c0c67e87f901c24dfc3d48a2703c24004b3085890d1a185494942a19e4605b438187a905410b1e1ed81a9075a02841fd8d93058e375c08f8d5906e20c445e1815502f23c8c51c93332c161e5492d8e8101fa2cc208fc2e501c20e74137872b118e19b408f808e858f364c11f83ad07f60f6c17280e10e721fd41c484151162226c1638d5904de2f0c07981550ad23c8c3148dca858f1ce41d6834d06220e0c25540a185ca03848af80a08293305461f8c1f06ee3102050c0e1254a0b948cc83f307ea052419e8af101424e041cf8227011e48b41638930814334dc68c8763181206a411e82e501c24c6c68780a11a6a1fb49368d33268a16a48be8d31099216f42628d2a867b0b94070931b254a46641f983f5029248141cf833d166235e46eb8d59155e310219ec2e501c24c6c19e8d57182a03cc587953f1aa50cf619e8d7719c230fa19ec377183e03cc587953f1ae505268cc83f501c20b94952931b09560e7c0a4808e84e303949bf8270823f03949bf930b04de047c15a968b0e2647b2102cb9106e22e7a0efc4f7279104ee04780e101ca19da047d205011e16ba089cd4506163552047c9cb01c2023c08987df0d3204ec271820505660fb40ce81bd02aa0cf41e78b191a8a361c2cb840102f2170406c806f03424d2c42581a3035623741e88d8d0ee645040ef43cf867a023c10283ed037a067409d84e302261f643f183d313960b94185967110de22c442789bb00de1d5c9658afe867b023c10283ef0f2a0fb40de813b09c6272c6c78d550b2e582c0bc806f091622c2102c13b02261f643f1808f07a6272c1028261067a363c6aa8df30eae374a19ec9cb067a09040708113040a0ba4130813b09c61a6404783d305b20c2c6a28d631b0e10040bc878f0622170406c81bd2cd2490444e88990dda238c11088a30ee606cc88795ac867b0814130813b02261f643f1808f07a61d5c57f413f927a0c2c9d4413b81c2044c3f182e526161f7404591ec82270b94070958b011e0f4c4e580e109c6044c09d92410dda0cf45968b1915fa2c2c121813f2ce10cf609d92410dda044c271808f07a6272c07082d9048206141858d451ac60c4410282612cd2227444c88e3114656b499a8303855a443c915820d8ee6361a102c2a305c906160708d8f1aaa35d49de813f862222c4456889b114259a498795ac8277) (ReplayFast.packedGroup 6 0x936090824c85db048432841e9824207a2172c12110b50b1e0908b1a857b04846fc42b582423222150c12117650a5e09084ba84fb0484522427182422cfa123c1210cad012e090804a847f048432a423782424bea117c1210eed08760908d12822b048408a42178242458a105c12120f5075e09090e2838704844d44065824201920dec1211bd506de0908b68830b04844ef4147824258fa0a2c12126e904fe0908144827704847ca411f82421b12089c1210fd103a6090823681cb4d342738c5881c3471c064c1212c0e1b72053c121063a008c63840a18242029c161408f828e47ba043cbab00ee3212042c12110f5019e120823b105d015e042805701420b94070811300ce36440478087163203944b58246810f021405080671b22023c68f811f1a8a038402b808701a2358c18880e9067e24c46c78bab06de044c6c980c92c7659a46c5826126520bd41788d8704620ab4ad688a911c652ec22484f88193021405080671b22347c08f8d4501c2015c04380d11ac60c440748d930ec60cfc4988d8f05b2227444c88e311463c2c18183b2810f028404280671b22023c07480e10c9a19e414b864f0191019e02b808700ce04ea043c0a1010a03a46c9805705ca038404385ed0bca17d415b89491f8a09bc1168d451a3e0ddc6b183ed05da09a2043c0a1010a03a46c9873900ae0b94070818500ce363c0438679163206dc6a280d1027d06de39c8113014202140748d9305ca0384088826f1b0e0bc45d58d1f0d02036415682b303ae358c2b48d8b2bfe0c3c8a995ad1c36557445440678e720b943268066827f04fc6b1418580ae038425e91bb046a0284042805701c212f48dd8b19020e03a41728d8f0cf20b742668ee6822703a40428057014203843478693027619e40c281131b210616050808501d2364c07080570fbe2bd46b187630d1e04ec1b787950d261a5c3ec867b26fe047c6a28bab1a3e0cfc9978d8b0f1a362437a815b131225dc6c6411381420214070805701d2364c3ef8af51ac6044c6a2813f86ee347a089c0e9010a028408980e105ca015c347813b0e72021c3ef8af51b1e1a4c34b87d904de272c19f85690642362c8a2862f0e1a185458f41138142021407082e500ae1a3c09d8739010e2c646c987df15ea358c3b18d8f0fb20f4c68f830906ee044c13780fd0baa272c0f185691b1a362c0d991452bfe3624187859b21ee0ed2042c085100e03841828085810a038417280a100ae04ec1d2826f01c203f404282e50142015c09d8087027e128c9af900481fb004c1e340d187da0acc167408782424dfc07282472376021c0db852d074a4a6c5808f82810b015c17280e1155a0344047836f010a015c05089cb0b5e4dac92086ec81a3023c1b7808505ca047c05080e124b64d4c105833f01a2090c20a89430f82356469b8d7902f20c44adc80fc81a32a6c3af8bc2811f015c17280e104e204ea042c12101420b94070937f010a034492d868f100224c4494935304162a6c3f4866117860cfc122808e81a3015c05082e501c22ab44e5408581a222c444a805705ca03840c281c3010a2ab405082fd0b5e0f8c0ad86f5037a0d22042c121038603a40709529010a24c20e1d39700ad06f602b80e1061e0c4411783ed0791061606880e9048622c442780fd82f2015c07093971b86114c02b80a101c21bb407282471a6e01bc0ad81a081d3490402b40d1823e015c5cf80d124823562068c1210efe047c05082e501c24dfc121821715fa044c3478801126224a410587e90cc20cfc047c75b0601015e10b80a1086606f4047877f00ae16ba047c121030a10cc05080e90542044c12485af011e0dbc0de89cb074a05540bc81c30faa1f7c06883fb1ac653e41888e8101f903463ef80a101c21dec934828d1b1a03442de9448830b10cc05080e9054206f411e82490b5e1e54376808f06de0b94070937f2ab20c2c457893b043a070c4e5875b0fbe1e440c282fd04fa1de413987091e2908760508433037a023c1b786ed2ab222bc49d82a1061603a408985af043a374c52683771b9a08fc6ba42a1814210cc15089ca847f1dec11f42a1814210cc0de808f06de1bb458c9559116222540748afd049216bc3ca8155074a070c78a86e900aa5304595877b161508be1178b0a84fb028421981bd01c20acc17887df038608fa074c0a10866023c17280e1073a1ed4137900504fa0bbc16880e919b509f615a82b319b63c12138c12126fe24a449888010d1e1d449ba89ef2011082e09089310ce64dfc494868f10021fa4159913104e645ca0e1c12101c24dfc0e1868f100224a43f441c380ae0f9c3bf80a1011e272c064815504e2070c1fd820b1e45070e3bf950d038509c609080a11396055402b877f011e03243ca811f07ce0384374907b00aa432417e816d0b423c8c1fd82b305a202cca2989592cbe475c6c6423f81c2015c3bf81c30142023c06482e5047e0e943f182b304de0c7caf68bfb288600f4152423f8142015c070877f0566023c064827105de03a411f927705a109c605080e105ca5594047423f814208740508f3502aa272a10ec77f259a1bc41d3830b165d070e050808f0192038415982e524d20bc4116826f07a20b44a2980a910060e92064c1210f6a09f404e96c120f5015e07081c3042e03241f78f5f057a368c34780cf011e))) (q (ReplayFast.packedGroup 6 0x6ec2e08509047e16a46d742ef8236396c0ea821b0b8a0b540e98e15037600e47168ea30a4610cc75342d58b0212a4177421b85aa075472d85c10b7e13246d784e3043636c216ac1d303c606ea0eac1d303760b540ea81e38a46146c71a41d59c2a0754abe912b117610ec0dd41d585aa074c0dd8e150b7a3aa471781e303aa169448488c111710b5611f85ab0b5216640e981bb1c2a0b54abe8057225622ec6b383030a463882181ce150376015c72d803902361ba43e887cb0b8213ec6d78dc30d5a133c6df42d5847e16a472d85c103c613246d7423f9cb617042de84c91b65078e0e981bb0a4638ba0e9ce5b0992046c0e9853f0b8216fc5e380e51b61074e0e98e5b0b8216f42648db303c617042de96571b65078e0b68a6f03c5074e11f81d30236095645f923302d908fe0e98e5b023614e411f821b8b8216f410a84a51b66039627887d701c908562ad86390ab9074e72d84c9029e074c08d853f04aa085411f866916e624e436a943512b60b5210ace5b047e3d5405685c50b86085425484a70605085608d80ad0cd23d541e886e90f96170410d82150f8a16b42d58daf186a35b46dc83df205d08fe2258e5a83a7396c08d881f28fa0cc40e992eb0026132405684930cd2179444092b283a7046c72d881f28fa0cc497580130db608fc8e5873503a6046c40f86db1cb651f4198823f2d3a472a11fd39b099208fa198c11b0b8216f42df853f0a724e6c77e84e4847f17042de85bf1dfa378a0e9c493117e08fa072c7d501c906ee70a84c303a60cc426685c10b7a173c0dd8db2899b38ac2e085bd0b9e30d46d981d51d3616a46d7815d09990cc6198844b8b8216fc2648db0837716b40dd824b040d074e2618331023611b423381d309da141429d8535089637fc7038e0d2b4e12ea225c44b088e13dead88ea28897046c30985bd0b7e38b471b8e351c66112c96f88cd0d8e23ec484856d0b4e1ce4a3844ed88da435470e84ed0236084c00a801108ce399c72a84470d9e112c02981990a3e397c4688e631e06247c41485c30b0618bc03d82870526085c71f44f38a3e111a276c46d1c05074e70a846708da13b470e8e0303a6046c2cc95b109e63a8c53a8e9289e756c422588cb11ae55f427944ed9c2a38740ea8e6289cb13246f1433189863a5c08184e509da385475881d5023617042de84f70662311227bce151d62075408d85bd0b7e173c1988c5289db046c29d81032aee00540208e0b2b623abc78192b915811396081811b09ca3ac42768e0b2b623abc9208ac089db161c08d44e58b32533a266c5c11a5513168928e9489873944892811a897750042258e1089471b4c09c84e48917181c21f44338c0e3444abc43058946482a08dc4c51c2a10cc182811b0a4a387208dc11b0915127e2338e2c8237046c72d84670866130c72a448b860a396c08d8e3708ce3a9c223846d1c21111e2df81992b1a112a182c3050236396c23684470866122c26b850b0975122e08d848188ce396a223ce5b023611b4223880f08ce12042768e108903046c72d8447101e119c2258ea728023952223ce5f122e396c08d846d0866119c2408e5b0236011429b84470c02119c2198e671caa1d044928e411c7e0a1c2f344819c22381c261851d167a383a08dce510866148408d8e63091639ac219860d0b462424b00430589aa396a08dc11b1ca108a66ff8e2f0902112a08dc11b099a396c1148305061300d401d8dfe860b10cc290849f29c2230447d84f71bfe10cc290803b093e384208dce5b099a00f408d81ff060a05a208dc11b0866148472d846b1c5a130c71b411b8866148472d84cd0236003c01e848b029e00ec6f6849f1d763adc27d8eab06121e7a27dc47f11a61102266ce15098b396c262848b1cd5131621985c10b7e1314233846d09f612ec26687410ada23d447c880f2256241ca0084830b461442266c5c10b7e3a9c708805308a22334465890911ae120c2d184cc897717042df8513119a146425d8ea68a3316fc3a094010ada56ac75145138b7e206447d95cb0ada1d0475b44fb8a16397c2e0851d0a26133427d848311ae23e2289c5c11c0e38447079401092a232ca3b8e0889f7147429286090b8216fc01884cd0906380447988d50dde44642b8807108a238b402384fa8a233a7c24a8ea489f714142e08483225620aca4a920e899b398c24a8e56898b10cc2628e9d099a4a0426484e2898b10cc7288039098913de2df8e3729365662279ce571cc6125472f44e38b8216f42df8db11b66139c6d744cd886600e46f68eb7098b148424f44bb88a2014c708449f8b7e127a245c05709160062251d1352801127e52c94e08917135473c444b8b8216fcaaf443380ae39ea20ac88312a10f3e1e785e087b30c543ae932c879f1a0c88c891927ae18ec8b28cfa83db07b479143c9864e3a4419443c7a96a13ea1d8c1bf2c1a52ea1d6c2451ee90e9e11e87c2871311240ba84f88707437423943758dd2478a1b8cb3706bb04f461b42599ef23ec477a8fad1f460964764433d8a320cf47a485111e690d560d483b4867b1464289852b21110cae5598c35097e30f2090c12110fd0c7e0908780863b04842ef430982420f62182c1211a910c0e090832a86030484a6d42ff82421d1217ec1210c1d0bd609086de80f3048403c42f182420d72177c12109e5) (q (ReplayFast.packedGroup 6 0x48dc12783af9cde47d409295f90fae0e0e0948f9c829330241c18be3240a46641cc83e902910e0e61f8569154230e42e78c3486e746641e995dd17c60fa46048c1f268a1d8c2cc838323561ba437a89bf186e30542d4837318764e14b138c388707255c41f95dd17c645f425e956119ce30d455980d910822d7a1bac7150d5e1d24330837486e3110c538436387de25a2149cc350fee519498f877329763dac30193fb252239020cbc61b032d096e149894680bb096c447404ba80e0174025432d92721b64abd42f188e6184c1c140cd8fea0eb202dc4af0a3e3d0a024c0cd0091012e02d804a85531c0437d8fbf2309097e59185b082e71b04554416382aa0f847914115a1d23f0a053c7fd1a35007605387ad055200743d287af2475029e36d83ef065a005410986db07de0cb401187af02e60ca48a9947d07ea0fe43d287ad0f3a097c0b1954b01820bc43388363022a1dfc3c993291982029a0b1c6db07de0cb401191530f5e05cca3e83f929ea015c0b141158db60cb40a19537075e0454046847685530fbca3e899e83b70a3c3ac41639fee0dc2053c05707b2217c79f90511e1a417c82a816302aa1aaa00ec7af0f4a319436d83ef0652454c77e832d003a029c060873308ca0d8c30987a50f3a552c12f91a105e20f44a3e87af12920d8c8a983f50b9211b4154839713360f7a053c6db07de0cb400a82130f5e1e942e487af075e184c36d83ef065a0f4412f90030e063efc3d280a704720ca48a98efd003a050ca3e83d324820c3c374846d268a100c1b783ab03b6488c1758411116222541a344038fc60dac5a781db03360f621efcedb20b23cfc367905287b3217c5af8a651e7d0f4636d86130f4a097c82043af87de0eba1e0cfa9006a12d21d7c6db248259da198c2d913ea3efa002c00507b10c7e0028402861300143de4305800a2362181c0050e1d071e00281c684ff001413f42ef800a24aa172c00514310b56002932a84ab0014897423f800a57aa114c0051e250886002894c843700149dd41e3800a244a0eac00510c1074e0028862837b001443341bb800a08820c5c005103504860028864823700143e94103800a257a071c005122103063d2879d0225028e9108fa880bf3e9c8238f1c807706f423940278ff2188a006d1fb00bd00268fb835b07810016733800d001200140cc8e02800b00240028523007616fca35848a800b002400281bb0236009c74a8ea1008a11b41098e070a6a13da013c4811ca100260028009004e040c24f8e2a804f002401381bb03e2046c89280c0804f00240dd8775004e06ec08d80a301824fdc23385ca81833a5c41a81ba8147009c0dd811b03fa07fc4da82e504a9009e00284c50235002600281bb0236002436c8121008614e48e580c1004e051c05185551d2607f490740278376010c08d85390db2472c013800f028250ac01640a38376046c29c86d92396010c00285c1014a028c97581470aaa3a1473883af1d3d0306125920e804f0504021920f004e07940f880c101c6062c07441218206135408180090236074c6ff80191c72078c2cc853103aa04820f1c103099200240f184e283ab24fc469847e83a70014716846b020500260028009020638b423580091c6e00246ff83091c6614240e981d5033e38a20eac11b0b7a16fc4b188bb220623b426f84a3025a3894b2f834d06b60b52042c1ff0109074e2df850903a615ba004c0091ccd074e2de85bf11ea23ec47688c109ba175c21f40098012003672d800508d63952004ce030c0e00d4004843f117623b40dd811b0b7a16fc72d8e5f09be128c0968e490d7251f4198965e801306ec08d8509045100160028e5f043612ec40788bb001206ec08d800d1d66382c0ea89630206146c0a089e91d6100360ea81d305de08fc10d80091c6e181c006423f8436002418484bb101e22ec11f860703c610fa11fc21b047d0bbe10d8009061212ec40788bb02361414298843f0c0e08fe71b8e1109e63ae20e9c11b03a606ea10dc0050436397a114c51b27ca3ad210dc1d50236086c29c8e1c843707540dd803d279638720eac0090a460c1473341d380864f32004c0091ca104860dd8e2f063e38d2006c1bb063e2cf411440098376011408d8005001211b45048eae8013046c30980050376449486e85050a6a38cc2238e0c800b00140dd811b00121414283850d03aa086c25181d3224a048474d4009800a00244779119001a00244779119047e11b425d423f801223bc88c94011d65086e4779119000a046c892800da8023a72004c0050b8216f42df95790946137c26e800d025a176c363845711a2233400488fb023616fc2b6821b047e38ac0818e251c6e11b43a38dff1c52597c71e834d05ab391c70f423f8236150474b8e83103e0cc4a3e421b83761ae40eac1bb023652a471540058b8216f42df850903aa137c26e8005043507562e085bf11de206488c88c1089e11442e994ac83a706ec08d8e870e623ac20ddc1d3047e0bbc70a81bb007217042de85bf0a12075426f84dd043700342eb885508a107560dd823f05de074c2848e15007217042df88ef103244644609457089d074e11f82ef0236396c0ea821b0b8a0b540e981bb1c66148c1828eb6847f046c72d81d50436171416a81d30b821294235823f1c6638340cc8bb6847f396c0ea84a50436) (ReplayFast.packedGroup 6 0x8640fd934115e10ae6053824900ce1ba407285cf0032217c12982c105ea53a49988efd0e16118426b84eb0bd6321c16d83af057e194c15c802c84a7015c5d58bc304a62ef2160c79500ae153c282815505ee347c0a88d3681bf2eac5e180df17790afe02b80b31f660a347b581fa814f173c920906b0b66376cb0c928b044a2adc25e91dd05820afc05387030606019c189832300de11ca191c85f00ae17dc0aa8bab17822a6c53f8bb68627015c160830320d608948ee82bf00324a2c0078bfd0c82376c3bf846b07823b22181d06b044a477416082bf1bb616cc233853504290b0602b961905820c0c381885f06a10c0e835822523ba4a2c00785b30ffa00649538a70858341ac11291dd2516003c6ed85b30ffa006477e862f0a72185453840a7a0d608948ee928b001e58646ed877f00320afc381870717fa3e1432080a7003a015c16042f5971a0e9411a42c18032217c11a83a507561cd4317966f07823b1215fd28b001e16cc3fe801906e255fa0a8c39511d622bc49d88b5115621743fa87390476153c28283e5062606ac2cf8ab9149a07749288caf267a0c0c26b86e90dd6053c0a884790166151c2a484e10b8623c446b8483246e22b445088b5001e119c22184450aba0bd43c48a5b02ea0ab416082bf28264a7c667431387ca0e5447588b3125e22d4471883f0fea08ec072854f1b9a173c6d98681062612f426a8b090d662cac3188f6b23061dcca5d80b527ae4484242431381ca173c6d98dcd072a23ac45a88e3107e08ec1898b2b13aa460ca5d806f08920c56191847286270394534877f03920eba181c5050a9e45f46ed879501ca0bdc375839511d622bc49d88b51156217445683fd157207749288caf0ec24cf40a884e111e2235c24181930e7a1ac424e80e285ef07246c88dd7276e4ab445a88af10ba22ac49d8dcf004a167c0ee8ab9149a1d840a886cb228e298a072c5a901c90bce5cc85691a7d0a763fa87f11bf90a4e1ad8a3c851734ec2b28d3e824b42b41d540c38b6605b200cc01924b6023491b928b09aa093c3eb87d908ea11dc737861112fe365c65d85ed0bf2023409291f5008a030c232842523c90a0e9a283a4819f011406780192d65018e0318e4a807b00f416b427184e20a0a131c101051503f607e85d4846b015c79f41d98ae62f9a01cc26312a21f341ac4035807200d475e41d38d9a0cec5994159a4b60fc20a4c077047622c445a884f107e06ecb268a3a817b4bb40e9409ba4b608d2033c06705e62d7c05e926d187a026c559806704a21ce40b58148817b02f404d81d8817b015c614809b180e019c3fa8b5f072a1064459892f116a238c55985cf186a03642a789cd13a230f419581590d024c7c929946529760eb432386310c6611249ec80972662232c88c8c1511ae17843b2830281372d7c92d8c3d00ce1ce491b928b1016310405e8c2880cf192c61f8b5f00ae30f40338c2907fa1fdc121809b050e0e442fe88b1116a22b44278875107e22ac6738ab300ee056426485cf21a630e42cc817b0342159c61b85b30b52310400c8c3b0ec20a4c14e8bf501ae4d5c0018ee30776062c01b81b310650a7640980f108f209842bd829d0aa61a84071429380ee29ac482821917ea4b642bf4159956630f43fb8057186a0cac544409b987e339c5f18c3d187e019c61487f716be27344e8805715660bdc1b7839d14f6305445888b5116605e444d88e3125e026c992835706a630e4310871f0b9e30d419594650ee652ec98f8a890c8e21c430183ce813730fc5af8c3d00ce30a402b82f706de29ec45a88e31162213c5f1839d182a05e46048ab304860ff44e689d106220c4c60f8159052630dc5168567034230e403985cf186a0364a328773297606ec04d843685271dc4381836282b330fc61e806715663104124815916be019c614824300ae00ac61a85cf21a630e42cc8567252e30dc2d48c3a82b32f8c61f82f7187a019c1248c41073a30546048311183e0c541878b5f1852015c1b78a7b116624bc45a88e31162213c0bc88ad1566090c1fe89cf0cca198c0ac81a100de01cc1c4826106e60a4c26485cf08ea11dc61c845b0ace30dc221899285272acc61e805705250e2661f8b5f00ce30a402b8a7b1162226c0bc89cd13a24e1c1ac8c390e42173c98693b882b330241888c1f062a0c4c61f8b5f00ce30a402b8a7b1162226c0bc89cd13a206640ac8a2d186e0e249c383590ada1c8447b85e08713274402b826107122fd41598fa087131fdc06b935704ca132c1dd4373ad060aec0d1822d031628d41b942f7987e30f45598b5f00ce30a412183fd1006273c02b8ae30eaa5a644ed95350e4e30e49b88c1506f629ec45888ad11364c949c3830f04c2159c61b8709181258ec60f96830576068c11682f703160dce06b8bf480cf0944033938117c5019e5af825106e631048358c37145a302402b838b07a230e48be84bd19ce2acc03380772ac230d48c1883b106e213c46e8a3b071252ea1e8cb5f04a20dcc620906b0ace30da05ecc3f072a1fbc3bf83d1017a15a461c40bd8486015c58888b511c620fc34e89cf0a9e173c61a83af15660caca5d80d90ee60434544809700e64f6441680bc875f023491b824f09aa0eba1e8c24300ae0e5458888b3125e1dfc4e785691872173c61a868128ca441c55984bd011a))))) (q (q (q (ReplayFast.packedGroup 6 0x2748f1876f0f661eec1868bbd0eb62e9c0d583b706aa0ab418781ef06da089483541ef801207bc16841f3811e12f43258bc125ce2c0c6ed85cf177215945dd408fa482339c0f98ba7011e0064186408f80ce4e0c54d81f3174e1c0c5c8816d027a07ec79183e117564a945c280d703e62e9c5c880670e0605b409e8f2307c22eac9528b8516922dc438086fb0c962efc4d6801918162ef40d5919b07362e7c0478305048e05d40c18c33177507ee0f983ef174d07ce3fc801903e607ec2d98a270f6507ee00c81f30ede2ef40338ce727062e445dc806700ae18944c793af02da3cd45cf8335137e26845d541f399ce2a6c03381a90ff2192c5df80570e062e445dc816d027a0f6c79187af268a434c2e68bab176e088c3fb903311fe22d42ce88e3177a1f3c3b941e782da0caa028c68301ae1fd43a38631037e489c1d688ad0062459c4a88051223e4d1a0a8c05702a23eba076c05701d9077e02b8fa502a245f40ca885e82a311b40ca805702a244945a982ab052a326a0a8c46d02a106560ef846d0329077e3aa81950b0e2a120cfc13d046906563aa912502a3015c0cd82ab0cde2dc2061d34507550186046879e8077015c82e402f8a4608d200bd3c903be0812008c043059200bc00883f300ae00fc155850f1f49004600c836f00860b2401781f30402079c1f99241002e004c00886f7007e011c1e9805700762e2c03090af0e19018602380572132010c00b801300221bdc01f81c9230236245dc8b2707fa090c2088fa91d923bd407b88b51116065404981ba80770b4415683ed07e649041e985c70752394c2fa91050b2a01846c48d6f177236f4121843d082100be01f804708ee010c0a8816d003214fc1648057007e00bc01d80c3033e431c1dc826b056a4cca061c03b005e011c021815102da006403382d10a7e1664164803f002e030c12c92af03f6484c44742598576200c19240c387360e74392403b81860542017c15102da16cc02b804302a205b400c84d50a7e0b2401f8011005e09ac2e284c9033e0d8c90a83aa805f015c023816d02a214fc8c0850500860b2401f802f00220fa4902841d0b5200ec436854f1f723ed43a095db1f5100ee8cf803a82a314cc01f804708ee05b4021801902a20054a2182d100ae00fc12c8fa5055648142874259a806015c023803f1f6614e42828043005e005c008838910da18b412c438988be3bf49a282ed07490dce9ab8cb282a3054402182d1059200fc023876f268a0fec4a7924c82a305b40238151007e004456c85ef10d905460b68043008e005422c854309ce13a400c82d1284651bc0a880a700ae011c01f819f0c960dbc03384592302010c77a8ec91f523ecc7d6859f012e4d145e18db91baa37946c98371832a44220cfc3711f4a3b240cf8b9082a305b4053816d008e150c273854f00ae4604282802f0c96019c5de8dd11f52576c9a281511b190d8e168836307f50dc67d28a671f710d8e55d83bf1ece03a21acc39713b20de2164c2c9043d0ad64028d5d1a3a552c1de82b486a73bd47d68fa9138646a21a8c2bb079500d601a8ed100623bea1a0d24122090cee36c91b2865704f4791432380ae3b6a190c24506160bda064c0c90a010c56acb813e862714141098a0a8607490403342f78fe237144f542f38fb25a0216dc0091ef10b0693b816526bd07b636b81ed011a11b49b687da857f015c83641ed83da520c0f6846d011a0b5c08280ce83db07b40208213044107b60f6816d03da11b40208f2324020c8435f8f7083db07b42368c7483db11a42368041003245f41d283210d7e1e9c99882bf05823c8c7b892410e1a07b414442c182da1ad401442bf85e634d20f6d2eb09fe07b44e48bb884433d3c3aa89f0842b2db44b140618a0a308c8ed8060836b2eb4791415f8e1a53c479a41239f3a048a024c15f009242bc0da8e228093057c10a846b0442057c10a846b057e14fc02442bf9dfa4d141d28efd268a2e3415cc0571f4908ae5d58bbf15363dac5db42218a72012210ac5cb0a7e45f49b682b8836b14fc235804882bf0afc49c80a7042a06d42ad87150a7e16d42cc822b26621ba48d880e50b9e006403382b927061f6c1e983e90956057c0aa82c105b61a0411087f30fde375a16dcdd31baa2c3c6e642c19b6e36cc5878db8844308846e88d591af2566c6eb42219dfe08846b9415f9a6e34cc6958d190fde057a15fc2bf0456003c99891b10b9e14e42988557268a172c85784bd05ea57bc03783231022019a15fc55d0ac214c4211422b89aa023418a41b58a7611ca024c049268a14c421c8efd101645140339137001e166412880a7036a1bf49c09193108a1c24315822b2d06223c0fdcc6d16e231fc64e90cb18ed06d602b919907d248642554049814e07ec12585b5228a0d043eb81b5057e2b0423984612102012487d42bf8b6a4db410a84670a8907ee15c8ab703f50ae615c836f2d3e217a15cc53108723bf42cc80a70492019c37480e504a60ae415f815505ea339c38286fd2326211400785ff04565a0a15fc0571a3e34dc93e8d3085730924033805707f63c8c0aa8d1f082634da0fdc0a70f2a092403386e900ae03942e782b919ce2a148578729097a08942b0855f0892135cb4f836f04a6321c16d81fb116a259c6c98d8d00aa347a0fdc68100ce217447184a12976) (ReplayFast.packedGroup 6 0xae61ae816d1d89016e257805b20e90ad65a38ee082e717440b985dc853b023417f41f1893234f4a3a41e5824e21b2082c39d13b5032618a80c8817b06a405e40c596b633aa061c0e5192901763f3955724a1010e143805c805307c40f281050186032c014829f0086303c137814709921022021c1ff272a0a741d24029853a07fc0f885cd0fae4e5406280cb0186010c1d2802905820a9214ec1ff2689030e14e81ff01850a760ff9394852b4d1453e427fabfe0e9212fc023065d097625e809a83fb0b3c0fe82d084b30ce47d342538ef2197a012c3e7004908ae298825e843f1de41a840818fee0a72025c0810095083611d820c840b184c4b041fb8fee17f20fac2570e6d04c6049813080ab072402a41ef808a13020f3c42b086d067e303944a831f063c0894161a3b20af20a9c23d0cb103c612e82ec81bf4d8c87c80f081ab13249b640d38992376a045c97900221e5a003d2750216086406a80d3000e0edc9c882af062e0692015c02b06de4814015836f011602fe4ed8016811f459c21a408b90be00aa028c6e90fde023a015c05700a22f0c0f7806701162eac95688b1112a0f945c8802b177204f403ac6f5069500ae0f78051011602fc1fd8b9100ae2f0c0338bab255a22d4471883f07ca01d4673938315361ce43258bbf0fde037c5db8b0304562a2406c802b28ca52ec3b980b70cca11248e2847919aa0a1c0ca87250dd214ec9268252817f2e440288bc303de019c0458bab07ca060405f80df80ae01445e181ef00ce022c5d592ad116a22ac42e83e500ea339c9c18a9b135612642e790d3177616640a980df0b522ef465781ab249e058405b80d5081506060f3806682c34ab445a88ab195e06ac92786b1016e060420540df8b3207bc03380511786022c5d583e500ea339c9c180571efe4a5c37a8bbd0b522ee205fc051178607bc033808b17560f9403a8ce70c9608ac059821e8117466403a8ce70c9601445e18bbf03de019c5c8934504a24e0c3f783e9174e0f745dc85a9177a456c5cf938517760124b13407583de019c02880750a0a03ca03acbc103de019c0288bc30c962efc4d68057177201d48be8bab255a22d445581f5033e2edc2e780df0b92172c3ea87d90446089c05f84b7097211e422d9251177a164c244848709de110c4d881610c6a11dc0458b7082c3015c0288bc317564ab45e08bbb0e3222c44a092a105d5037e0f78067177201d48be81f5033e2edc2e78bbb1536015c0288bc317564ab445a88ab10ba0f9410685990b522ef406f8253195e06ac927929703ba136c37880b7090621240b041f583de019c0288bc3177245f45d583e500ae4ab407a8e6f0e5a16a45de419f893208345d580511786192c5df89ab135e015c54d8b0303e901d60f7806700a22f0c3258bbf135626bc02b84bd09aa132454d9383176e1a0406c81f517564d142cc85a9177a1d840d588df08fa11ec0cf8b710ac648c403a8933125a24bc45588e312760c242be84a1200e2e7c224933117761364217419f84a248148cc83e9033d07d606c86810fde0ff49568a8928ca305c1c983ad116a22b431986310cc602dc47184a128622084411890f0bf61c5c07141ef8c962efc0f98b7126862eac0f78bb926da4e5c26a84c917820e5c54d8f6d176d07be282864b177e07d40fd81ef0d022edc26485cf17a907ee28281f3097a31d40fd80cb0b2107ee32583d7160507d69a181f30a1d07be028864b177e07d42829343175607cc5b8805703f6080454d824507262f040f78b908403339c38641fba6862eac0f981fb048a2a6c26a8ce70756429a0fdd34317560ff40f98b710c962efc0288bc30fde015c1c98b11178222dc401874f12ee1c545de8761020507d69a18bab07fa07cc3258bbf00a22f0c3f780570dd21bbc5e0880319ce31d454d84bd099209145db868103ea06fc4b28b09115a023e047827e83eb0dbc1ac41f383e64d0c5d541f383e62a6c0468c4c83e70a1c12281c90c962efc0288bc30fde015c5c883e3206622d441f88e303e64db425e84c9176e52ec3b980d9217d07ce0288bc3172209140f78bc10de2103442f80570c962efc3f783e3206622bc49d8bb90e1a15942cd906117762ef41d285ad2662586c233909883df01445e183e300ae200c9cb939512ee2ee42cc8bbd0dea0bda0cfc05127020e64255408f8e2a1d3a028d6bf00a2023c1cb83ab248202743258bbf16e22f0431a8bab0ffa48dc6ed8a9b099207d204ec06702da067a028c08f2d7e217c15c928b011e5afc1d28a9b011e2f04b5f8bab0c962efc1b780572482019c4b388ad22ce22c444a8b9107c202740288bb9027a1bcc2b2834917760c3caff9591262a2e1204ed24100ce5afc5d58b9107c22a6c3d0864b177e0dbc02b8967115a302c5de89a1177216cc04e86ff0e0e2284b5f924100ce08343fe8bab07fa26b49618c0b0f724b0418e8bbd174e09dc0d5926122920ab418787e106da2e140ba80d70315014604e87070dfe023cb5f864b0b660e941a6924100ce2eac5c88a9b178207cc5df836f00ae259c459892f116225043fe82870fee1e740f780c10e6a0dd41b080510b9a2e143738227001a21a20f7ca9b2d7e2eac3258bbf135a015c33d8ff121fa01445c2409da482019cb5f8bab0c9616cc5c883e1011e0e945df836f00ae259c45688a10ffa)) (q (ReplayFast.packedGroup 6 0x1ac578414380d62d5a093c06b1659048e0358b1881eb01ac59840cb80d62caa046c2a5024e46dc1fd400f801e01ae26a92e709aa45f426a8e6f19ce01ac04684d5053a05c4386406b962601aa044c31d000d01ae044824f09aa162c03581ec8113339c0a180892bd2326c05dc56b0055022604495e909aa02ec98b8381246e1f5caf3812281131e8c06593170286496c04682a71932022426a8007016609d407a8e6f0b52076c5b7853d0335050e046828e8247023426a836706d606240a18122865b0ffc19642d3a6ee165215fc0571db90a661c8920284431684ad041a3829e06440d141ed811a135423a410782f21c7c07186d106ad022626a8bb0810b3ed47bc8fb71f52018e352911c808f011c00c8fec808f4b2415f8603008e119c7f080631fd2021416990dc810b3fa415f86030cc207b47678085224a14dc7f78d0b0f763f9c3c281d90aa20a1c59a862b1b9502160f68ecf1e4602147f785350d9e3f9a042c2bf03da3b3c79180330332505414c8fa680c70afc30d81ed1d9e4fdc7f780630a0a14f42978f23080a3f9a031d3f71a163fbc26a82bf03da3b3c86e85e3010a3c8c11080330332096c42391c51efa3ef41438062808f26d47f2810727ee0cbc29e8089008d0cbe68582bf03da3b3c79181990c7e3e9a083c1ed1d9e0cbc19882bf1fca1a9408384c711ce248c1978613243a3f8c32393eb1f4d0cc62a0832b1e450cbe7f28fe9057e1a943308fef1a161eec3c28dd70d762432169c61308863fbc28e8006820f07b47678fe5020e3e9a097c04f025e2032103c01905a5068e05980f7040e068c0dd415f87ea057a196c1a903750cae0cc802a86531bbc2cd432787f6246c7914325ac9225ba18eca2d00550c6628f851d1e690c1e340868319f107fe1838392831f00ac0aa806681d31ca419640ad80ae363c6788db51ba6090c4f1401b9eaa02b424884a7095203a400d8023031d039e19e800681134b9c4c840478a7a011c90f81ff0bca16ec4c8923501ce2cf48a887d522ba022218bd1250ea90c5600c82d0860b4ad408941a5812a0694a734301923620544c342ff9e0e3c243538ef485fb3fdc00342f780224f2a176c2b323ad0b7e06782d684cf3b0c1a18ed681fb05b407e413b8df60cc409d411f8022047a0acc68102b107d64cd8fae82bf00641674137848204da0acc7f30d65039e073824f05fa0c0401f84d0826f035c51f41118666286a07eccab0d7a3cd205cd1ff0925023e3bf815e80ff05b45558234800f0bb400c813719d6001c3518adf0a29001e09b82ed1b1201e4122808f06de015c20888b511c6001c6e0807f29421c341d280570032423c675807901720a1c1378111005603f48158daf0ad2421443894bb1b764e846df90790c5e026a03fd24105ed001e003808f06de0bb46c4805700f209142088d2d01720e740158d4f02f201fc92083ef00ce4c1c6b7407f826e33ac0ac8dbf00f20bb46c480191b8601fc98080d1157636bc0598f6a80ff023c05c839d1a9e00ac1b782ed1b12015c03c8245082222b445088b1113604dc6758d2d1ade0c4499a95ad2cd236f4887826100fe03f48244007811e0dbc1768d8900ae01e41228411115a228445a883f026e33ac696801901722974530906f03ea353c133815920da36fc0c086030fee1a7c352924101a2370c6b787630cc60c4410d83b318fa001a133c0b9011e07d417683a483eb0e7416f9241030104de03c82ed1b12023c1b7801905ee07d41f681b9026e27041e682ad1cda4d5c6df413785da0bdc92086a300ae00640fa83ed20de02e416f906d0c06023c1ce8d4f0e72362403c82451a5a0dbc6e193bd116a22c444d80d707fa0a1c187802b228205e4992966906ae41a40dd82670e3e04dca0d42df80ae5284386907083eb0bb46c48079048a34b4047836f05ee49046e193bd115a2284458889b112a1a8c6b781f5061e45246de807f29420d1a03fcd6f1a5a023c1b780b9073a353c19383292c76008c0a185f500fe36ec474849283eb0bb46c48079048a34b4047836f05ee49046e193bd115a2284458889b0d46006405c828714ba298402b81f50e720e740158d4f02f20c441ab904d2b5a412c30c871f0c92180c98641f585ee49046e1876305da362403c82451a5a023c1b793bd115a459c35180d714c2015c6e094a10e1a0ddc20b8fcd1a9e0c6401585691b76564413088a722d20b7c1c7868503e90bde02b835d040305b478e407981722c9c100924100ce023c046807900ae0bb46c4836f0056496c6df8a7b11622254374888d1a59080604780b9011a080403c42eda686023c05c839f00ce5afc079408fa40a00ac6c48057011e353c1bd8fa4811f090c05c805713b637046168395069e173c20f8cdf115a36bc0478cea858309448ac42bd8ad200aa15cc4bf230502e617682c11926000c01582bd19ce36245938391017212f463a82b88173015c7d784d3099202e46df42b980ae0ae2176c2c1192600ac03b8ce7164d0b0616082ed00ae134c7d742ed84ba0b061608c931b8200ac6df85691b760bb42e78dae85db2a8491b8b2685830bb440393e31b7e324c02b880b1b1200ac5408681058236ba176c8070fae370425e87fd000600ac2b48dbb1b7e324c52f85cf1b5e2a845938e6f0b22093cafc91f501960e0a160c4c91f5d0af640280572716) (q (ReplayFast.packedGroup 6 0x2be17d81368137006419b406b813601aa00ac01504bd02960148374800b1c7c002409f80ae0eca01cc2fb007102660c38128806f00dc09840918476554a046c01915bd021e043812280ff0064068407d83de0d22034c33100fd01967da8fa9092e3eaa030c01102dd01665f2888f091a03e430e8ed903323cda027c763023501363818006801b1d3c78a950d0e520032021c2b3015d00f61c6863511221f34950400f801e1dc4019801924820f2c197829d007a2b7c02182a500c201343fe824c809b0a9456f84f52c8a16c477e40438032003c019826915be192c021804b2ad60e82025c0332331010e007803323321dc4092400f80660064920832f053a0374007804300965acc16792b52cba0b0c10585ed07460a04ac8404b801e4904197803300321ff41db96b3059e0a9495a965d0499010e0079241053a0374197803300321ffc0218399076e5acc16787670549010e00c873f2d660b3c1798304801f010c920829d01ba5afc13f83a10e961c0437d800f1f8a17b411883588087490414e80dd0e6a56440c6827b00861ffc0af82b705d20dac4ae81850abd010e0c6827f23263234154403380ae002e019800b248207ac101802903ee012c2a6804308e60194024939503c9010e00592410066012c0218029040615342a281eb03ee4d148a28049272a000c1d287d70faa294cb3782d304620872021c00b0052080c2a6854503ee013c34a8043027e0134258404f814a08bc321915c809b01a4254813e809700cc00582030052016c003404380960d42019c00b040607dc019846d0b9500ce0058203005207ac0fb8033054a075c1f983bd008652a429a82930099010e00583f30406010c026d3950749010e0058029006607dc0f582a503ae080c13080450626401460782db036e035469640338066002c10182948067002c1018029008a0c4c003400b8032567402b8019009a3edc197829d058a0dd4005805706920f040488043009e0a940308045050e3c747c78fb51d923eb47d18257006610b40cc8133108e17a47dc805327ee52a429a8fab06263ecc7d881f110b1013e1a4829f08d211b47b94043850e006416c80431f6e3c747c78fb51d923eb4a728603006621f443c9123119e209c48c8921013239647d584671f5d013602b800b053a006402780431f6e0b64162922b00160a9402c805706ea028c00c8fa91f1e3c747d18ec90c163eb4660915d23ae17942fa804d0efe4abc385898b1f7101661ba805701460b1414e80591c7a17d48ae8fa91f1e182c7d6404f80ae0dd4051800b050e0a741978019009e01841528f1d1f6a3ea47bc80850056019c5738faf02aa1ce4235811905d501864fe905680b300647db404f80c2013c02c805706ea019c03e8f1d02aa00aa03ec0670dd20dd402b80a300160a1c162832f07a602cc00c8cb31a6605c43f783a71a62475c95783fb1a32023420d81a9071e0a7c0a3802b010a05d40e34061809e015c0058375058a0cbc05980191f6e01f415280611f1e3c747da8fa91ef23e8c7cb8fb904ae187421481d280fb00648fb8fb707a6098414f807d050a1edc25e80671f7232cc69981710f0a035c34182e322ae221a03ed1f707a60dbc1cc8cb31a6605c47b28d1e809f015c1ba82c5009d0166162805706ea1dfc027c019009b028c7db8f8f2a3e3ea2021c29f12a5002e02b80031d920dd478e8033058a3e3c021805901663ed400580452aee3ee40cc825b108e50547bc8fa322de3eaa005cec91f52148c7d480191f6e3ed430186491c8616641e98963118a20a445d912303322614858807d00160134027823d017a0ac2021c05900060dd4162829d065e00647db8ec91e3a00cc0218fb927ee07144478fb51f5202c40cc8d7f0a4622ec476809f1f5a59544938782813f515431a83f680870dd478e80031d920b1414e832f111e010c1e08fa9131602c47d140439f6a223c04f8043069a0d6c4648fa280b3000c1ba82c507a6015c0fa832b06920f040228091062600647db8fb31d923e3c78e8fad1f2e095c019842d00ce001c0e881cf026a3ee4304878500b219ac2bc8921224644ac09784fd055e2fb424c94130d0e221c45480ed02560ed209ac0331f1e095c29a888f1f6a249c7d88fab026a15440f3432b8032016c0518fb71d923e3c7d48f1d0332318425683f683eb015c1ba918b1e3904ee764832b1e3901ae03581f4801f003c09d4083801e020a16fc06b05bd0f2e035886a860301ac18043c180d6163203fc06b00fd097e007825e819301ac06440ed80d603b21dfc06b2b2d033e03580ce8553003c15443bd801e42021ddc06b16050ede03587da8253003c094419d80d606721d9c06b0bed0ebe00791f882e701ac0b941e980d607a2077c00f01dd0e4e00786f685bb01ac16e438f80d6336a1c5c00f08990e2600792928707003c746438180d642521bac06b2d410dae0078bfc86cf01aca2f405580d601521b1c06b27510d7600791e08387003c0e14359801e30ca1abc00f15c906de03581b686ab003c3844351801e42821a4c06b0b1d0d1e007900e8687003c806433d80d64e0a19cc00f17010cce0358c5c866301acb4a432f80d6501a18ec06b15210a760359452851f003c7c2402d801e00b213ac06b1591093e0358ad683db01ac57441db80d62b720cdc06b154906260358b2e82e3) (ReplayFast.packedGroup 6 0x62c3b98479003e019c02dd3970093159c003401f820a06a40d58d631b1a007c176403d8122347a01cc02b0072001c02480ae807300e477e84d7266211242e78d87007a019c09180e5014e36346c98ab912062384a5d80de809300e477e84d7007a019c0158049000e03940538d1f1b1a364c01292651571012604c803d807206340918057049600ac120803d10064e5c9988c75232625dc22484bd16464b8c1ce80872d3a46c46c3922f1b1d00f60158d9101d200e4998936d228a1f643ea85b50496063400c80490c5e11842a681670726070c780861506ad00e65238a4b0246015c6a2803900b6336406b807f0392490412581f31b2609040bc85cf2362361c16e87950d0e03246c88b8d0e361054132899901ca00f46c688370ec204340878229012600c408c946081d315ac00340c980b633642e78d8700fe092c8d882dd2482015c40193970e522b8c4bb9627019203a411b897b06822114224965319f60a5c1f688e513822224978407f80fe037e3258d8e812b09746c7407f8d3a01fc2e782dc80ff01fc0538007013202ec6c8407f80ce01fc04a80671b1a06ac146812300b6336406b80ec812b039404c800680ff36440888d450e361a743ca8d9300b633643418039050e10043b08309020620f404a80de80b7351402d88031b221ff46c987eb0072114c03f8d8f05b2153c2e78d8705ba0424088cd8d01ca042e05d800682131a0438d82870802048c3b0830903c6040c470889b012a52ec033887126f607ca02dc03908a601fc6c782871a8a291c525812300ae016c0848d8d0b9e361c16e80d90ee6239404a806703e6090411f82b9021a06c40d7803100e2518204ac12301b210045238a4b00ae08340d582b9021a048411f8031016a05fc04a4109821225dc03341098056039400381c90ad6042202dc4790216016c6c6811101ca001c033809901e5016e2e7810b00ce048c6c380d90aea06ac02d80a7051a019c076cd451a3e0924172802a80b7114c2e782dd00ae042c033812300fe08346c380d9021a02cc6a2800701da016c08d40ed80ce001c0d5820d08a6364c3ca80ec8237358c9d78d1e8217173c091803903e609042299145039201fc6c78d45148e292c02b8d8705ba036415c810d00e601c404b89771b1a2664b1380e9089252eca3088e5035e08fa057c56b1b2101fe41b80391a8a100409180af03e609040bc810b0b9e361c06c818b036601fc6b1410b815e363c41b88dd0246363453984790ee6037a057c0af000e0b640158d8f106e237441d889b00720a1c6a2854f0246173c6c394bb10e24dec084c0991b2102be41b803d00ce00ac0728d8d0356083441b8d450802048c0bc818b01b2037a01ec0e51b1a363c6a28401272e49046c88d930f2a1c6c3b080e30d02037a01ccd450246321408d80e51b1a00ac0438379048205e40948125007a00e466c80af107620dc44d81091142364c6c6806702560ab4159929f1ac504269cb9145145e36443ec822d2a724de2057c02b190a0de40918d4502f2046c07280870482363401c8cd900ae02bc25e918301bf173c6c340af8246015c06f8d8705724b6c6c740398802015c06b8109021e12f49b68067035606f40ea8885113600e201ecd45005605e41bc8c85024602cc01e8cd9015e042641d88371136459c01c403d816604a46c9812300560904043811b01ca36346428057021220ec41c883f1282215c499803d1a3d042609180570212042c06c84bd01be361a095c1ab1a8a100409188fd0316494406c847910e6361a092c179024904a6053811a824b048c120814f0342364c68f8853128a2144497884d10ae03946c68057007b00940338c05272e4db46c78d91097a00f208dc007005615ac6c883a12d3d04660d681af1ac636343bd94d0802f005c9c3403782ae06440aa8037031502560be85e880f7192404a803100f617a441088252246243c364831b09f903b63b08da91a3d031e06388032a1a1a4478a80dd215e088c04c8d1f01da046413e83cd123628ca08cc983036903b60638d1f01ba1d54019801904d6015c8fb40c790061d3c393962701ba00640b68375018e110c4b88382818f25e40b680c710d9037600c845c81a30134009944d200102660158b630c96141406e80671a3e057407685cf0e5205b4401809909f2046411882330e9e004c882950901d20c9c34d91d7122a303204cc5cf05ba363c6c3872902da048c033823d00ae200c224922f0e9e021c0099105020a0c9c2dd809901a2450a076c5cf05ba015c2e28fae81bb006403380dd1a3e057402b85052d0d03762ce85a11b1a364c009876e81a32654b2f82ec817b289c404405b87de368a013c013004d013600980192d25004e05e80d1009a016c05e80190ff203743dc86fb0e021c0c86e8213002603b41f7868905a103b610581de81bb006406880bd009a1c0c920879d068e1b8416f8ff680b7015c02d40bd817a1c0c92087af030102f601587af233201342b380dd0b5602f43f187af0df61c0438192411a5e0f54abd822b0672211410f40dd809a037418183e10b5600ac2b380bd0fc61ebc37d924107aa362c115855f108a197206ec7af233102f63d7879b041602f43fc8420817b1e6c3fc87af01ba1c0405e40dda4820f52068c70308c502f6aa58113080e0aec1a140b198c6050a047c505011d)))) (q (q (ReplayFast.packedGroup 6 0xa741ba8a8281631ecc3708528810b015c0b880cb070e2682007d24100ce007c14e90db000e00ac09e885f046a00cc0c0816307aa159c186800f1a5d020602b834f1622021203cc6f3066a373c4c78d76807b57cc9208ddb02da015c01a8f1c8073001c015806702ae015c00f83d50ad602140c48d81007100be0018287007a0204017807908d63f4c7ec861b0162067a03ccfd5007a020401782871f4a1aa403c8fd881631a9c7d2408180323f6a017c03d0a423f74017803d0a124f3c7eb407d846a1d0c79a40798cce17640cf4073870e00aa01ac5b30111005e08d92411bae00ac00b92410ad2372a00bc07302364d0c02b92410b9e005c03e8bb503362f6c5e5810d0fee3d44544844906fa4cc45d240178b9e015c92080730236005c0408079028600d40588df11ea22a24224837b2662358200bd343002d01e62e7924100e603d4920811b0102015c1ca80e9151236e2039c11b2686015c92081c9024600647db8dd7003e00ac07a80790242090c1ca80770b7201cc6dc80e9116222b406c83b1143e3ebc44d9167019a18cc32d82e10ad2372c438862f26f63562091c06f02364d0c9208dd7003e00ac07a8079072a04846dc939d0761048626485cf26da2f4208dd34300ae49049cb8c75097a132408d812100de007c01580f500f236e403b8c9d020a11cc54e84490761048600c8fb70e72007c015800701ea054403c8db9048601dc1b783b1143e186c301863b122e159cab8411b98ea132425e934300ae490400f80f501da36e4544836f13b62a72070c64b01c102b632580ac8233192c18041138c963262040c64b01010446325828a821b192c1dd41098c9625ea081c64b0595027e325809e81df192c0b940ed8c961e52058c64b016103a6325835e81bf192c16340dd8c960e02064c64b06cd031e325893c817b192c23840b98c960cca057c64b2ca50286325831c8133192c34d40958c9634fa049c64b1a0902463258126810f192c67840858c96374a041c64b1a6501f63258bd880f3192c6ea40358c9637f2014c0a5005205b42a0807d0f4e11dc2a0807d0f4e00d403c94790a7214fc28280571f663ed477a8fb11f523e8c2458139117615dc4768fad27a2153c50a407d80f200642a08505005201f4235864b111e0a9464c801905fe020c0428ed51ff6406c1078f8a810b1a9c7fc8f8904c63b4a041c2a5006a223c7da8ec91ef23ea410a945d15cd01f6325888f00ae3edc7da8ef51f5e019c3528127016e021203cc5390a82141401480790f4e236c02b80191f6e3eac31b902d14a2110203cc54108e500a603c816702ca14e429f85410a0a00a4920801906de4e5c125923326da4d1432183a50fd61f6425e83ab1dfa0b5c1f680eb03fa015c0508e531f6e303c037922306c62a241a94079805200646fa9241272a1c32036c1df00f200cc06780a508ce11b40229199049601f49cb85b51abe360c962814700da00b203ec1df014a3c7400385251f7101e632581df00323edc7d7807d0066033c63a936d24820eec03c8087010642ec3c3908c810f192c0748dd280f3192c058835f0ad601e203ec1df0066033c052804500fa466463a936d0b9e365492c8813078e1f6425b84b301de11a428b83aa810700643528fb680ff192ca81405b87a601341244055ab9a4b9405c402f805e00f2027c01301b9010e009950c807b077c02b905080731fdc47f402180261d5200fc02b002f00e400b92230072016c6c5401780ce048c00b8d8701b200e46c5817b001a321403b824100ae000c702801f1db600f441d88370042213c0c58ebf147600cc0e682be807b048c0068c8500ee015c00b8d8704820ae404a91828043090441d8837109e062c0e58a3a803f0034287401782460034642807700ae13242db8d8f0032005c34c806b00060ad200bc1230072362c0068c850ad236442648c7500ce434c0bd807705f211e400b80070a1e007c2d48d931b1a4944480884f0079005e01c8d8b0ad236442648c75013100360028d9100720af46c54005900600342f185ed06ba004c3f29509228a019c091802b0482364c68f86e906de1c9c2f780391b1604146a28723030610045238a4b00ae192c6c7879500aa36342d482cd150a434c1118227097a361c7e280d90d02336400280170eb61d8c08982d31ac619a40e09636802f1a0418f802104aa0bbc47181a70c06198c40e400d8072362c015805b02460034325802b19b2035c08280671a8a347c04c8007003e1e5412480430b32005a021c099000e007c6c980671a3e055401c80c7215e1ba41aa8705044601546c685f101065a0ca168326803f00642d980bc802f0b942d48996801b114c6c780391b1604146a28723030610044018123003e11246c282b31ac6010c44e80171b0e003434094bb002623846c98795009d005e0828d450072362c9948261002d010e6b188030246015c42e88e32976361c63284c90b323ebc63a8067033a0f540a9832c803f04146a280391b1601fc0ef836f0056347c02d8099000e110c021889d003e361c2649362808700e46c59387264a58ec130830f0086358a00fc12301b200e46c5802b00b6019c12084531b1e04146a281830802238c0dd877308f2007a03fc4531b1e00e46c581051a8a060c200812300ae11bc23984bd099201bc6c3802b01b20904087883711ba) (q (ReplayFast.packedGroup 6 0x132467c406b999e01bc00d80930fda01aa037c01b19e61fbc667806b8016317c9a19205004e0e641bb824f17de090458783dd0ad2331467580e51985002e143800b18be006c679802b010e076c2b48aa119da173c674400b800600ac02b806f010e007c0ed824518be07ec03b88b5107e0ae462f81db00ee007c02b82990722003c1fe8cf500ce33a41f284c90b9e0afc0358ced001605ec75f80fb029101be043801f03b6091462f8057005607ec03b88b5107e0ae467484c90b9e31d4676856919e501a6340910680ab036c152405180b65192021c17703cd00f61f18026806b044c3f9823d0de20f9c0c791888063006c007870d01f9009e04180311a3e006c69a803502e21324695802718da2a840154027806a05c402a803d004e00c468f93450b5234c40d58761099234ac34080d9047a006c69a87ed0056481411483991a1d00f601380311a3e202c8a28066804f001c007803d0062347c00d8d35004e34da01ec0312686347a01ac043006300d404187f702e20c2c0158031081a003c0df903303f64a741bd86c3020a20c201ac03100ce22d4028802b006a4a7469a88e3115a05c40418031048a0ff4206800f1426285c079803d1a56027c06c8f6b297601bc0388449006e15a423a84731a5e18bc22291e902d20bd201ec035007901560078d3680a310340078031049100d6206800f006209240078d370062019c4018739115e24ec45a88ab10ba22b404187f702e20c2c01a83fd1426285c03480551a621d842cf8321267a077455c914700a21b2c37c8b1d0cfa24da034c083006a00ac00380791a56173c2b38d2e80ab020c01a85a921a601e469540538e76038a018c031099231d469a80d50b9e05c42068053061603742b2809480a700c42648c751a6a03542e78055022100c600b8d2b00f634d43f88069039205c412280d9010600d418586811ed640cc0ff88b5116620fc471892f0572494ca5d81590062014c85f93fb0c3620ac40794fe80f731d425e8d2b010601e639c840d00f20dbc05f40699a56005c1e9840d001e0cfc12580690e72200c63a84bd00f60dbc03c808280f706e497a91ad15ea5ad49b387e50132552c05483bf02c101e60b8830b0fe206fca328a891426285c015807700b501a60b880d91a6a020c0858171061600d40dc87f1049610342da92c5237e082405980ff014a0eb4151839680b7036434087f7061609141fe88b5115a22cc41f88e3125e0ae4250931f00e2186c3328663261a18ec3ae891701c6203c38e845480b306fc45a88e30ee6191c01894650762186c029860301b222b445081a50e5e443c03d81770d62442202ac0351f5d01260178322806b05c425e8035008745f468f4035806a12fc695803d8b9e0baa01ac0350616103425f84bd001e2a142cc802b1a6e34ac033805b0b9e4ab469788b502f621740a986b11a6200e62d48048806b12f463a84bf097a34d49b68d2b000e173c5cb40278a0a05b439c8089011d006e128880b22b24d1400d855900364d0c04480571e39006e12882cd215e202c8be839f2ac2006c9cb839b00320dbc00780270a76110cb13950d12160e0c1298271111e0a42013c251215e202c1cf93970a0a009c0f4853f12f2242cb13886c804f0e7c001802b073e015c1cd873908e643e402c4021a3164e5c3c5401d8d023242007c03d003a17142a5800f0042009c8cd803510be08d201ad241006a0072013c00f003a1ebc01085ab0102490401a8067000e027419e807d1e6a217c69a83eb00f1003e00e80810086001c02b800f0f5e2d12007c027001e00740158081000e4904033836f007a13242d585c50b3205ac1038039003e0ab40468163010a0dcc056400f807a007400c85c5010205ac0074043807a007401385c500fe18bc0b583a4804f00742d580810ffa004c02196270542008e08e8006803b006400e92c100461ff43dc876d1e8e00741644023803a020402680272336008c92083970139009e00e8023009a0dfa011c01d009a49048cc802300320edc3d84023803a490400c83b70555007600c804f268a008c01380810ffa00f4264801d05060eac854827704de0d8406f828f0f3a1852011d241004e02043fe816d007a132400e846d268a034414187b1075642a413b83610c5e015c04c80df0dc20304073401d809e4d14013803d0ffa13240408463074a1734112801d0f661dc43228c2c803b42a43ce801d2b220db41d787e30c2601a42478669092601545cd802301c101a619d82fc804f01a401e80bd014e11b41538027268a0e5a053c027014e02f404087fd018e02e405893450d1502e63fe80bd00d2337c05c40c7817a01a400e87fd05820d945c640bd8102490404e4069804e1ff403480812482027405cc2c1171901a63fe8f59010201a41b4801d0ede2c8c9cc8efd00ff020461640698e5601a40409241013a1ff4160839680d31cac13083d30102490413780b92ada01a40ce821100fe015c341895122ce22b4923801e81731ff4160826f0102490405382351f4a02f405c815d01dd029e23180818196004cb0c885f20d608e4b0c80a701a6032c00992410efe019c00f8081116a20fc01580570efa0d8c06383710571032e00c85b30ffa1ecc3b587bb07ea078401e9241014e289c56c846d088a032c066802305a20ea43d881de819b140c0b485468197) (ReplayFast.packedGroup 6 0x4013800f073a0064005804d05ae011c02280210f4e11a42368023004a004c30986750231008e00c82d700024e5c06740218032002c16b8001009a0b3c013800f054a008401186130e220bc423386b680470a243728022804b01b402f8613295d0086000800f054a006400582d7008a011cb5982cf019e04ec010874d0e960094078853b048e189c029827923a2360c02c806f005a0f140a64021854a006416b82cf050e009c00087390536099c62782890dca151c0fc806900ce00d402d400b8002009c007839d00320084005846908da01041098013800e04748a095831dd23f04ac2831909362a1c24a90191e5d002e010803b006600043a680130c261c440a29509001e0a941ce801900d6002a01dc033004e0004007813b00420e7400c803b07720f2201dd5831dd23b2c77b86a702020242010c001004e015c9cb8008801f000c02b813a8003217c02b800f00021c344fc4009831e3c72000c00f1f4a009c1d58287074a0d3428280191f6e3ed4004801100523ee43a080210f4e3de45088917123a440c461842704da3eac000936129c23ea2010c0291f723ed43a083ab050e0e9408a8ec9054a09640108fa90be648442938efd20e500864be92111bad002600c8fb71f6a180c01383ab050e0e941a685051e3a002409d87a71ef200847d480a300c6260401bcfaf08d63eaa010c7a708da110c29d803680133ed4143834d00120b6c7dc82a50e82284448b891d2206230c213802108d23eaa018c05105a100be024802f1f4a3f6c01d8f3b055600c2005c0550015006e16c801a80ef2aec005407585b21612038c0eb001501be16c80aa80d70b640a54069822e002a033c2d9108501764aa800a80b70b64050405985b25082029c27300150146173800a80870adc005403d800e056c01540399f123f24808896d1ffd00de2e58a85044a0e2a01ac1991e5a07647934017802e0e82018c6a70225005e1ad8016804b08140098ac08043028c7d48b45087d007605282c880371d9c18a4017911e0036006800f0036326c00b801d0b6a16a40338275193a00d4013401d801a4d0c0184017a68a00360158113003e090c006805704ea007400b8021248e22cc49780570e72044c63a89e113ca12f426480771921008600f803d002f005c00ec00f193a044c00f802b001a009413a8067003a12f4064881326c611e422c8a8500ba325401c8c96803b007c015824300ae09d4028806713ca27840899247116a21744588895115a00941fe801d22ae008403880f7006e07742188c9718fe0acc8eb80270a1e0c3c1a24021803e00ac121800d00ae09d40899247116a20fc3fb810f0432008447f401d803e00ac006805704ea014403388030e72166454289e10226132400e804280a3003c3614025801e1b0c0078c9d00ce003400c800b04ea044c00f802b0486015c92388ad22ce465412b88b510ba035c34188030e72009402185990b52325c0ee81930d61010e08989e50486491c2e48c65097a0144648402580ae044c13a800b003e00ac1219247115a459c8ca82ad116a217400394970441003613a800d008616d401285ad022600ac00f8c9b0b7222bc49d800f000e325c62883288087044c015801f193600342dc88ad22ce22d441f800f2466533c3ea84bd0992010c16c8af5193a007c08985b9116624bc45a88e3107e22b41ca82431142044c00f830b0fee27944f08c91212631fc06c86810ee60ae4034931f1ed6086c04b86470c66016438b92611039010e00c801f0016465495482ad292d00360078c9d0056007c64d8067022616e4459892f06161fdc2b5800700860324648868100d2003464b85690185010e2e79020804b326c015800f0ad63292006c8af127622b41fe876100a62932005c00b267601aa005c0250016003462f402580ae010c033802519e6076c125805b004a00ac94e808714f622d441f88b1112a090c01383fd00de1bc403a80bb19d64db42da84bd19d23dac8c181a3069501d601580d50ad633aa037c00f19e9016e007802707c633d2021c02519e6003c015802707c2009494e808714f622d4471883f048615a402d81ed140234042e78cf9097e3dac88494bb2306519405a80b70085016e01580270ad22c3c2b58ceb19da0394677405180b62c72012c06f009a33d40288075004e021c0ed830b048a0f8c92388b510ba4e5c0158067004a33ba028c075272e021c0ed830b048a01bc026840d064a491c03a806f009a014203ac02b03b6021c0138387037e22c444a8ceb0ace056c037804d00f234041f1807480f3002c62f81051006076c0438027070e06fc459892f116a238c458889b115a33ac0ad830b00de01343fb83fd2d3e173cb1381090dd21804057820b0eb601e45028a01199633e4183931f29761dcc08380e30c3e5a1203cc02707c63d5c7918599272a05b2037c1db001e01bc67583d3010e1fdc1859033115e24ec67a807907da333c01387630dea46ac2cc939480f301bc043830b018a080203bc05b00d101be1e9800f010e1fdc67a81db00ae40cc9cb806700a233bc2cf87f700ae40cc45a885d00ce07740c7802680a3002c62f8105197e27dc4f981db19ea1ce404385a900562a14869837b097a0144674406b8056333c035801b001e34240f682410016317c9a18c01240a009c0d4839919960c4416a80d922fa))) (q (ReplayFast.packedGroup 4 0x3c540068979042e223a004c00b05560022005c009054a00041cc800b003a0012005c005003233f44bc800107d2106c08f80a5003600c2004c005002200040068169111e050431593450b1241ca002c005000f481400040058002012c01380010136015c0044001800e009c0008019005e004c0398004800f003c005801705ee00a45158006802f003c05280570002005c1ce8287001e002c39c8019003e3ed47d48ef5205a0194573962d1ef1007e01486152a1a00440388165020601dc0218388802f003c0148724801f015c0074013870a0032007c01900021ce4005800f1f6e19bc5aa8fb51e3a3ea4051800d0556148c24588bd123218f47208036801f015c0078027007a3c72007c0570a0a002c01380010e7200645aa8fb51f52028c21f88bd1232003c0098033059e017c078861723720a1c00b401380163ea47da850500021ce408180f10c2e03e4143888f0006103a007cf1d003215247b483c300660ee48a9400b8002002c18b805700160004007816d18ea002c01490b3001e0184096846d08ce3ec47da8ec91f563ee4365850b032d003e00580010a7a2a14015801f04860dbc000800b0a7a013c0768419116222542828019005201b4013846d08ce3ed494290b306de053c1a2834b0d9a3ec47648fab0272065a005c001032a) (q (ReplayFast.packedGroup 1 0x172001c0030011001e0038005001200fc0b4816d01162be428280050f4e00a4000917d08d6005401c80571f563ee44c68fb080172dfc4028029073e) (ReplayFast.packedGroup 0 0x9343000a0004003880516fe002c3aa91ad00064e040b68075044e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36617 : (runProg 6 (evenMask 217) (s36617,get4 s36617 0) p36617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h38 h44 h76 h82 h86 h88 h90 h100 h102 h108 h112 h116
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36617 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3295 127),(R (R Z7264 u18 18) u82 82),(R u1 Z3 1)⟩,⟨Z716,Z4365,Z716,Z716⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5101,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,(R (R Z5962 u18 18) u82 82),Z2541,Z2541⟩⟩,⟨⟨Z173,Z3536,(R Z7540 u88 88),Z173⟩,⟨Z966,Z4668,Z966,Z966⟩,⟨(R Z1893 u38 38),Z5255,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2814 63),Z6407,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z365,Z3737,Z365,Z365⟩,⟨Z1191,Z4833,Z1191,Z1191⟩,⟨Z2134,Z5498,Z2134,Z2134⟩,⟨Z3002,(R (R Z6910 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4014 u38 38) u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1403,(R Z4954 u76 76),Z1403,Z1403⟩,⟨Z2326,Z5700,Z2326,Z2326⟩,⟨Z3182,(R (R Z7180 u18 18) u82 82),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3351,(R Z7308 u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z741 15),(R Z4402 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1654 u88 88),Z5131,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2609 49),(R Z6115 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3589,Z7666,(R u65 Z225 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4748 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2002,Z5295,Z2002,Z2002⟩,⟨Z2865,Z6575,Z2865,Z2865⟩⟩,⟨⟨(R Z400 u88 88),Z3810,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1274,Z4857,Z1274,Z1274⟩,⟨(R u44 Z2150 44),(R Z5534 u90 90),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3036 63),(R (R Z7041 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z586,(R Z4070 u76 76),Z586,Z586⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z4988 u76 76),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2367,Z5737,Z2367,Z2367⟩,⟨Z3212,(R (R Z7201 u18 18) u82 82),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3399,(R Z7450 u116 116),(R u65 Z65 65)⟩,⟨(R u15 Z763 15),Z4488,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1737 u38 38),(R (R Z5164 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2700,(R (R Z6174 u18 18) u82 82),Z2700,Z2700⟩⟩,⟨⟨Z275,Z3637,Z7755,Z275⟩,⟨Z1069,Z4769,Z1069,Z1069⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),Z5436,(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R Z2909 u88 88),Z6719,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z441 65),Z3860,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1304,Z4887,Z1304,Z1304⟩,⟨Z2182,(R Z5585 u90 90),Z2182,Z2182⟩,⟨(R u44 Z3085 44),(R Z7084 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4120 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1482,(R (R (R Z5027 u38 38) u76 76) u102 102),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5800 u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3233 63),(R (R Z7218 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,(R Z7511 u88 88),(R u65 Z118 65)⟩,⟨Z917,(R (R Z4595 u38 38) u102 102),Z917,Z917⟩,⟨(R u100 Z1800 100),Z5215,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2753,(R (R Z6218 u18 18) u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z328 79),Z3684,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1153,Z4807,Z1153,Z1153⟩,⟨Z2107,Z5459,Z2107,Z2107⟩,⟨(R u113 Z2955 113),(R (R Z6803 u88 88) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z483,Z3883,Z483,Z483⟩,⟨Z1376,(R Z4913 u76 76),Z1376,Z1376⟩,⟨(R (R Z2240 u108 108) u111 111),Z5652,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3127 63),Z7127,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z696,(R (R Z4217 u38 38) u102 102),Z696,Z696⟩,⟨Z1512,Z5062,Z1512,Z1512⟩,⟨(R u49 Z2524 49),Z5822,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3256 127),(R (R Z7239 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3299 127),(R (R (R Z7275 u18 18) u82 82) u116 116),(R u1 Z7 1)⟩,⟨Z720,(R Z4370 u90 90),Z720,Z720⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),Z5999,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3543,(R Z7556 u88 88),(R u100 Z180 100)⟩,⟨Z975,Z4692,Z975,Z975⟩,⟨Z1912,Z5262,Z1912,Z1912⟩,⟨(R u127 Z2834 127),Z6451,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z374,Z3746,Z374,Z374⟩,⟨Z1201,Z4838,Z1201,Z1201⟩,⟨(R u44 Z2138 44),Z5508,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3012,(R (R Z6915 u18 18) u82 82),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z555 79),Z4024,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1407,(R Z4964 u76 76),Z1407,Z1407⟩,⟨Z2330,(R (R Z5718 u38 38) u102 102),Z2330,Z2330⟩,⟨Z3196,(R (R (R Z7185 u18 18) u82 82) u116 116),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,(R (R Z7317 u88 88) u116 116),(R u65 Z31 65)⟩,⟨(R u79 Z745 79),(R (R Z4434 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5139 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),Z6123,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3595,Z7677,(R u65 Z233 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z4753,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2007,Z5310,Z2007,Z2007⟩,⟨Z2875,Z6615,Z2875,Z2875⟩⟩,⟨⟨(R Z404 u88 88),Z3823,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1283 u90 90),(R (R Z4870 u38 38) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2154,(R Z5540 u90 90),Z2154,Z2154⟩,⟨(R u127 Z3050 127),(R (R Z7045 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4078 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1445 u76 76),(R Z4999 u76 76),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u112 Z2375 112),Z5750,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3218,(R (R (R Z7205 u18 18) u82 82) u88 88),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3420,(R Z7493 u88 88),(R Z87 u82 82)⟩,⟨(R u79 Z787 79),(R (R Z4518 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1765,Z5170,Z1765,Z1765⟩,⟨(R u49 Z2707 49),(R (R Z6183 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3644,(R Z7831 u116 116),(R u86 Z285 86)⟩,⟨(R u86 Z1112 86),(R (R Z4775 u38 38) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u112 (R u100 Z2061 100) 112),Z5441,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨(R u49 Z2914 49),(R (R (R Z6750 u18 18) u82 82) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3866,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1311,Z4892,Z1311,Z1311⟩,⟨(R Z2186 u108 108),Z5606,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3093,(R Z7089 u88 88),Z3093,Z3093⟩⟩,⟨⟨Z671,Z4140,Z671,Z671⟩,⟨Z1494,(R Z5033 u76 76),Z1494,Z1494⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),(R (R Z5805 u38 38) u102 102),(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨(R u63 Z3238 63),(R (R (R Z7224 u18 18) u82 82) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3465,(R Z7516 u88 88),(R u65 Z129 65)⟩,⟨Z937,(R (R Z4602 u38 38) u102 102),Z937,Z937⟩,⟨(R u100 Z1848 100),(R Z5222 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6226 u18 18) u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3691,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1168,Z4812,Z1168,Z1168⟩,⟨Z2112,(R (R Z5473 u38 38) u102 102),Z2112,Z2112⟩,⟨Z2965,Z6867,Z2965,Z2965⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3895,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1390,(R Z4922 u76 76),Z1390,Z1390⟩,⟨(R u44 Z2252 44),Z5661,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3140 63),(R Z7155 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z704,Z4242,Z704,Z704⟩,⟨(R u86 Z1528 86),Z5071,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2528 113),Z5827,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7244 u18 18) u82 82),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,(R (R (R Z7280 u18 18) u82 82) u116 116),(R u65 Z19 65)⟩,⟨(R u15 Z726 15),(R Z4378 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1627,(R Z5114 u90 90),Z1627,Z1627⟩,⟨(R u113 Z2573 113),(R Z6019 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z194,Z3563,Z7567,Z194⟩,⟨Z979,(R Z4736 u76 76),Z979,Z979⟩,⟨(R Z1919 u102 102),(R (R Z5277 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2846 127),Z6490,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z379,Z3767,Z379,Z379⟩,⟨Z1236,Z4844,Z1236,Z1236⟩,⟨Z2142,(R Z5514 u90 90),Z2142,Z2142⟩,⟨(R Z3016 u90 90),(R Z6949 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z567,Z4040,Z567,Z567⟩,⟨Z1411,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z1411,Z1411⟩,⟨(R Z2343 u111 111),(R (R Z5723 u38 38) u102 102),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3200,(R (R Z7189 u18 18) u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3376,(R Z7359 u116 116),(R u1 Z36 1)⟩,⟨(R u79 Z751 79),Z4448,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5146,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2652,Z6143,Z2652,Z2652⟩⟩,⟨⟨Z244,Z3616,Z7696,Z244⟩,⟨(R Z1048 u22 22),Z4757,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2016,(R Z5420 u90 90),Z2016,Z2016⟩,⟨Z2883,Z6639,Z2883,Z2883⟩⟩,⟨⟨(R u1 Z411 1),Z3830,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1289,(R (R Z4875 u38 38) u102 102),Z1289,Z1289⟩,⟨Z2168,(R (R (R Z5554 u38 38) u90 90) u102 102),Z2168,Z2168⟩,⟨(R u127 Z3061 127),(R (R (R Z7050 u18 18) u82 82) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1468,(R Z5009 u76 76),Z1468,Z1468⟩,⟨Z2381,(R (R Z5790 u38 38) u102 102),Z2381,Z2381⟩,⟨Z3223,(R (R (R Z7209 u18 18) u82 82) u88 88),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3436,(R Z7502 u88 88),(R u1 Z91 1)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4536,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1787 u36 36),Z5177,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2732 113),(R (R Z6195 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z300,Z3651,(R Z7849 u116 116),Z300⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4782,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u112 Z2065 112),Z5447,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u49 Z2930 49),(R (R Z6754 u18 18) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z460,Z3875,Z460,Z460⟩,⟨Z1361,Z4897,Z1361,Z1361⟩,⟨(R u44 Z2191 44),(R (R Z5619 u38 38) u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3119 u116 116),Z7106,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z684,(R (R Z4155 u38 38) u102 102),Z684,Z684⟩,⟨Z1499,(R Z5041 u76 76),Z1499,Z1499⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),(R (R Z5810 u38 38) u102 102),(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨(R u63 Z3244 63),(R (R Z7228 u18 18) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z146,Z3505,(R Z7521 u88 88),Z146⟩,⟨Z949,(R (R Z4614 u38 38) u102 102),Z949,Z949⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5232 u90 90),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u86 Z2788 86),Z6315,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u79 Z346 79),Z3701,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1177 u88 88),(R (R (R Z4817 u38 38) u90 90) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2119,(R (R Z5478 u38 38) u102 102),Z2119,Z2119⟩,⟨Z2978,Z6900,Z2978,Z2978⟩⟩,⟨⟨(R Z510 u90 90),Z3990,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1395,(R (R (R Z4928 u38 38) u76 76) u102 102),Z1395,Z1395⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R Z5674 u38 38) u102 102),(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨(R u127 Z3154 127),Z7162,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z708,Z4328,Z708,Z708⟩,⟨Z1536,Z5090,Z1536,Z1536⟩,⟨(R u113 Z2532 113),Z5837,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),(R (R Z7249 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3324,(R (R Z7289 u18 18) u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z732 15),(R (R (R Z4388 u38 38) u90 90) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1631,Z5125,Z1631,Z1631⟩,⟨(R u49 Z2596 49),Z6079,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3574,(R Z7640 u116 116),(R u1 Z211 1)⟩,⟨Z989,(R Z4740 u76 76),Z989,Z989⟩,⟨Z1977,(R (R Z5282 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z6547,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z390,Z3794,Z390,Z390⟩,⟨Z1242,(R (R Z4850 u38 38) u102 102),Z1242,Z1242⟩,⟨Z2146,(R (R (R Z5523 u38 38) u90 90) u102 102),Z2146,Z2146⟩,⟨(R u63 Z3024 63),(R (R Z7037 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4048,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1425,(R (R Z4976 u76 76) u90 90),Z1425,Z1425⟩,⟨Z2348,Z5730,Z2348,Z2348⟩,⟨Z3208,(R (R Z7195 u18 18) u82 82),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3393,(R Z7403 u88 88),(R u1 Z42 1)⟩,⟨Z758,Z4470,Z758,Z758⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5159 u38 38) u102 102),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2670 u36 36),Z6163,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3620,Z7722,(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1057 86),Z4763,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2028 u111 111),(R Z5430 u90 90),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2899,(R Z6691 u116 116),Z2899,Z2899⟩⟩,⟨⟨(R u1 Z426 1),Z3843,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1295,Z4882,Z1295,Z1295⟩,⟨Z2172,(R Z5563 u90 90),Z2172,Z2172⟩,⟨Z3071,(R Z7065 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),(R Z4100 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1478,(R (R (R Z5022 u38 38) u76 76) u102 102),Z1478,Z1478⟩,⟨Z2393,(R (R Z5795 u38 38) u102 102),Z2393,Z2393⟩,⟨Z3227,(R (R (R Z7214 u18 18) u82 82) u88 88),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3454,(R Z7506 u88 88),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4590 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1796 100),Z5191,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2743 113),(R (R Z6206 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3668,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1129,Z4801,Z1129,Z1129⟩,⟨Z2095,(R (R Z5455 u38 38) u102 102),Z2095,Z2095⟩,⟨(R u113 Z2946 113),(R Z6765 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z473,Z3879,Z473,Z473⟩,⟨Z1366,(R Z4904 u76 76),Z1366,Z1366⟩,⟨Z2235,(R (R Z5624 u38 38) u102 102),Z2235,Z2235⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7115 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z691,Z4184,Z691,Z691⟩,⟨Z1504,(R Z5055 u76 76),Z1504,Z1504⟩,⟨(R u49 Z2514 49),Z5817,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),(R (R (R Z7235 u18 18) u82 82) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3519,(R Z7530 u88 88),(R Z164 u36 36)⟩,⟨Z953,Z4626,Z953,Z953⟩,⟨Z1871,Z5239,Z1871,Z1871⟩,⟨(R Z2800 u102 102),(R Z6375 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z356,Z3727,Z356,Z356⟩,⟨Z1187,(R Z4825 u90 90),Z1187,Z1187⟩,⟨Z2128,Z5487,Z2128,Z2128⟩,⟨Z2989,(R (R Z6906 u18 18) u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z518 15),Z3998,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1399,(R Z4935 u76 76),Z1399,Z1399⟩,⟨Z2303,(R (R Z5679 u38 38) u102 102),Z2303,Z2303⟩,⟨(R u127 Z3165 127),(R (R (R Z7174 u18 18) u82 82) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z712,(R (R Z4336 u38 38) u102 102),Z712,Z712⟩,⟨(R u86 Z1546 86),Z5095,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2536 113),Z5851,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3291 127),(R (R (R Z7254 u18 18) u82 82) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R u112 Z3296 112) 127),(R (R (R Z7269 u18 18) u82 82) u116 116),(R u1 Z4 1)⟩,⟨Z717,Z4366,Z717,Z717⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5102 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z5963 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3539,(R (R Z7543 u88 88) u116 116),(R u100 Z174 100)⟩,⟨Z967,Z4672,Z967,Z967⟩,⟨(R Z1894 u38 38),Z5256,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2815 63),Z6411,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z366,Z3738,Z366,Z366⟩,⟨Z1192,Z4835,Z1192,Z1192⟩,⟨Z2135,Z5500,Z2135,Z2135⟩,⟨Z3003,(R (R Z6911 u18 18) u82 82),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4016 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1404,(R Z4955 u76 76),Z1404,Z1404⟩,⟨Z2327,Z5705,Z2327,Z2327⟩,⟨Z3192,(R (R Z7181 u18 18) u82 82),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3352,(R Z7309 u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z742 79),(R Z4418 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1655,Z5135,Z1655,Z1655⟩,⟨(R u49 Z2610 49),Z6118,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3591,(R Z7670 u116 116),(R u65 Z226 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4749 u76 76),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2003,Z5296,Z2003,Z2003⟩,⟨Z2870,Z6579,Z2870,Z2870⟩⟩,⟨⟨Z401,Z3811,Z401,Z401⟩,⟨Z1277,Z4858,Z1277,Z1277⟩,⟨(R u44 Z2151 44),(R Z5535 u90 90),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3037 63),(R (R Z7042 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z618,(R Z4072 u76 76),Z618,Z618⟩,⟨(R Z1442 u90 90),(R Z4989 u76 76),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R (R Z2369 u38 38) u48 48),Z5740,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3214,(R (R (R Z7202 u18 18) u82 82) u88 88),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3412,(R Z7489 u88 88),(R u65 Z66 65)⟩,⟨(R u15 Z764 15),Z4506,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1752 100),Z5165,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2701 49),(R (R (R Z6177 u18 18) u82 82) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3639,Z7758,(R u86 Z276 86)⟩,⟨Z1075,(R Z4770 u90 90),Z1075,Z1075⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z5437,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z6731 u18 18) u82 82),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,Z4888,Z1307,Z1307⟩,⟨(R Z2183 u108 108),(R (R Z5589 u38 38) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u44 Z3087 44),(R Z7085 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z659 79),Z4124,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1490,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1490,Z1490⟩,⟨(R u112 Z2494 112),(R (R Z5801 u38 38) u102 102),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R u63 Z3234 63),(R (R Z7219 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3462,(R Z7513 u88 88),(R u65 Z126 65)⟩,⟨Z922,(R (R Z4596 u38 38) u102 102),Z922,Z922⟩,⟨Z1808,Z5216,Z1808,Z1808⟩,⟨Z2755,(R (R Z6219 u18 18) u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z331 79),Z3686,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1154,Z4808,Z1154,Z1154⟩,⟨Z2108,Z5461,Z2108,Z2108⟩,⟨(R u113 Z2956 113),(R Z6804 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z484,Z3884,Z484,Z484⟩,⟨Z1382,(R Z4914 u76 76),Z1382,Z1382⟩,⟨(R Z2241 u111 111),(R (R Z5654 u38 38) u102 102),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3128 63),Z7131,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z697,(R (R Z4218 u38 38) u102 102),Z697,Z697⟩,⟨Z1513,(R (R Z5064 u38 38) u102 102),Z1513,Z1513⟩,⟨(R u113 Z2525 113),Z5823,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R (R Z7240 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 (R u112 Z3300 112) 127),(R (R Z7276 u18 18) u82 82),(R u1 Z8 1)⟩,⟨Z721,(R Z4372 u90 90),Z721,Z721⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5108 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z6003,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3547,(R Z7563 u88 88),(R u100 Z183 100)⟩,⟨Z976,Z4732,Z976,Z976⟩,⟨Z1913,Z5265,Z1913,Z1913⟩,⟨(R u127 Z2837 127),Z6458,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z376,Z3756,Z376,Z376⟩,⟨Z1202,(R (R Z4840 u38 38) u102 102),Z1202,Z1202⟩,⟨(R u44 Z2139 44),(R Z5509 u90 90),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3013 u90 90),(R (R Z6916 u18 18) u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z556 79),Z4026,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1408,(R Z4965 u76 76),Z1408,Z1408⟩,⟨Z2331,(R (R Z5719 u38 38) u102 102),Z2331,Z2331⟩,⟨Z3197,(R (R Z7186 u18 18) u82 82),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3372,(R Z7319 u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z747 79),(R (R Z4436 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5141,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),Z6131,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3613,(R Z7685 u116 116),(R u65 Z237 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z4754 u90 90),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2009,Z5312,Z2009,Z2009⟩,⟨Z2878,(R Z6619 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R Z405 u88 88),Z3826,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1285 u90 90),(R (R Z4871 u38 38) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2155,(R (R (R Z5551 u38 38) u90 90) u102 102),Z2155,Z2155⟩,⟨(R u127 Z3051 127),(R (R Z7046 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4085 u38 38) u76 76) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R (R Z5003 u38 38) u76 76) u102 102),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u112 Z2377 112),Z5751,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3220,(R (R (R Z7206 u18 18) u82 82) u88 88),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z88,Z3432,(R (R Z7498 u88 88) u116 116),Z88⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R Z4519 u38 38) u102 102),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1782,Z5172,Z1782,Z1782⟩,⟨(R u49 Z2719 49),(R (R Z6186 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3645,Z7832,(R u86 Z287 86)⟩,⟨(R u86 Z1122 86),Z4777,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u100 Z2062 100),Z5442,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u49 Z2920 49),(R (R Z6751 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3868,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1314 u18 18),Z4893,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2187,Z5607,Z2187,Z2187⟩,⟨Z3101,(R Z7091 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z676,Z4144,Z676,Z676⟩,⟨Z1495,(R Z5035 u76 76),Z1495,Z1495⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),(R (R Z5806 u38 38) u102 102),(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨(R u63 Z3239 63),(R (R Z7225 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3467,(R Z7518 u88 88),(R u65 Z130 65)⟩,⟨Z940,(R (R Z4604 u38 38) u102 102),Z940,Z940⟩,⟨(R u100 Z1851 100),(R Z5224 u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6227 u18 18) u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3694,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1171,(R Z4813 u90 90),Z1171,Z1171⟩,⟨Z2113,(R (R Z5474 u38 38) u102 102),Z2113,Z2113⟩,⟨Z2966,(R Z6881 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R Z507 u76 76),Z3943,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1392,(R (R Z4923 u76 76) u90 90),Z1392,Z1392⟩,⟨(R u44 Z2258 44),Z5662,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3151 127),Z7156,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z705,Z4248,Z705,Z705⟩,⟨Z1530,Z5072,Z1530,Z1530⟩,⟨(R u113 Z2529 113),Z5830,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,(R (R (R Z7245 u18 18) u82 82) u116 116),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,(R (R Z7281 u18 18) u82 82),(R u65 Z20 65)⟩,⟨(R u15 Z728 15),(R (R (R Z4385 u38 38) u90 90) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1628,Z5116,Z1628,Z1628⟩,⟨(R u113 Z2575 113),(R (R Z6034 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3564,Z7634,(R u1 Z199 1)⟩,⟨Z980,(R (R Z4737 u76 76) u90 90),Z980,Z980⟩,⟨(R Z1920 u102 102),(R (R Z5278 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2847 127),Z6499,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z380,Z3773,Z380,Z380⟩,⟨Z1238,Z4846,Z1238,Z1238⟩,⟨Z2143,(R Z5518 u90 90),Z2143,Z2143⟩,⟨(R Z3017 u90 90),(R Z6955 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u44 Z569 44),Z4042,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1412,(R (R Z4971 u76 76) u90 90),Z1412,Z1412⟩,⟨(R Z2344 u111 111),(R (R Z5724 u38 38) u102 102),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3201,(R (R Z7191 u18 18) u82 82),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3378,Z7397,(R u1 Z37 1)⟩,⟨(R u79 Z752 79),Z4458,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5147,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2658,Z6147,Z2658,Z2658⟩⟩,⟨⟨Z247,Z3617,Z7704,Z247⟩,⟨(R u86 Z1051 86),(R (R Z4759 u38 38) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2024 u111 111),(R (R (R Z5422 u38 38) u90 90) u102 102),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2884,(R Z6643 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z414 1),Z3831,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1291,Z4876,Z1291,Z1291⟩,⟨Z2169,(R (R (R Z5556 u38 38) u90 90) u102 102),Z2169,Z2169⟩,⟨(R u127 Z3062 127),(R (R Z7051 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4092 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1469,(R Z5010 u76 76),Z1469,Z1469⟩,⟨(R u112 Z2386 112),(R (R Z5791 u38 38) u102 102),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3224,(R (R (R Z7211 u18 18) u82 82) u88 88),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3437,(R Z7503 u88 88),(R u1 Z92 1)⟩,⟨Z811,Z4542,Z811,Z811⟩,⟨(R Z1788 u36 36),Z5178,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2733 113),(R (R Z6198 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3661,(R Z7852 u116 116),(R u15 Z302 15)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4783,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u112 (R u100 Z2073 100) 112),Z5449,(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨(R u49 Z2932 49),(R (R (R Z6761 u18 18) u82 82) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z465,Z3876,Z465,Z465⟩,⟨Z1362,Z4901,Z1362,Z1362⟩,⟨(R u44 Z2192 44),(R (R Z5620 u38 38) u102 102),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R Z3120 u108 108),Z7107,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z688,(R (R Z4156 u38 38) u102 102),Z688,Z688⟩,⟨Z1500,(R Z5044 u76 76),Z1500,Z1500⟩,⟨(R u49 Z2509 49),(R (R Z5814 u38 38) u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),(R (R Z7229 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z152,Z3506,(R Z7525 u88 88),Z152⟩,⟨Z950,(R (R Z4616 u38 38) u102 102),Z950,Z950⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5234 u90 90),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u86 Z2792 86),(R Z6353 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z349,Z3703,Z349,Z349⟩,⟨(R Z1179 u88 88),(R Z4819 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2121,(R (R Z5479 u38 38) u102 102),Z2121,Z2121⟩,⟨Z2981,(R (R Z6901 u18 18) u82 82),Z2981,Z2981⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3992,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1396,(R Z4929 u76 76),Z1396,Z1396⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R Z5675 u38 38) u102 102),(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨(R u127 Z3162 127),Z7169,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z709,(R (R Z4333 u38 38) u102 102),Z709,Z709⟩,⟨(R u86 Z1540 86),Z5091,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2533 113),Z5840,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),(R (R Z7250 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3325,(R (R (R Z7290 u18 18) u82 82) u116 116),(R u65 Z24 65)⟩,⟨(R u15 Z734 15),(R Z4390 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1644,Z5126,Z1644,Z1644⟩,⟨(R u49 Z2597 49),(R (R Z6102 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3575,Z7642,(R u1 Z212 1)⟩,⟨Z990,(R (R (R Z4742 u38 38) u76 76) u102 102),Z990,Z990⟩,⟨Z1978,(R (R Z5283 u38 38) u102 102),Z1978,Z1978⟩,⟨Z2855,Z6555,Z2855,Z2855⟩⟩,⟨⟨Z392,Z3795,Z392,Z392⟩,⟨Z1254,Z4852,Z1254,Z1254⟩,⟨(R u44 Z2147 44),(R Z5529 u90 90),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3025 63),(R (R Z7038 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4052 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1427,(R (R Z4977 u76 76) u90 90),Z1427,Z1427⟩,⟨Z2354,Z5732,Z2354,Z2354⟩,⟨Z3209,(R (R Z7198 u18 18) u82 82),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3394,(R (R Z7408 u88 88) u116 116),(R u1 Z44 1)⟩,⟨(R u15 Z759 15),Z4472,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5160 u38 38) u102 102),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2671 u36 36),(R (R Z6169 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3632,(R Z7730 u116 116),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1058 86),Z4765,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2029 u111 111),Z5431,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2906 u116 116),(R Z6703 u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3847,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1298,Z4883,Z1298,Z1298⟩,⟨Z2179,(R Z5569 u90 90),Z2179,Z2179⟩,⟨Z3073,(R Z7079 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z648 79),(R Z4114 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1479,(R (R (R Z5023 u38 38) u76 76) u102 102),Z1479,Z1479⟩,⟨(R Z2399 u102 102),(R (R Z5796 u38 38) u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3228,(R (R Z7215 u18 18) u82 82),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3455,(R Z7508 u88 88),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4592 u38 38) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1797 100),(R Z5208 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2744 113),(R (R Z6207 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3670,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1130,Z4802,Z1130,Z1130⟩,⟨Z2096,Z5456,Z2096,Z2096⟩,⟨(R u113 Z2947 113),(R Z6794 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z475,Z3880,Z475,Z475⟩,⟨Z1369,(R Z4906 u76 76),Z1369,Z1369⟩,⟨(R (R Z2236 u108 108) u111 111),Z5635,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3124,Z7116,Z3124,Z3124⟩⟩,⟨⟨Z692,Z4188,Z692,Z692⟩,⟨Z1506,(R Z5056 u76 76),Z1506,Z1506⟩,⟨(R u49 Z2515 49),Z5818,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),(R (R Z7236 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3521,(R Z7531 u88 88),(R Z165 u36 36)⟩,⟨Z961,Z4630,Z961,Z961⟩,⟨Z1885,Z5244,Z1885,Z1885⟩,⟨Z2806,(R Z6399 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z357,Z3729,Z357,Z357⟩,⟨Z1188,Z4827,Z1188,Z1188⟩,⟨Z2130,Z5491,Z2130,Z2130⟩,⟨Z2992,(R (R Z6907 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z519 15),Z4002,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1400,(R Z4936 u76 76),Z1400,Z1400⟩,⟨Z2316,Z5690,Z2316,Z2316⟩,⟨(R u127 Z3166 127),(R (R Z7176 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z713,Z4358,Z713,Z713⟩,⟨(R Z1549 u90 90),Z5097,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2537 113),Z5860,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3292 127),(R (R Z7255 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3297 127),(R (R Z7271 u18 18) u82 82),(R u1 Z5 1)⟩,⟨Z718,Z4367,Z718,Z718⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5103 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),(R Z5973 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3540,(R Z7545 u88 88),(R u100 Z177 100)⟩,⟨Z969,Z4686,Z969,Z969⟩,⟨(R Z1896 u38 38),(R (R Z5259 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2824 63),Z6415,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z369,Z3739,Z369,Z369⟩,⟨Z1199,Z4836,Z1199,Z1199⟩,⟨Z2136,Z5506,Z2136,Z2136⟩,⟨Z3005,(R (R Z6913 u18 18) u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z550 79),Z4018,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1405,(R (R (R Z4957 u38 38) u76 76) u102 102),Z1405,Z1405⟩,⟨Z2328,Z5706,Z2328,Z2328⟩,⟨Z3194,(R (R Z7182 u18 18) u82 82),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3353,(R Z7310 u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z743 79),(R Z4420 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1656 u88 88),Z5136,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2632 113),Z6119,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3593,Z7671,(R u65 Z227 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z4750 u76 76),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2004,Z5297,Z2004,Z2004⟩,⟨Z2871,Z6587,Z2871,Z2871⟩⟩,⟨⟨(R Z402 u88 88),Z3813,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1280,(R (R Z4868 u38 38) u102 102),Z1280,Z1280⟩,⟨(R u44 Z2152 44),(R Z5536 u90 90),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3045 127),(R (R Z7043 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4074 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z4990 u76 76),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2370 u38 38) u48 48),Z5741,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3216,(R (R (R Z7203 u18 18) u82 82) u88 88),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,(R Z7490 u88 88),(R u65 Z68 65)⟩,⟨(R u15 Z766 15),Z4512,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1753 100),Z5167,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2705 49),(R (R (R Z6178 u18 18) u82 82) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3641,Z7765,(R u86 Z281 86)⟩,⟨(R u86 Z1110 86),Z4771,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5438,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z6734 u88 88),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3863,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1309 u18 18),Z4889,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R Z2184 u108 108),(R (R Z5599 u38 38) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u44 Z3088 44),(R Z7086 u88 88),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4134 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1491,(R Z5030 u76 76),Z1491,Z1491⟩,⟨(R u112 Z2495 112),(R (R Z5802 u38 38) u102 102),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R u63 Z3235 63),(R (R Z7220 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3463,(R Z7514 u88 88),(R u65 Z127 65)⟩,⟨Z934,(R (R Z4598 u38 38) u102 102),Z934,Z934⟩,⟨Z1817,Z5219,Z1817,Z1817⟩,⟨Z2764,(R (R (R Z6222 u18 18) u82 82) u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z334 79),Z3688,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1155,Z4810,Z1155,Z1155⟩,⟨Z2109,Z5462,Z2109,Z2109⟩,⟨(R u113 Z2958 113),Z6822,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z492,Z3885,Z492,Z492⟩,⟨Z1388,(R Z4918 u76 76),Z1388,Z1388⟩,⟨(R u44 Z2245 44),Z5656,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3136 63),Z7133,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z702,(R (R Z4219 u38 38) u102 102),Z702,Z702⟩,⟨Z1516,Z5066,Z1516,Z1516⟩,⟨(R u113 Z2526 113),Z5825,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),(R (R Z7241 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3317,(R (R Z7277 u18 18) u82 82),(R u1 Z9 1)⟩,⟨Z722,(R Z4374 u90 90),Z722,Z722⟩,⟨Z1606,(R Z5109 u90 90),Z1606,Z1606⟩,⟨(R u49 Z2549 49),Z6007,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3551,(R (R Z7565 u88 88) u116 116),(R u100 Z186 100)⟩,⟨Z977,(R Z4733 u76 76),Z977,Z977⟩,⟨Z1917,Z5266,Z1917,Z1917⟩,⟨(R u127 Z2840 127),Z6470,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z377,Z3763,Z377,Z377⟩,⟨(R Z1205 u22 22),Z4842,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2140 44),(R Z5510 u90 90),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3014 u90 90),(R Z6947 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4030,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1409,(R (R Z4966 u76 76) u90 90),Z1409,Z1409⟩,⟨Z2340,(R (R Z5720 u38 38) u102 102),Z2340,Z2340⟩,⟨Z3198,(R (R Z7187 u18 18) u82 82),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3373,Z7332,(R u65 Z34 65)⟩,⟨(R u79 Z748 79),Z4440,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5142,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z6135,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3614,(R Z7686 u116 116),(R u65 Z238 65)⟩,⟨Z1023,Z4755,Z1023,Z1023⟩,⟨Z2013,(R Z5418 u90 90),Z2013,Z2013⟩,⟨Z2881,Z6622,Z2881,Z2881⟩⟩,⟨⟨Z406,Z3827,Z406,Z406⟩,⟨(R Z1286 u90 90),(R (R Z4873 u38 38) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2156,(R (R (R Z5552 u38 38) u90 90) u102 102),Z2156,Z2156⟩,⟨(R u127 Z3056 127),(R (R Z7047 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1447,(R Z5005 u76 76),Z1447,Z1447⟩,⟨(R u112 Z2378 112),Z5752,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3221,(R (R (R Z7207 u18 18) u82 82) u88 88),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3433,(R Z7499 u88 88),(R u1 Z89 1)⟩,⟨(R u79 Z792 79),(R (R Z4520 u38 38) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1783,Z5175,Z1783,Z1783⟩,⟨(R u113 Z2727 113),(R (R Z6190 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3647,Z7839,(R u86 Z290 86)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4778,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u100 Z2063 100),Z5443,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u49 Z2921 49),(R (R Z6752 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z455,Z3873,Z455,Z455⟩,⟨Z1341,Z4895,Z1341,Z1341⟩,⟨(R Z2188 u108 108),(R (R Z5617 u38 38) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3110,(R (R Z7092 u88 88) u116 116),Z3110,Z3110⟩⟩,⟨⟨Z677,(R (R Z4153 u38 38) u102 102),Z677,Z677⟩,⟨Z1496,(R Z5039 u76 76),Z1496,Z1496⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R (R Z5808 u38 38) u102 102),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨(R u63 Z3241 63),(R (R Z7226 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z139,Z3498,(R (R Z7519 u88 88) u116 116),Z139⟩,⟨Z941,(R (R Z4610 u38 38) u102 102),Z941,Z941⟩,⟨(R u100 Z1857 100),(R (R (R Z5226 u38 38) u90 90) u102 102),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6230 u18 18) u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3697,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1174,(R Z4814 u90 90),Z1174,Z1174⟩,⟨Z2115,(R (R Z5475 u38 38) u102 102),Z2115,Z2115⟩,⟨Z2976,(R (R Z6884 u18 18) u82 82),Z2976,Z2976⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z3974 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1393,(R Z4924 u76 76),Z1393,Z1393⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R Z5672 u38 38) u102 102),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u127 Z3152 127),Z7157,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z706,Z4252,Z706,Z706⟩,⟨(R u86 Z1534 86),(R Z5088 u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2530 113),Z5831,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),(R (R Z7246 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,(R (R Z7282 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z730 15),(R (R (R Z4386 u38 38) u90 90) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1629,(R (R Z5118 u38 38) u102 102),Z1629,Z1629⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6035 u18 18) u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3566,Z7635,(R u1 Z200 1)⟩,⟨Z987,(R Z4738 u76 76),Z987,Z987⟩,⟨(R Z1922 u102 102),(R (R Z5279 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2849 127),Z6535,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z383,Z3774,Z383,Z383⟩,⟨Z1239,Z4847,Z1239,Z1239⟩,⟨Z2144,(R Z5519 u90 90),Z2144,Z2144⟩,⟨Z3018,Z6975,Z3018,Z3018⟩⟩,⟨⟨(R u44 Z574 44),Z4044,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1413,(R (R Z4972 u76 76) u90 90),Z1413,Z1413⟩,⟨(R Z2345 u111 111),Z5726,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3202,(R (R Z7192 u18 18) u82 82),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3380,(R Z7399 u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z754 79),Z4464,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5157 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2665,Z6155,Z2665,Z2665⟩⟩,⟨⟨Z249,Z3618,(R Z7715 u116 116),Z249⟩,⟨(R u86 Z1052 86),Z4761,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2025 u111 111),(R Z5424 u90 90),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2885,Z6659,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z415 1),Z3832,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1292,Z4877,Z1292,Z1292⟩,⟨Z2170,(R (R (R Z5557 u38 38) u90 90) u102 102),Z2170,Z2170⟩,⟨(R u127 Z3063 127),(R (R Z7052 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4096 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1470,(R Z5011 u76 76),Z1470,Z1470⟩,⟨(R u112 Z2387 112),(R (R Z5793 u38 38) u102 102),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3225,(R (R (R (R Z7212 u18 18) u82 82) u88 88) u116 116),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3451,(R Z7504 u88 88),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4544,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1789 u36 36),Z5184,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2738 113),(R (R Z6199 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3663,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4799 u90 90),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u112 (R u100 Z2074 100) 112),Z5452,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨(R u113 Z2940 113),(R (R Z6762 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z471,Z3877,Z471,Z471⟩,⟨Z1363,Z4902,Z1363,Z1363⟩,⟨Z2230,(R (R Z5622 u38 38) u102 102),Z2230,Z2230⟩,⟨(R (R Z3121 u108 108) u116 116),Z7108,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z689,Z4164,Z689,Z689⟩,⟨Z1501,(R Z5046 u76 76),Z1501,Z1501⟩,⟨(R u49 Z2510 49),(R (R Z5815 u38 38) u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),(R (R Z7231 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z153,Z3510,(R Z7527 u88 88),Z153⟩,⟨Z951,(R (R Z4618 u38 38) u102 102),Z951,Z951⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z5236,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u86 Z2794 86),(R Z6354 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z353,Z3725,Z353,Z353⟩,⟨(R Z1180 u88 88),(R Z4820 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2122,(R (R Z5480 u38 38) u102 102),Z2122,Z2122⟩,⟨Z2984,(R (R (R Z6903 u18 18) u82 82) u88 88),Z2984,Z2984⟩⟩,⟨⟨Z512,(R Z3994 u90 90),Z512,Z512⟩,⟨Z1397,(R Z4932 u76 76),Z1397,Z1397⟩,⟨Z2295,(R (R Z5677 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R Z7170 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z710,(R (R Z4334 u38 38) u102 102),Z710,Z710⟩,⟨(R u86 Z1541 86),(R (R Z5093 u38 38) u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2534 113),Z5842,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),(R (R Z7251 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3326,(R (R (R Z7291 u18 18) u82 82) u116 116),(R u65 Z25 65)⟩,⟨(R u15 Z735 15),(R Z4396 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1645,Z5127,Z1645,Z1645⟩,⟨(R u49 Z2598 49),(R (R Z6103 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3578,Z7646,(R u1 Z213 1)⟩,⟨Z995,(R Z4743 u76 76),Z995,Z995⟩,⟨Z1993,(R (R Z5284 u38 38) u102 102),Z1993,Z1993⟩,⟨Z2859,(R Z6559 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z394,Z3799,Z394,Z394⟩,⟨Z1259,Z4853,Z1259,Z1259⟩,⟨(R u44 Z2148 44),(R Z5531 u90 90),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3030 63),(R (R (R Z7039 u18 18) u82 82) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4066 u76 76) u90 90),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1429,(R Z4980 u76 76),Z1429,Z1429⟩,⟨Z2355,Z5735,Z2355,Z2355⟩,⟨Z3210,(R (R (R Z7199 u18 18) u82 82) u116 116),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3395,(R Z7410 u88 88),(R u65 Z62 65)⟩,⟨(R u15 Z760 15),(R (R Z4478 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5162 u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2672 u36 36),(R (R Z6170 u18 18) u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3633,(R Z7731 u116 116),(R (R Z272 u22 22) u38 38)⟩,⟨Z1063,Z4766,Z1063,Z1063⟩,⟨Z2030,Z5432,Z2030,Z2030⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6714 u18 18) u82 82),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3848,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1300,Z4884,Z1300,Z1300⟩,⟨Z2180,(R Z5571 u90 90),Z2180,Z2180⟩,⟨(R u44 Z3074 44),(R Z7082 u88 88),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4116 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1480,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5797 u38 38) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3229,(R (R Z7216 u18 18) u82 82),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3456,(R (R Z7509 u88 88) u116 116),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4593 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1798 100),Z5211,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2745 113),(R (R Z6210 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3680,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1132,(R (R Z4804 u38 38) u102 102),Z1132,Z1132⟩,⟨Z2104,Z5457,Z2104,Z2104⟩,⟨(R u113 Z2952 113),(R Z6795 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z478,Z3881,Z478,Z478⟩,⟨Z1371,(R Z4910 u76 76),Z1371,Z1371⟩,⟨(R (R Z2237 u108 108) u111 111),Z5640,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u63 Z3125 63),Z7117,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z694,Z4194,Z694,Z694⟩,⟨Z1507,Z5058,Z1507,Z1507⟩,⟨(R u49 Z2518 49),Z5820,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),(R (R Z7237 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3524,(R (R Z7536 u88 88) u116 116),(R Z166 u36 36)⟩,⟨Z964,Z4648,Z964,Z964⟩,⟨Z1886,Z5245,Z1886,Z1886⟩,⟨(R u63 Z2808 63),Z6402,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z359,Z3733,Z359,Z359⟩,⟨Z1189,(R (R Z4829 u38 38) u102 102),Z1189,Z1189⟩,⟨Z2131,Z5493,Z2131,Z2131⟩,⟨Z2994,(R (R Z6908 u18 18) u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z524 15),Z4006,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1401,(R (R Z4952 u76 76) u90 90),Z1401,Z1401⟩,⟨Z2318,Z5692,Z2318,Z2318⟩,⟨Z3175,(R (R Z7177 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨Z714,Z4360,Z714,Z714⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5099,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),Z5872,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z7256 u18 18) u82 82),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 (R u112 Z3298 112) 127),(R (R Z7272 u18 18) u82 82),(R u1 Z6 1)⟩,⟨Z719,Z4368,Z719,Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5104 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),Z5995,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z179,Z3542,(R Z7553 u88 88),Z179⟩,⟨Z970,Z4688,Z970,Z970⟩,⟨Z1911,Z5260,Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z6423,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z372,Z3745,Z372,Z372⟩,⟨Z1200,Z4837,Z1200,Z1200⟩,⟨(R u44 Z2137 44),Z5507,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3008,(R (R (R Z6914 u18 18) u82 82) u116 116),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z551 79),Z4020,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1406,(R Z4963 u76 76),Z1406,Z1406⟩,⟨Z2329,(R (R Z5717 u38 38) u102 102),Z2329,Z2329⟩,⟨Z3195,(R (R Z7184 u18 18) u82 82),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3357,(R Z7312 u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z744 79),Z4424,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1657 u88 88),Z5137,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2633 113),Z6122,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3594,Z7672,(R u65 Z232 65)⟩,⟨(R (R Z1020 u82 82) u116 116),Z4751,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2006,Z5300,Z2006,Z2006⟩,⟨Z2872,(R Z6591 u116 116),Z2872,Z2872⟩⟩,⟨⟨(R Z403 u88 88),Z3817,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1282 u90 90),(R (R Z4869 u38 38) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2153,(R Z5539 u90 90),Z2153,Z2153⟩,⟨(R u127 Z3049 127),(R (R Z7044 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4076 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z4993 u38 38) u76 76) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2371 u48 48),Z5744,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3217,(R (R (R Z7204 u18 18) u82 82) u88 88),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3418,(R Z7491 u88 88),(R u65 Z70 65)⟩,⟨(R u79 Z786 79),(R (R Z4517 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1763 u102 102),Z5169,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2706 49),(R (R Z6182 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z284,Z3642,(R Z7766 u116 116),Z284⟩,⟨(R u86 Z1111 86),Z4773,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z5440,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨Z2912,(R (R Z6748 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z449 65),Z3864,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1310 u18 18),Z4891,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2185 u108 108),Z5605,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u44 Z3091 44),(R Z7087 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z669,(R Z4136 u90 90),Z669,Z669⟩,⟨Z1493,(R Z5031 u76 76),Z1493,Z1493⟩,⟨(R u112 Z2500 112),(R (R Z5804 u38 38) u102 102),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨(R u63 Z3237 63),(R (R Z7221 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3464,(R Z7515 u88 88),(R u65 Z128 65)⟩,⟨Z935,(R (R Z4600 u38 38) u102 102),Z935,Z935⟩,⟨(R u100 Z1845 100),Z5220,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R Z6223 u18 18) u82 82) u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3690,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1167,Z4811,Z1167,Z1167⟩,⟨Z2110,Z5463,Z2110,Z2110⟩,⟨Z2961,(R Z6866 u116 116),Z2961,Z2961⟩⟩,⟨⟨Z503,Z3886,Z503,Z503⟩,⟨Z1389,(R Z4919 u76 76),Z1389,Z1389⟩,⟨(R u44 Z2246 44),Z5660,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3137 63),Z7136,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z703,Z4232,Z703,Z703⟩,⟨Z1519,Z5070,Z1519,Z1519⟩,⟨(R u113 Z2527 113),Z5826,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),(R (R Z7242 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3318,(R (R Z7279 u18 18) u82 82),(R u1 Z18 1)⟩,⟨Z723,(R Z4376 u90 90),Z723,Z723⟩,⟨Z1617,(R Z5112 u90 90),Z1617,Z1617⟩,⟨(R u113 Z2572 113),Z6015,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3553,(R Z7566 u88 88),(R Z188 u76 76)⟩,⟨Z978,(R Z4734 u76 76),Z978,Z978⟩,⟨(R Z1918 u102 102),Z5267,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2841 127),(R Z6482 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z378,Z3765,Z378,Z378⟩,⟨Z1235,Z4843,Z1235,Z1235⟩,⟨Z2141,(R (R (R Z5512 u38 38) u90 90) u102 102),Z2141,Z2141⟩,⟨(R Z3015 u90 90),(R Z6948 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z562 u76 76),Z4038,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1410,(R (R Z4968 u76 76) u90 90),Z1410,Z1410⟩,⟨(R Z2342 u111 111),(R (R Z5722 u38 38) u102 102),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3199,(R (R (R Z7188 u18 18) u82 82) u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z35,Z3375,Z7352,Z35⟩,⟨(R u79 Z749 79),Z4444,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5145,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2645 u116 116),Z6139,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3615,Z7687,(R u65 Z239 65)⟩,⟨(R Z1046 u22 22),Z4756,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2015,(R Z5419 u90 90),Z2015,Z2015⟩,⟨Z2882,Z6631,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z408 1),Z3829,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1287,(R (R Z4874 u38 38) u102 102),Z1287,Z1287⟩,⟨Z2167,(R (R (R Z5553 u38 38) u90 90) u102 102),Z2167,Z2167⟩,⟨(R u127 Z3057 127),(R (R Z7049 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1452,(R Z5006 u76 76),Z1452,Z1452⟩,⟨Z2380,(R (R Z5789 u38 38) u102 102),Z2380,Z2380⟩,⟨Z3222,(R (R (R Z7208 u18 18) u82 82) u88 88),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3434,(R Z7501 u88 88),(R u1 Z90 1)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4534,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1786 u36 36),Z5176,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2731 113),(R (R Z6194 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3649,(R Z7840 u116 116),(R Z295 u102 102)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4781,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u112 Z2064 112),(R (R Z5445 u38 38) u102 102),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u49 Z2926 49),(R (R Z6753 u18 18) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,⟨Z1343,Z4896,Z1343,Z1343⟩,⟨Z2189,(R (R Z5618 u38 38) u102 102),Z2189,Z2189⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7094 u88 88),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z678,(R (R Z4154 u38 38) u102 102),Z678,Z678⟩,⟨Z1497,(R Z5040 u76 76),Z1497,Z1497⟩,⟨(R u112 (R Z2504 u111 111) 112),(R (R Z5809 u38 38) u102 102),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨(R u63 Z3242 63),(R (R Z7227 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z141,Z3501,(R Z7520 u88 88),Z141⟩,⟨Z948,(R (R Z4612 u38 38) u102 102),Z948,Z948⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z5228 u90 90),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u86 Z2783 86),(R (R Z6231 u18 18) u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u79 Z344 79),Z3699,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1176 u88 88),(R Z4815 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2116,(R (R Z5476 u38 38) u102 102),Z2116,Z2116⟩,⟨Z2977,(R Z6887 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3982,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1394,(R Z4926 u76 76),Z1394,Z1394⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R Z5673 u38 38) u102 102),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u127 Z3153 127),Z7159,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z707,Z4326,Z707,Z707⟩,⟨(R u86 Z1535 86),Z5089,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2531 113),Z5836,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),(R (R Z7247 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R (R (R Z7287 u18 18) u82 82) u116 116),(R u65 Z22 65)⟩,⟨(R u15 Z731 15),(R (R (R Z4387 u38 38) u90 90) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1630,Z5124,Z1630,Z1630⟩,⟨Z2594,Z6067,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z201 1),Z3572,Z7636,(R u1 Z201 1)⟩,⟨Z988,(R Z4739 u76 76),Z988,Z988⟩,⟨Z1923,(R (R Z5280 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u127 Z2850 127),Z6543,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z386,Z3793,Z386,Z386⟩,⟨Z1241,Z4848,Z1241,Z1241⟩,⟨Z2145,(R Z5520 u90 90),Z2145,Z2145⟩,⟨(R u63 Z3019 63),Z7015,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z579,Z4046,Z579,Z579⟩,⟨Z1414,(R (R Z4973 u76 76) u90 90),Z1414,Z1414⟩,⟨(R Z2347 u111 111),Z5729,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3203,(R (R Z7194 u18 18) u82 82),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3392,(R Z7402 u88 88),(R u1 Z40 1)⟩,⟨(R (R u79 Z757 79) u111 111),Z4468,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5158 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2668 u36 36),(R Z6159 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z258,Z3619,Z7716,Z258⟩,⟨(R u86 Z1053 86),Z4762,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2027 u111 111),(R Z5428 u90 90),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2888,(R Z6663 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z424 1),Z3842,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1294,Z4881,Z1294,Z1294⟩,⟨Z2171,(R (R (R Z5558 u38 38) u90 90) u102 102),Z2171,Z2171⟩,⟨Z3068,(R Z7054 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z646 79),(R Z4098 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1471,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1471,Z1471⟩,⟨(R u112 Z2390 112),(R (R Z5794 u38 38) u102 102),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3226,(R (R (R Z7213 u18 18) u82 82) u88 88),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3452,(R Z7505 u88 88),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4548,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1791,Z5190,Z1791,Z1791⟩,⟨(R u113 Z2739 113),(R (R Z6203 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3665,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z4800,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2083,Z5453,Z2083,Z2083⟩,⟨(R u113 Z2943 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z472,Z3878,Z472,Z472⟩,⟨Z1364,Z4903,Z1364,Z1364⟩,⟨Z2231,(R (R Z5623 u38 38) u102 102),Z2231,Z2231⟩,⟨(R (R Z3122 u108 108) u116 116),Z7112,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z690,Z4168,Z690,Z690⟩,⟨Z1503,(R Z5054 u76 76),Z1503,Z1503⟩,⟨(R u49 Z2511 49),(R (R Z5816 u38 38) u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),(R (R Z7232 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z158,Z3517,(R (R Z7528 u88 88) u116 116),Z158⟩,⟨Z952,(R (R Z4620 u38 38) u102 102),Z952,Z952⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R Z5238 u38 38) u102 102),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u86 Z2797 86),(R Z6355 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z354,Z3726,Z354,Z354⟩,⟨Z1181,(R Z4823 u90 90),Z1181,Z1181⟩,⟨Z2125,Z5486,Z2125,Z2125⟩,⟨Z2986,(R (R Z6904 u18 18) u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z513 15),(R Z3996 u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1398,(R Z4934 u76 76),Z1398,Z1398⟩,⟨Z2300,(R (R Z5678 u38 38) u102 102),Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R (R Z7173 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z711,(R (R Z4335 u38 38) u102 102),Z711,Z711⟩,⟨Z1542,Z5094,Z1542,Z1542⟩,⟨(R u113 Z2535 113),Z5850,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),(R (R Z7253 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,(R (R Z7292 u18 18) u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z737 15),(R Z4400 u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1653 u88 88),(R (R Z5129 u38 38) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2608 49),Z6107,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3579,Z7651,(R u65 Z221 65)⟩,⟨Z1004,(R Z4744 u76 76),Z1004,Z1004⟩,⟨Z2001,Z5285,Z2001,Z2001⟩,⟨Z2860,Z6571,Z2860,Z2860⟩⟩,⟨⟨Z397,Z3800,Z397,Z397⟩,⟨Z1273,Z4856,Z1273,Z1273⟩,⟨(R u44 Z2149 44),(R (R (R Z5533 u38 38) u90 90) u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3031 63),(R (R Z7040 u18 18) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4068 u76 76) u90 90),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1438,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1438,Z1438⟩,⟨Z2358,Z5736,Z2358,Z2358⟩,⟨Z3211,(R (R Z7200 u18 18) u82 82),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3397,Z7423,(R u65 Z63 65)⟩,⟨(R u15 Z761 15),(R (R Z4480 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1736 u36 36),(R (R Z5163 u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2673 u36 36),(R (R Z6171 u18 18) u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3635,(R Z7751 u116 116),(R (R Z273 u22 22) u38 38)⟩,⟨Z1065,Z4767,Z1065,Z1065⟩,⟨Z2040,(R (R Z5434 u38 38) u102 102),Z2040,Z2040⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6717 u88 88),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1301,Z4886,Z1301,Z1301⟩,⟨Z2181,(R Z5574 u90 90),Z2181,Z2181⟩,⟨(R u44 Z3079 44),(R Z7083 u88 88),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4118 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1481,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5799 u38 38) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),(R (R Z7217 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3458,(R Z7510 u88 88),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4594 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1799 100),(R (R Z5213 u38 38) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2750,(R (R Z6211 u18 18) u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z320 15),Z3682,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1150,Z4806,Z1150,Z1150⟩,⟨Z2105,Z5458,Z2105,Z2105⟩,⟨(R u113 Z2953 113),(R Z6796 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z481,Z3882,Z481,Z481⟩,⟨Z1375,(R (R (R Z4912 u38 38) u76 76) u102 102),Z1375,Z1375⟩,⟨(R (R Z2238 u108 108) u111 111),Z5650,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u63 Z3126 63),Z7118,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z695,Z4210,Z695,Z695⟩,⟨Z1510,(R Z5059 u90 90),Z1510,Z1510⟩,⟨(R u49 Z2520 49),Z5821,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3254 127),(R (R Z7238 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3525,(R Z7538 u88 88),(R Z167 u36 36)⟩,⟨Z965,Z4652,Z965,Z965⟩,⟨(R Z1892 u38 38),(R (R Z5249 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2811 63),Z6403,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z360,Z3735,Z360,Z360⟩,⟨Z1190,Z4831,Z1190,Z1190⟩,⟨Z2133,Z5496,Z2133,Z2133⟩,⟨Z2997,(R (R Z6909 u18 18) u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z529 15),Z4008,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1402,(R Z4953 u76 76),Z1402,Z1402⟩,⟨Z2319,Z5699,Z2319,Z2319⟩,⟨Z3177,(R (R Z7178 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨Z715,Z4364,Z715,Z715⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5100,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),Z5959,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3294 127),(R (R (R Z7262 u18 18) u82 82) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36617 ok36617)
