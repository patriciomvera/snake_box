import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s28498 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 93465468026888) (lf 57349)) (node (lf 3825541129) (lf 9150368766067990708240) (lf 3825541129) (lf 3825541129)) (node (lf 14698504331) (lf 9150449847353957941294) (lf 14698504331) (lf 14698504331)) (node (lf 16040911015) (lf 122607492284428) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957921293) (lf 3309923) (lf 118754504278028) (lf 24740957921293)) (node (lf 7583686701) (lf 9150566924451595370512) (lf 7583686701) (lf 7583686701)) (node (lf 120410953392339) (lf 1135026961187029044) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315731) (lf 882810541331480612) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108525670533) (lf 774711497837576227) (lf 7674728331454972461094) (lf 117108525670533)) (node (lf 31339772813353) (lf 8265123215508996046876) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 8043744292016778559552) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227553852) (lf 105015306682418) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1564823) (lf 1135020368882270286) (lf 972885278900027460) (lf 1564823)) (node (lf 1135012671898730668) (lf 6862972516317008347180) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 14832803997) (lf 8855446078252865290324) (lf 14832803997) (lf 14832803997)) (node (lf 3227907) (lf 111057922941002) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335431) (lf 3342661) (lf 972892974139195400) (lf 1335431)) (node (lf 102815948431499) (lf 7896026197850478526480) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028197556295) (lf 9298113871936450363438) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315742763) (lf 122609640030220) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892722831) (lf 3375481) (lf 828743702544842772) (lf 13892722831)) (node (lf 7583834129) (lf 6420241642551826022428) (lf 7583834129) (lf 7583834129)) (node (lf 48933972369477) (lf 136351656640566) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147507) (lf 105014367191076) (lf 8121147507) (lf 8121147507))) (node (node (lf 14564139157) (lf 107214061076526) (lf 7305739413381651562546) (lf 14564139157)) (node (lf 12953526441) (lf 9150359772062875484200) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867454570708) (lf 119860592590926) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1007711) (lf 1004410481660166204) (lf 1007711) (lf 1007711))) (node (node (lf 1368227) (lf 1080987068958376032) (lf 1368227) (lf 1368227)) (node (lf 8657575997) (lf 8043645201829859950636) (lf 8657575997) (lf 8657575997)) (node (lf 106389051217826615441096736) (lf 122606687084582) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3293453) (lf 990907373118521426) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 90166933094412) (lf 4630814725)) (node (lf 59926403964965) (lf 8043645186436697161744) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125265038) (lf 963870381587218484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449731119) (lf 1004393986301149204) (lf 7449731119) (lf 7449731119))) (node (node (lf 13959831694) (lf 3383707) (lf 7305676355290286866468) (lf 13959831694)) (node (lf 8929061901273685835922) (lf 100066027552796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785941) (lf 116560715481146) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710259417176) (lf 1004418176765280294) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 12550627475) (lf 864791188308672547) (lf 882806689282687032) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 7084387486198430908456) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029609626) (lf 123159932829786) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 1004421477313478724) (lf 2023647) (lf 2023647))) (node (node (lf 88859811120685952419553314) (lf 9297861653864642740240) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 8265123224305089069100) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 122607492284424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 12818677864) (lf 3490079) (lf 3490079)))) (node (node (node (lf 891803995751956615) (lf 3490139) (lf 972878680487821324) (lf 891803995751956615)) (node (lf 103365704237220) (lf 8265069165716397735952) (lf 103365704237220) (lf 103365704237220)) (node (lf 16174948497) (lf 14362001460) (lf 16174948497) (lf 16174948497)) (node (lf 7584161873) (lf 972858889748545556) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161436819) (lf 1008913528579162128) (lf 7674728330355460833316) (lf 14161436819)) (node (lf 31339772796967) (lf 119857237147676) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254355) (lf 117660629778496) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389615675) (lf 1004421475568648234) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730837) (lf 981891934036115520) (lf 7748515319844572790844) (lf 121508719730837)) (node (lf 68723839311917) (lf 138549740404776) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709890978005) (lf 8265105228598277226574) (lf 123709890978005) (lf 123709890978005)) (node (lf 8657838145) (lf 1004423676470984774) (lf 8657838145) (lf 8657838145))) (node (node (lf 2751782949) (lf 7822194185559232315408) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 7822239238048180518958) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 120952655151112) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 828752495148040200) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 90119) (lf 3350935) (lf 936849882931986440) (lf 90119)) (node (lf 101716168335525) (lf 864770297587728400) (lf 101716168335525) (lf 101716168335525)) (node (lf 14832771275) (lf 119858445107246) (lf 14832771275) (lf 14832771275)) (node (lf 66528037642343) (lf 107764957872140) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887652997285959254020) (lf 3228009) (lf 747678908983590932) (lf 9887652997285959254020)) (node (lf 4362461201) (lf 9298167898639304491024) (lf 4362461201) (lf 4362461201)) (node (lf 133604958691475) (lf 102266795671606) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712098005) (lf 1004411579561197604) (lf 16712098005) (lf 16712098005))) (node (node (lf 5838921751) (lf 11275624488) (lf 936839988938145830) (lf 5838921751)) (node (lf 66524279136297) (lf 6420241649148895789096) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769429) (lf 9298122889031309770816) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980599005) (lf 122607492759602) (lf 16980599005) (lf 16980599005))) (node (node (lf 999903581216882830) (lf 1080980466318344227) (lf 972888577166475338) (lf 999903581216882830)) (node (lf 1564735) (lf 8264925065921484406828) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 8265123247394833252438) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 972891875097378896) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3293511) (lf 120953259130888) (lf 1597587)) (node (lf 6862972516324592599178) (lf 9150404794865009737744) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644899552838074382) (lf 9298122879135705120814) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250187) (lf 122610311200780) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706439) (lf 3506553) (lf 7305793440084505690132) (lf 13892706439)) (node (lf 11216124835160998084624) (lf 6715398554930970476572) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 46734814781461) (lf 8265096208204882935862) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 1004396186532397094) (lf 16712130803) (lf 16712130803))) (node (node (lf 118759605059732) (lf 13087653934) (lf 936846586007912498) (lf 118759605059732)) (node (lf 1116998273120780456) (lf 7084333443002902364200) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 51133398278171) (lf 138552290541646) (lf 51133398278171) (lf 51133398278171)) (node (lf 909375) (lf 972880879981101116) (lf 909375) (lf 909375))) (node (node (lf 88255274378863047984037892) (lf 6198808649475800924176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 117659287601196) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709890961617) (lf 12817891336) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195157) (lf 115455969452114) (lf 3195157) (lf 3195157)))) (node (node (node (lf 107763146588293) (lf 3162451) (lf 91266444738572) (lf 107763146588293)) (node (lf 7315234853) (lf 9298023783451228373008) (lf 7315234853) (lf 7315234853)) (node (lf 53331750412305) (lf 1008908577555300404) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194287) (lf 846758100181942292) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 3539327) (lf 7305712384087305895972) (lf 1204243)) (node (lf 33538661834789) (lf 102265050841116) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510599237829) (lf 138550948364346) (lf 121510599237829) (lf 121510599237829)) (node (lf 113643749955258445145505848) (lf 1004423674323501094) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698373275) (lf 981891933365026870) (lf 7748569360841078079544) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 105564391079976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057755) (lf 131956428636256) (lf 68725987057755) (lf 68725987057755)) (node (lf 1827007) (lf 107759119622212) (lf 1827007) (lf 1827007))) (node (node (lf 100617059377319) (lf 6862945479326081286160) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940565910645915652) (lf 9298167914032467279916) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876163) (lf 107764957872136) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 90162369495048) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188972292462395396) (lf 3342685) (lf 891816085010481164) (lf 1188972292462395396)) (node (lf 3154468879) (lf 8043735258429244735504) (lf 3154468879) (lf 3154468879)) (node (lf 63227757764691) (lf 16912449588) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175186128) (lf 105013293416468) (lf 16175186128) (lf 16175186128))) (node (node (lf 46732801122323) (lf 878296495806578716) (lf 891802893152731172) (lf 46732801122323)) (node (lf 93696104730989123407855638) (lf 138548935098396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834326425623) (lf 136352327729216) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599019) (lf 105014769844266) (lf 16980599019) (lf 16980599019))) (node (node (lf 120958896808084) (lf 13826023502) (lf 891816087292264508) (lf 120958896808084)) (node (lf 68723570810909) (lf 8265096200508301541416) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053766869) (lf 8855419053356566134862) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050817) (lf 108858899685446) (lf 17249050817) (lf 17249050817))) (node (node (lf 3825541159) (lf 8855211853688846254096) (lf 3825541159) (lf 3825541159)) (node (lf 1035941177349128326) (lf 9150404811357684154414) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693637) (lf 12818677768) (lf 7315693637) (lf 7315693637)) (node (lf 3326257) (lf 765703198936973320) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 103361072824328) (lf 77978150488493595035746308)) (node (lf 12349415590) (lf 963849490866274320) (lf 12349415590) (lf 12349415590)) (node (lf 120960239354052) (lf 138550143057966) (lf 120960239354052) (lf 120960239354052)) (node (lf 13282196226605860044900) (lf 108858027065356) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5301739535) (lf 3195245) (lf 7748434233061047418900) (lf 5301739535)) (node (lf 3020234769) (lf 6346436651858344083484) (lf 3020234769) (lf 3020234769)) (node (lf 133605361344659) (lf 7896071254737473241142) (lf 133605361344659) (lf 133605361344659)) (node (lf 16711983317) (lf 1004417077119418404) (lf 16711983317) (lf 16711983317))) (node (node (lf 1761431) (lf 878304193461829676) (lf 990883184466690086) (lf 1761431)) (node (lf 66524816023593) (lf 7084324435803647606824) (lf 66524816023593) (lf 66524816023593)) (node (lf 1549304248956297300) (lf 9298140903429819285568) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 17249050813) (lf 1004418177973239864) (lf 17249050813) (lf 17249050813))) (node (node (lf 4362346513) (lf 1008923977362178134) (lf 4362346513) (lf 4362346513)) (node (lf 516143) (lf 11543150636) (lf 516143) (lf 516143)) (node (lf 778319) (lf 9150593984532266614870) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 114362027933776) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3260747) (lf 891794094777597964) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 7600896307069098344464) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858267791) (lf 8855446057362144362542) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016824881924623630630956) (lf 12818677772) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1140973581) (lf 3375485) (lf 7748542319452104507412) (lf 1140973581)) (node (lf 102816619585683) (lf 9297942725255005323292) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 8265123229802647207990) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 1004403883113906214) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959660571) (lf 1080971124630487086) (lf 7748479288848530505784) (lf 3959660571)) (node (lf 94902964506261946789871642) (lf 864783491727261736) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 104576584825608357357961242) (lf 131955623329876) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 891820491177246788) (lf 2105583) (lf 2105583))) (node (node (lf 125905692598437) (lf 6715317483540607893520) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 136350985551916) (lf 565315) (lf 565315)) (node (lf 1153045214564942032) (lf 81370235961352) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326229) (lf 122610042863704) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617319431) (lf 3490133) (lf 945849385739436044) (lf 2617319431)) (node (lf 33538124849165) (lf 119856431841296) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513271052884099088) (lf 927847081589604404) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040911023) (lf 891794096455729172) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 878297594512916496) (lf 7748461263454904713252) (lf 10134659219)) (node (lf 33538930286613) (lf 105563585773596) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564368533) (lf 9298113878533520130106) (lf 14564368533) (lf 14564368533)) (node (lf 17249018073) (lf 122606687453222) (lf 17249018073) (lf 17249018073))) (node (node (lf 51129237020685) (lf 13087752250) (lf 7969939296925250109496) (lf 51129237020685)) (node (lf 68723839311931) (lf 9150449844055423057960) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605853) (lf 138554572243056) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 122608700719172) (lf 8658067569) (lf 8658067569))) (node (node (lf 127004935774343) (lf 8855193839290336739344) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630279) (lf 927837185984856110) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 122608834625544) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 118753161478152) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2885787659) (lf 3440993) (lf 103361341259788) (lf 2885787659)) (node (lf 131403384971407) (lf 9298113855443775946768) (lf 131403384971407) (lf 131403384971407)) (node (lf 63228026216531) (lf 1008919572671742004) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 122605479493652) (lf 1990771) (lf 1990771))) (node (node (lf 10182981059645083369476) (lf 878304192388087836) (lf 972867686713983012) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 8265069172313467502620) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415315) (lf 8043708263219759530048) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315707) (lf 846774592856358962) (lf 16846315707) (lf 16846315707))) (node (node (lf 778267) (lf 15033720928) (lf 972880880585080892) (lf 778267)) (node (lf 103916399599773) (lf 8265123222106065813544) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103053766813) (lf 8265105231896812109908) (lf 139103053766813) (lf 139103053766813)) (node (lf 17248952545) (lf 1004418179181199434) (lf 17248952545) (lf 17248952545))) (node (node (lf 57728185999399) (lf 6715398548333900709904) (lf 57728185999399) (lf 57728185999399)) (node (lf 58829979639883) (lf 7896044228741662457902) (lf 58829979639883) (lf 58829979639883)) (node (lf 1876133) (lf 122605478772748) (lf 1876133) (lf 1876133)) (node (lf 3359031) (lf 909818389160312840) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 107759119400968) (lf 1335429)) (node (lf 90068884532266470469812234) (lf 1134986279256490000) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14765654212) (lf 7896161322331974303790) (lf 14765654212) (lf 14765654212)) (node (lf 13282196226605860044840) (lf 122609103093772) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5301985295) (lf 3285391) (lf 7674674278363839266836) (lf 5301985295)) (node (lf 7583670289) (lf 7600815248872875294748) (lf 7583670289) (lf 7583670289)) (node (lf 8929206032956583854226) (lf 9298023804341949300790) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 138555110080724) (lf 1004423674189283364) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 14429905047) (lf 1008913530458210348) (lf 846770195682263082) (lf 14429905047)) (node (lf 136902151184567) (lf 7895981175048344272936) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885015) (lf 9150666030031676768320) (lf 16711885015) (lf 16711885015)) (node (lf 1056887) (lf 105015709335608) (lf 1056887) (lf 1056887))) (node (node (lf 319523) (lf 1135024766928781398) (lf 319523) (lf 319523)) (node (lf 1564847) (lf 7822239236948668891180) (lf 1564847) (lf 1564847)) (node (lf 1827023) (lf 9298240000213807661152) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 114356457824336) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3440975) (lf 846766893925957644) (lf 2483134469)) (node (lf 3020251149) (lf 9150422809263519252496) (lf 3020251149) (lf 3020251149)) (node (lf 131405532684431) (lf 9298276001523035996206) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788193594314358828) (lf 738671709124853780) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5435957257) (lf 3473789) (lf 81371109064724) (lf 5435957257)) (node (lf 837769598262853778) (lf 954848888547082268) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14564368595) (lf 7896071256936496496698) (lf 14564368595) (lf 14564368595)) (node (lf 16577650871) (lf 1004410480183771174) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 1597492) (lf 7674728341350577111096) (lf 10537361555)) (node (lf 103916399648939) (lf 1134999473396023336) (lf 103916399648939) (lf 103916399648939)) (node (lf 120410684874907) (lf 123159664394326) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 1004413780731969604) (lf 2056431) (lf 2056431))) (node (node (lf 1026913085091496068) (lf 7895909104260166680592) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1614019) (lf 9150539918246993887276) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 105014500835336) (lf 876647) (lf 876647)) (node (lf 3522845) (lf 120953259155548) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3211609) (lf 882806686598234124) (lf 13355835527)) (node (lf 103915460059301) (lf 138548129792016) (lf 103915460059301) (lf 103915460059301)) (node (lf 132506252353743) (lf 1080969471201902644) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946281) (lf 936830092729516052) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 13087408144) (lf 7231970443788607258660) (lf 12013723795)) (node (lf 11363464596172608782372) (lf 8855301932278463594524) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14295802005) (lf 9298140900131284402234) (lf 14295802005) (lf 14295802005)) (node (lf 2056315) (lf 1004410480452206634) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280076) (lf 12885450816) (lf 972878681830260792) (lf 85837127663781805736280076)) (node (lf 35738221977645) (lf 117659019165736) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718556701) (lf 8265096221399022469198) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034785) (lf 1004417079401119814) (lf 8658034785) (lf 8658034785))) (node (node (lf 8486285992611741450374) (lf 6715389541134645952528) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027664488512300269574) (lf 1080959575597154350) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925283) (lf 114355585286152) (lf 1925283) (lf 1925283)) (node (lf 3162411) (lf 747678904554258440) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13624270987) (lf 3539297) (lf 972885277557686284) (lf 13624270987)) (node (lf 1071961176664227982) (lf 9150548910053085855760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102157552558725185994768402) (lf 1008922871206674484) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056435) (lf 1004396186398179364) (lf 2056435) (lf 2056435))) (node (node (lf 117108525670547) (lf 981891931620196380) (lf 7674674288259443916838) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 9150539909450900865052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 8265096213702441074752) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 936846585403932722) (lf 2072701) (lf 2072701))) (node (node (lf 1269903) (lf 16913031292) (lf 7969885260326791331908) (lf 1269903)) (node (lf 139101174472877) (lf 9298167911833444024360) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980386013) (lf 8265123246295321624660) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 111063493050442) (lf 3162371) (lf 3162371))) (node (node (lf 7046766629) (lf 7822203192758487072784) (lf 7046766629) (lf 7046766629)) (node (lf 12175328513094792527882) (lf 105564793733166) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7047274567) (lf 91265840758796) (lf 7047274567) (lf 7047274567)) (node (lf 3522871) (lf 990883183660941320) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90117) (lf 3440955) (lf 97863514603528) (lf 90117)) (node (lf 7046897705) (lf 9297942718657935556624) (lf 7046897705) (lf 7046897705)) (node (lf 129207314800843) (lf 113261375242286) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781959) (lf 105015708942348) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887580933094851559428) (lf 3342691) (lf 7248609292) (lf 9887580933094851559428)) (node (lf 4362461225) (lf 9298140877041540218896) (lf 4362461225) (lf 4362461225)) (node (lf 133605092925651) (lf 1080987063388209204) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315699) (lf 882795693293994020) (lf 16846315699) (lf 16846315699))) (node (node (lf 954848892909928580) (lf 774711499381112872) (lf 7969876236634862157862) (lf 954848892909928580)) (node (lf 66524279136309) (lf 9298140883638609985564) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348821) (lf 8265105220901695832128) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020102025499227422780) (lf 97863514972210) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1826967) (lf 963886881576763476) (lf 107759388131396) (lf 1826967)) (node (lf 1135012671898730652) (lf 7084333445201925619756) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103053717661) (lf 9150593983432754987092) (lf 139103053717661) (lf 139103053717661)) (node (lf 3252619) (lf 122609103372362) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597575) (lf 3162439) (lf 115455700910088) (lf 1597575)) (node (lf 129205167038635) (lf 8043600150440423374864) (lf 129205167038635) (lf 129205167038635)) (node (lf 43435743043599) (lf 8265105211006091182126) (lf 43435743043599) (lf 43435743043599)) (node (lf 7181262891) (lf 118753631862796) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745222795) (lf 3408249) (lf 7231970434992514236436) (lf 11745222795)) (node (lf 11216124835161132335144) (lf 94568469331996) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 48933972369429) (lf 138550679928886) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 90167202013220) (lf 8121147479) (lf 8121147479))) (node (node (lf 12349259924) (lf 878301994572759086) (lf 7674674294856513683506) (lf 12349259924)) (node (lf 136902151184553) (lf 9297933724652820332584) (lf 136902151184553) (lf 136902151184553)) (node (lf 1794139) (lf 123159127523406) (lf 1794139) (lf 1794139)) (node (lf 1007679) (lf 909830485197799484) (lf 1007679) (lf 1007679))) (node (node (lf 1400995) (lf 1117015865977405536) (lf 1400995) (lf 1400995)) (node (lf 96718788228421268288241696) (lf 8855301941074556616748) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106390194929471084095537184) (lf 105014501302310) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326221) (lf 1004423677276291154) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074183301) (lf 3211601) (lf 90167201529868) (lf 11074183301)) (node (lf 59926403964941) (lf 8265006115321614434320) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 981884780365135924) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 1004396185324437524) (lf 16175194347) (lf 16175194347))) (node (node (lf 13959831694) (lf 3408255) (lf 7748398213060121411620) (lf 13959831694)) (node (lf 33538930286643) (lf 7822239228152575868956) (lf 33538930286643) (lf 33538930286643)) (node (lf 14295916741) (lf 123157785346106) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070710259417144) (lf 1004421475300212774) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698111123) (lf 864791188510081078) (lf 7453376419664914595896) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 102265856147496) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 131956025983066) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 990899676537126980) (lf 2023615) (lf 2023615))) (node (node (lf 88859811084653856798556166) (lf 6346436645261274316816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1459221260487139394) (lf 8855419034664868462636) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1892581) (lf 105015708942344) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 7248609375) (lf 3522847) (lf 3522847)))) (node (node (node (lf 22541129293831) (lf 3539291) (lf 101162049536012) (lf 22541129293831)) (node (lf 12617883812) (lf 9150512881256066826256) (lf 12617883812) (lf 12617883812)) (node (lf 1080987069898670224) (lf 15033172020) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225898279995991999184976) (lf 1004421474092253204) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7748434236364146507923) (lf 1080971122617221136) (lf 7748515306650433257508) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 123155772080156) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587159) (lf 119859653066816) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255332443) (lf 1004423674591936554) (lf 8255332443) (lf 8255332443))) (node (node (lf 103364630364308) (lf 1008913531800387648) (lf 882808888037507132) (lf 103364630364308)) (node (lf 68723839311901) (lf 7822347321140702724136) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101305051) (lf 8855401038958056620110) (lf 15101305051) (lf 15101305051)) (node (lf 17249050873) (lf 108864469794886) (lf 17249050873) (lf 17249050873))) (node (node (lf 31338833174565) (lf 7895981161854204739600) (lf 31338833174565) (lf 31338833174565)) (node (lf 118211393151111) (lf 7896026214343152943150) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315726437) (lf 122610311200776) (lf 7315726437) (lf 7315726437)) (node (lf 3522863) (lf 936838887815544840) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155655) (lf 3375425) (lf 972878680487821320) (lf 155655)) (node (lf 101166412513444) (lf 9664102416) (lf 101166412513444) (lf 101166412513444)) (node (lf 14832722117) (lf 123156980039726) (lf 14832722117) (lf 14832722117)) (node (lf 62129454243881) (lf 107758515421196) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9887652997286160605188) (lf 3309929) (lf 7305676346494193844244) (lf 9887652997286160605188)) (node (lf 7583834159) (lf 9150666003643397701648) (lf 7583834159) (lf 7583834159)) (node (lf 133605361377491) (lf 105565330604086) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980533461) (lf 909832139095752740) (lf 16980533461) (lf 16980533461))) (node (node (lf 1237139) (lf 13087604776) (lf 945847188192903206) (lf 1237139)) (node (lf 35737953542185) (lf 774711498374479912) (lf 35737953542185) (lf 35737953542185)) (node (lf 12691900407449987498068) (lf 8265123235300205346880) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16980598973) (lf 1004406083345154104) (lf 16980598973) (lf 16980598973))) (node (node (lf 2214830097) (lf 1117009268907638868) (lf 118754504409176) (lf 2214830097)) (node (lf 532543) (lf 8855220876281263800364) (lf 532543) (lf 532543)) (node (lf 794719) (lf 9150566962934502342742) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 1004421478118785104) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 7248609288) (lf 7158066364012550996100)) (node (lf 8633913991695816810658) (lf 9297978747454954586128) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 114912858300615) (lf 8265123225404600696878) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250155) (lf 12818645004) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892968591) (lf 3539321) (lf 7674728321559367811092) (lf 13892968591)) (node (lf 1466419) (lf 6862972507520915324956) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 9298113876334496874550) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130791) (lf 860285396503117862) (lf 16712130791) (lf 16712130791))) (node (node (lf 14497022102) (lf 927848737299611694) (lf 936846586276347954) (lf 14497022102)) (node (lf 1531963) (lf 95668786282536) (lf 1531963) (lf 1531963)) (node (lf 67626072694859) (lf 117661971955796) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138689183988937637950) (lf 1004421476776607804) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88255274414891845003001860) (lf 6346382602065745772560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140750441922748) (lf 119858310889516) (lf 140750441922748) (lf 140750441922748)) (node (lf 141302345441489) (lf 6375440392) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227925) (lf 122609640243282) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3227987) (lf 91266713174028) (lf 1105927)) (node (lf 4094009357) (lf 113259361976336) (lf 4094009357) (lf 4094009357)) (node (lf 62127843434513) (lf 1080966172666970164) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943823) (lf 1004406080929234964) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422724115) (lf 1597475) (lf 7748434241857140441124) (lf 3422724115)) (node (lf 33538661834773) (lf 8264979100320919928860) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832836821) (lf 7896134307331279798330) (lf 14832836821) (lf 14832836821)) (node (lf 13872528070709319761976) (lf 105014501376038) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 8043618171440365453450) (lf 1008913531129298998) (lf 7969930289725995352120) (lf 8043618171440365453450)) (node (lf 1548349) (lf 7822284270745919422504) (lf 1548349) (lf 1548349)) (node (lf 53332555816989) (lf 136354475212896) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445859000902036996286) (lf 122608700686404) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 96218610196615) (lf 7084306408210998558736) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953940565910645915652) (lf 819750793317351470) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876131) (lf 107758515421192) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 91262015340552) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188972292932182022) (lf 3318163) (lf 945859281344233484) (lf 1188972292932182022)) (node (lf 91277957943849737030778894) (lf 8265096187314162008080) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 47834460741651) (lf 954876376337989684) (lf 47834460741651) (lf 47834460741651)) (node (lf 140753663541456) (lf 81370840555540) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 46732801187861) (lf 878297595318222876) (lf 936838889426518052) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 7822347314543632957468) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 138551351017536) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599003) (lf 122606955888682) (lf 16980599003) (lf 16980599003))) (node (node (lf 270359) (lf 14228676692) (lf 7748542341442337062972) (lf 270359)) (node (lf 106115557187757) (lf 8855392010868080934952) (lf 106115557187757) (lf 106115557187757)) (node (lf 121510733455517) (lf 9298140911126400680014) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249018097) (lf 122608834936902) (lf 17249018097) (lf 17249018097))) (node (node (lf 2751782921) (lf 9150359758868735950864) (lf 2751782921) (lf 2751782921)) (node (lf 1035945575395639430) (lf 9297978763947629002798) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 14966161416) (lf 7315693605) (lf 7315693605)) (node (lf 3375413) (lf 828753594659684360) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 103361341259784) (lf 1106053)) (node (lf 12349415588) (lf 981863889644191760) (lf 12349415588) (lf 12349415588)) (node (lf 13960298692) (lf 8265069182209072152622) (lf 13960298692) (lf 13960298692)) (node (lf 108807751488355205487820840) (lf 122608834625548) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3154239499) (lf 3244397) (lf 7231952420594004721684) (lf 3154239499)) (node (lf 7583670313) (lf 756690502795198492) (lf 7583670313) (lf 7583670313)) (node (lf 8929206034056162730178) (lf 8265006136212335362102) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980418773) (lf 1004418176631062564) (lf 16980418773) (lf 16980418773))) (node (node (lf 12282159251) (lf 11544059948) (lf 91266713714726) (lf 12282159251)) (node (lf 11511308769138242388008) (lf 94569274638376) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 123709622509781) (lf 8855446067257749012544) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304224522429) (lf 972882535221231672) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6509830161) (lf 1080981565829988387) (lf 6509830161) (lf 6509830161)) (node (lf 1581247) (lf 954857684640104492) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 9298167937122211463254) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 114356189388880) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 945837291111350284) (lf 2483101701)) (node (lf 1417261) (lf 7896044212248988041232) (lf 1417261) (lf 1417261)) (node (lf 131405532717255) (lf 9150593962542034059310) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429734148749317144620) (lf 7248535564) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1140957193) (lf 3391869) (lf 936830093333495828) (lf 1140957193)) (node (lf 133603213631667) (lf 837755296490618908) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544200349672429731908) (lf 9298140897932261146678) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16577880247) (lf 860290894061338662) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107144219) (lf 1116999921649516590) (lf 846777891995222072) (lf 6107144219)) (node (lf 94905178124558541550665770) (lf 11274715176) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733439179) (lf 136353669906516) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105567) (lf 891820484734795844) (lf 2105567) (lf 2105567))) (node (node (lf 774711505958748292) (lf 7084252365015470014480) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 581699) (lf 138550008840236) (lf 581699) (lf 581699)) (node (lf 1153045214564909264) (lf 122605478772744) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375389) (lf 118754504335448) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 972870983906312204) (lf 4764803079)) (node (lf 59927477723173) (lf 123154966773776) (lf 59927477723173) (lf 59927477723173)) (node (lf 15101206735) (lf 954868679756480564) (lf 15101206735) (lf 15101206735)) (node (lf 16040714415) (lf 1004411578487455764) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403094675) (lf 107212047810576) (lf 7969822192339821985828) (lf 10403094675)) (node (lf 31339638464533) (lf 7822284264148849655836) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832804037) (lf 8043744288718243676218) (lf 14832804037) (lf 14832804037)) (node (lf 17249018041) (lf 1004400584847409194) (lf 17249018041) (lf 17249018041))) (node (node (lf 51131384569869) (lf 963877535123947578) (lf 8117513249515194957880) (lf 51131384569869)) (node (lf 33539064504349) (lf 9298023796645367906344) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057749) (lf 138555109113976) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067553) (lf 909835989198389318) (lf 8658067553) (lf 8658067553))) (node (node (lf 100617059360903) (lf 9150341744470226436112) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834057990151) (lf 954858784151732270) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892515) (lf 111063492804616) (lf 1892515) (lf 1892515)) (node (lf 3227943) (lf 6979420168) (lf 3227943) (lf 3227943)))) (node (node (node (lf 5033271307) (lf 3473761) (lf 891820483057057804) (lf 5033271307)) (node (lf 855780147877691534) (lf 8043744265628499492880) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 50033618214931) (lf 1080977167783411764) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332435) (lf 860278799299035172) (lf 8255332435) (lf 8255332435))) (node (node (lf 83418980840616371454885892) (lf 13087506460) (lf 990882084955062308) (lf 83418980840616371454885892)) (node (lf 7010591510958326464662) (lf 7896161312436369653788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 8265069192104676802624) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 1004406082942500914) (lf 16846250203) (lf 16846250203))) (node (node (lf 188431) (lf 15033983072) (lf 972880880853516348) (lf 188431)) (node (lf 139100906021037) (lf 8855419032465845207080) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101305045) (lf 8855401042256591503444) (lf 15101305045) (lf 15101305045)) (node (lf 17248952513) (lf 1004421477716131914) (lf 17248952513) (lf 17248952513))) (node (node (lf 57727112241161) (lf 6862972500923845558288) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829174300683) (lf 8264979110216524578862) (lf 58829174300683) (lf 58829174300683)) (node (lf 15369543845) (lf 105014366601228) (lf 15369543845) (lf 15369543845)) (node (lf 3408183) (lf 936839987327189000) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 972886377069330440) (lf 1597573)) (node (lf 102816082665643) (lf 7084369458605781860368) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535523139655) (lf 8043735274921919152174) (lf 44535523139655) (lf 44535523139655)) (node (lf 1925227) (lf 114355585286156) (lf 1925227) (lf 1925227))) (node (node (lf 9731956875) (lf 3457393) (lf 7748461254658811691028) (lf 9731956875)) (node (lf 4362412049) (lf 7822176177757792567324) (lf 4362412049) (lf 4362412049)) (node (lf 8929206034056095482002) (lf 116560447045686) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136355684057300) (lf 105014367158308) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 12416376981) (lf 1080958476085461027) (lf 7674728333653995716650) (lf 12416376981)) (node (lf 12416639145) (lf 8043555127638289121320) (lf 12416639145) (lf 12416639145)) (node (lf 15101272277) (lf 9298276011418640646208) (lf 15101272277) (lf 15101272277)) (node (lf 1056863) (lf 122607895380024) (lf 1056863) (lf 1056863))) (node (node (lf 352291) (lf 1008926176385433690) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 7822257251347178405932) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 14965792776) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 122609506025552) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 891802890870751244) (lf 4630618117)) (node (lf 7315234859) (lf 9297996761853464100880) (lf 7315234859) (lf 7315234859)) (node (lf 8781650092566125297862) (lf 864791188308672564) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 1004392886789505044) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 3506557) (lf 6789149506826970382372) (lf 5436088337)) (node (lf 1089973376620322978) (lf 1080949679992504348) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 119311307530389) (lf 8265006138411358617658) (lf 119311307530389) (lf 119311307530389)) (node (lf 9150697582724241866934) (lf 1004411579695415334) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361547) (lf 116561319460916) (lf 7748515317645549535288) (lf 10537361547)) (node (lf 103916399648923) (lf 7084369471799921393704) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675210) (lf 131955757547606) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056415) (lf 936856481008582724) (lf 2056415) (lf 2056415))) (node (node (lf 1026915284114751620) (lf 8264843985735028801552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 9298113870836938735660) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 122606686879752) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 122610311299164) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 891813885987192844) (lf 11208417415)) (node (lf 103365704237220) (lf 7822347307946563190800) (lf 103365704237220) (lf 103365704237220)) (node (lf 132505178595473) (lf 1135012667535654964) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695761) (lf 1004417076045676564) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161207443) (lf 963877532305375248) (lf 7305757420083579682852) (lf 14161207443)) (node (lf 11363464596172608782356) (lf 9298023790048298139676) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8117540287063797563540) (lf 9298167921729048674362) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389615731) (lf 891817740988891178) (lf 8389615731) (lf 8389615731))) (node (node (lf 103914386186389) (lf 13087801408) (lf 101162318364728) (lf 103914386186389)) (node (lf 35738221977629) (lf 123156577386536) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839492374438441861204) (lf 8855392031758801862734) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658034753) (lf 1004418178912763974) (lf 8658034753) (lf 8658034753))) (node (node (lf 8486322021408760414342) (lf 6862963493724590800912) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736546106338197510) (lf 1135002771930906670) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1990851) (lf 122609505796104) (lf 1990851) (lf 1990851)) (node (lf 3195179) (lf 828743699054886920) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11476885643) (lf 3162467) (lf 107759387836428) (lf 11476885643)) (node (lf 3154485289) (lf 9298122862643030704144) (lf 3154485289) (lf 3154485289)) (node (lf 102158438002440724053245970) (lf 1135023662652096564) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990867) (lf 1004400584444756004) (lf 1990867) (lf 1990867))) (node (node (lf 10537312389) (lf 1008913529384468508) (lf 828753597881057318) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 9298113862040845713436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 8855392024062220468288) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732019293) (lf 1004418177570586674) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1564827) (lf 954876383787122766) (lf 936856481612562500) (lf 1564827)) (node (lf 139101174472861) (lf 9150666016837537234984) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101304989) (lf 8855419056655101018196) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 111057654505546) (lf 3187075) (lf 3187075))) (node (node (lf 31338833158153) (lf 7895990169053459496976) (lf 31338833158153) (lf 31338833158153)) (node (lf 12175328519691862294538) (lf 7896071250339426730030) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7047274535) (lf 122606686879756) (lf 7047274535) (lf 7047274535)) (node (lf 3277113) (lf 91266444738568) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 846777889042399240) (lf 286725)) (node (lf 7046766601) (lf 819734300642934800) (lf 7046766601) (lf 7046766601)) (node (lf 8634058124478159274122) (lf 116559910174766) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781927) (lf 122607894986764) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652990688889487364) (lf 3178857) (lf 7305649324896429572116) (lf 9887652990688889487364)) (node (lf 3154452497) (lf 8855446040869469945872) (lf 3154452497) (lf 3154452497)) (node (lf 133605361361107) (lf 1135030259721961524) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 1004410480049553444) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 878296496611885096) (lf 882796793409601574) (lf 1237015)) (node (lf 35737953558569) (lf 9298167905236374257692) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426882133) (lf 8855401031261475225664) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852675792889672121417788) (lf 122607492726834) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564815) (lf 981901280086278228) (lf 7969903275824812474438) (lf 1564815)) (node (lf 1135011022429847708) (lf 95669054717996) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16980353181) (lf 9298167936022699835476) (lf 16980353181) (lf 16980353181)) (node (lf 3285391) (lf 945870277333106768) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 3227975) (lf 118754235842568) (lf 1204363)) (node (lf 102816082649227) (lf 8264961079325340647440) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929465358) (lf 8855401021365870575662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 122610042732556) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706443) (lf 3424633) (lf 7305757411287486660628) (lf 13892706443)) (node (lf 11216124825265393434640) (lf 9297933718055750565916) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 51132995625029) (lf 8265069186607118663734) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 122606553235492) (lf 8121147447) (lf 8121147447))) (node (node (lf 14496743572) (lf 878304193596047406) (lf 7748461271151486107698) (lf 14496743572)) (node (lf 16711688377) (lf 783718697629237288) (lf 16711688377) (lf 16711688377)) (node (lf 51133398278219) (lf 131955220676686) (lf 51133398278219) (lf 51133398278219)) (node (lf 974943) (lf 1004413780195098684) (lf 974943) (lf 974943))) (node (node (lf 1466531) (lf 1135030264486920288) (lf 1466531) (lf 1466531)) (node (lf 141300197728441) (lf 113261241024556) (lf 141300197728441) (lf 141300197728441)) (node (lf 106390194929471084095471648) (lf 105015977697340) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3457297) (lf 115461539561554) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 828753594659684364) (lf 13221666949)) (node (lf 4094009381) (lf 8855301925681393827856) (lf 4094009381) (lf 4094009381)) (node (lf 1712209) (lf 864793387331960884) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 1004400583371014164) (lf 16175194343) (lf 16175194343))) (node (node (lf 13959831694) (lf 3441023) (lf 7969759141945038684196) (lf 13959831694)) (node (lf 31339638579237) (lf 9297978754052024352796) (lf 31339638579237) (lf 31339638579237)) (node (lf 117112149942421) (lf 131953878499386) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259286072) (lf 990896932522786854) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12550627467) (lf 878307492667850806) (lf 7748542339243313807416) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 8264979106917989695528) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 136354072559706) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 1004423676336767044) (lf 1958111) (lf 1958111))) (node (node (lf 88859811120682653817520134) (lf 6420223621556246741008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1459212463387459588) (lf 9298140892434703007788) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1925349) (lf 122607894986760) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 14966161512) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188959098322862084) (lf 3178845) (lf 101162317971468) (lf 1188959098322862084)) (node (lf 1433647) (lf 9298086833846011674640) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 16107044916) (lf 1728595) (lf 1728595)) (node (lf 140753663541456) (lf 990873288258060308) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1220629) (lf 1116999919636250640) (lf 7453376408669798318116) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 131951865233436) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 123158187999296) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255266907) (lf 105014769811498) (lf 8255266907) (lf 8255266907))) (node (node (lf 120956816408724) (lf 1116999922857476160) (lf 7453376421863937851452) (lf 120956816408724)) (node (lf 33538661785629) (lf 7896161319033439420456) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103322218715) (lf 9298122896727891165262) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050865) (lf 122608834904134) (lf 17249050865) (lf 17249050865))) (node (node (lf 22542605918217) (lf 8043555114444149587984) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575865442498) (lf 8264961095818015064110) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047258181) (lf 12818645000) (lf 7047258181) (lf 7047258181)) (node (lf 3211569) (lf 972867685371379720) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286727) (lf 3408193) (lf 101162049536008) (lf 286727)) (node (lf 11342758052) (lf 927820693310439440) (lf 11342758052) (lf 11342758052)) (node (lf 14832771269) (lf 131953073193006) (lf 14832771269) (lf 14832771269)) (node (lf 66527500754985) (lf 122608700391436) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1171471) (lf 3342697) (lf 7748398204264028389396) (lf 1171471)) (node (lf 7583686673) (lf 9298239956233342550032) (lf 7583686673) (lf 7583686673)) (node (lf 120410953375891) (lf 7600923349557583544374) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980582629) (lf 909817291058266148) (lf 16980582629) (lf 16980582629))) (node (node (lf 1237127) (lf 954855485616750627) (lf 972868785957175334) (lf 1237127)) (node (lf 66524816023605) (lf 6715389554328785485864) (lf 66524816023605) (lf 66524816023605)) (node (lf 1549291054346977364) (lf 8855419045659984740416) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 139105067049149) (lf 1004410481391730744) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 4362346525) (lf 981902379597906006) (lf 4362346525) (lf 4362346525)) (node (lf 516155) (lf 9150368781461153497132) (lf 516155) (lf 516155)) (node (lf 778331) (lf 9298140915524447191126) (lf 778331) (lf 778331)) (node (lf 3350935) (lf 990906273606893648) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3195211) (lf 738671705165299724) (lf 1089541)) (node (lf 8633859947400709554314) (lf 7084387473004291375120) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131405666967755) (lf 8855419035764380090414) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 6980100108) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 7748515297854340235284) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 95667980976156) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076821) (lf 8043744286519220420662) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130775) (lf 1004400584578973734) (lf 16712130775) (lf 16712130775))) (node (node (lf 14497022100) (lf 963877534318641198) (lf 990889781536456754) (lf 14497022100)) (node (lf 33539064487979) (lf 8855220874082240544808) (lf 33539064487979) (lf 33539064487979)) (node (lf 50033349713947) (lf 119860995244116) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105595) (lf 122608163815484) (lf 2105595) (lf 2105595))) (node (node (lf 88255274414894044026257412) (lf 6420169578360718196752) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441922744) (lf 123156845821996) (lf 140750441922744) (lf 140750441922744)) (node (lf 1013431976714764496) (lf 14965374984) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277077) (lf 990910671653404760) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3277139) (lf 846770192460890124) (lf 1006706695)) (node (lf 7315365933) (lf 116557896908816) (lf 7315365933) (lf 7315365933)) (node (lf 62128917192721) (lf 1135009369000722484) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943791) (lf 882786897200971796) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570207763) (lf 123158389325859) (lf 7231952429390097743908) (lf 5570207763)) (node (lf 29140480991253) (lf 8855274910680699322396) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510599237781) (lf 8265069188806141919290) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130777) (lf 122606687420454) (lf 16712130777) (lf 16712130777))) (node (node (lf 1286173) (lf 1135014320695902262) (lf 936849884542795832) (lf 1286173)) (node (lf 35738222026805) (lf 8043645199630836695080) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605909) (lf 138553498501216) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105473) (lf 107764958199876) (lf 2105473) (lf 2105473))) (node (node (lf 127005338443943) (lf 92368640737296) (lf 127005338443943) (lf 127005338443943)) (node (lf 14295801989) (lf 864786790262145070) (lf 14295801989) (lf 14295801989)) (node (lf 1925351) (lf 122608700391432) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 101158827950088) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1188972292932182020) (lf 3375457) (lf 972880879511109644) (lf 1188972292932182020)) (node (lf 96218744414351) (lf 8855391997673941401616) (lf 96218744414351) (lf 96218744414351)) (node (lf 63228026200147) (lf 963883575726948404) (lf 63228026200147) (lf 63228026200147)) (node (lf 140753663541456) (lf 122605479460884) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10182836931262867980292) (lf 107212853116956) (lf 945846088949710884) (lf 10182836931262867980292)) (node (lf 93696104730988573316399126) (lf 7896134290838605381660) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215052822) (lf 7822347334334842257472) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980598971) (lf 860288695843356722) (lf 16980598971) (lf 16980598971))) (node (node (lf 778273) (lf 14362894422) (lf 7969903270327254335548) (lf 778273)) (node (lf 106115557187741) (lf 8265105207707556298792) (lf 106115557187741) (lf 106115557187741)) (node (lf 16980353243) (lf 9150593980134220103758) (lf 16980353243) (lf 16980353243)) (node (lf 17249018081) (lf 936859779543466058) (lf 17249018081) (lf 17249018081))) (node (node (lf 7046766631) (lf 9297933711458680799248) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 102266258800686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6778560549) (lf 105013292728332) (lf 6778560549) (lf 6778560549)) (node (lf 3424565) (lf 846767993437601800) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 936856480001851400) (lf 1138821)) (node (lf 1400875) (lf 1008885487811067920) (lf 1400875) (lf 1400875)) (node (lf 14765654218) (lf 8855364992568851546158) (lf 14765654218) (lf 14765654218)) (node (lf 13282160193960349040680) (lf 111063492804620) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5301723147) (lf 3309933) (lf 7305739396888977145876) (lf 5301723147)) (node (lf 4362444817) (lf 7084306414808068325404) (lf 4362444817) (lf 4362444817)) (node (lf 8043744303020015894674) (lf 8855301946572114755638) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135043461781422292) (lf 1004421475165995044) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 14429642899) (lf 13087637548) (lf 7305739408983605051434) (lf 14429642899)) (node (lf 106115288719529) (lf 7600833269868454576168) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564384981) (lf 9150593972437638709312) (lf 14564384981) (lf 14564384981)) (node (lf 16980353213) (lf 1004421476508172344) (lf 16980353213) (lf 16980353213))) (node (node (lf 6510092321) (lf 1080981571400237142) (lf 6510092321) (lf 6510092321)) (node (lf 1564859) (lf 981879282806980652) (lf 1564859) (lf 1564859)) (node (lf 1827035) (lf 9298167939321234718810) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 122609505992784) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 765702099425329164) (lf 4630585349)) (node (lf 3020251173) (lf 8264979093723850162192) (lf 3020251173) (lf 3020251173)) (node (lf 113813078204559) (lf 9298167915131978907694) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314407980) (lf 14966161420) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 44531361882121) (lf 3416479) (lf 936830093601931284) (lf 44531361882121)) (node (lf 133602945163411) (lf 864776894657495068) (lf 133602945163411) (lf 133602945163411)) (node (lf 12544200349672429731860) (lf 105565599039546) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16577781975) (lf 1004406082137194534) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959644179) (lf 1135014320159031342) (lf 846777892263657528) (lf 3959644179)) (node (lf 94905178124558541550665754) (lf 1008898681950601256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139091) (lf 138552693194836) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105535) (lf 1004411581708681284) (lf 2105535) (lf 2105535))) (node (node (lf 1026915284316102818) (lf 85771570872336) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 614467) (lf 7896161321232462676012) (lf 614467) (lf 614467)) (node (lf 843877) (lf 105014366601224) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 122610042896472) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 93465736462348) (lf 4765048839)) (node (lf 59926403915789) (lf 131951059927056) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948559) (lf 963875879145439284) (lf 16174948559) (lf 16174948559)) (node (lf 8855513644349823500462) (lf 909808494965243924) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013707411) (lf 819744752043212816) (lf 828752498369429540) (lf 12013707411)) (node (lf 33538661720085) (lf 8043645193033766928412) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330671253) (lf 8265105217603160948794) (lf 121510330671253) (lf 121510330671253)) (node (lf 16711884985) (lf 1004403883382341674) (lf 16711884985) (lf 16711884985))) (node (node (lf 85835946946058649289785356) (lf 1135014320964337722) (lf 8117540271112959230008) (lf 85835946946058649289785356)) (node (lf 68723570860085) (lf 113260972589096) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555767837) (lf 7896161339924160348238) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067521) (lf 1004413780866187334) (lf 8658067521) (lf 8658067521))) (node (node (lf 6715398561535624495238) (lf 6420241635954756255760) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 56630687883271) (lf 963865983540690990) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990891) (lf 122609103093768) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 7247855624) (lf 3309863) (lf 3309863)))) (node (node (node (lf 5033517067) (lf 3490145) (lf 936856480001851404) (lf 5033517067)) (node (lf 1071961176664260774) (lf 8265105194513416765456) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 63228026183699) (lf 963886874261880884) (lf 63228026183699) (lf 63228026183699)) (node (lf 7718199347) (lf 1004393987374891044) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312403) (lf 954870333855924252) (lf 765703203097755686) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 8043735265026314502172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 9150512907644345892928) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 1004410480989077554) (lf 16846119099) (lf 16846119099))) (node (node (lf 86441664369572614215221262) (lf 16107724912) (lf 103361341620284) (lf 86441664369572614215221262)) (node (lf 139100906021021) (lf 9298140890235679752232) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103322218709) (lf 9150548947436481200212) (lf 139103322218709) (lf 139103322218709)) (node (lf 17248821441) (lf 990902975072010314) (lf 17248821441) (lf 17248821441))) (node (node (lf 3825541157) (lf 7084333429808762830864) (lf 3825541157) (lf 3825541157)) (node (lf 12175328519692063694914) (lf 9150422825756193669166) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1892455) (lf 122606552645644) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 945847186716147720) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 972888576092618760) (lf 1138823)) (node (lf 96218878664843) (lf 100065222246416) (lf 96218878664843) (lf 96218878664843)) (node (lf 61028331806795) (lf 8265096203806836424750) (lf 61028331806795) (lf 61028331806795)) (node (lf 8255283307) (lf 122609505796108) (lf 8255283307) (lf 8255283307))) (node (node (lf 9731956871) (lf 3482023) (lf 8117396136133673811988) (lf 9731956871)) (node (lf 7583834153) (lf 8264898035527627112476) (lf 7583834153) (lf 7583834153)) (node (lf 1744981) (lf 123157516910646) (lf 1744981) (lf 1744981)) (node (lf 138554707312852) (lf 90166933577764) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 14563860629) (lf 1080971124496269356) (lf 972870985248866346) (lf 14563860629)) (node (lf 136901614297257) (lf 8264916056523206393896) (lf 136901614297257) (lf 136901614297257)) (node (lf 16711885013) (lf 116562057658446) (lf 16711885013) (lf 16711885013)) (node (lf 1007735) (lf 105015709368376) (lf 1007735) (lf 1007735))) (node (node (lf 417827) (lf 1117012567442522202) (lf 417827) (lf 417827)) (node (lf 4362575929) (lf 105564659515436) (lf 4362575929) (lf 4362575929)) (node (lf 53332555800657) (lf 14965792780) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244301) (lf 972892974609006674) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3490127) (lf 945846087204503564) (lf 2483200005)) (node (lf 33538124898341) (lf 105562780467216) (lf 33538124898341) (lf 33538124898341)) (node (lf 8191291231262545068174) (lf 12214255668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 860278798225293332) (lf 7584211023) (lf 7584211023))) (node (node (lf 82209907356971112272592904) (lf 3539325) (lf 7674593222366639472676) (lf 82209907356971112272592904)) (node (lf 1089971177395601554) (lf 1134992876326256668) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510330785989) (lf 8855301948771138011194) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 909832139229970470) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 123158389325876) (lf 7969876246530466807864) (lf 12550643867)) (node (lf 103916399583387) (lf 100066832859176) (lf 103916399583387) (lf 103916399583387)) (node (lf 8191345281055680184474) (lf 136353804124246) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 1004417079266902084) (lf 2056383) (lf 2056383))) (node (node (lf 1368103) (lf 8855139796094808195088) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 8043744281021662281772) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 105014769303560) (lf 942187) (lf 942187)) (node (lf 3408159) (lf 120953527591004) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 936849882931986444) (lf 13355901063)) (node (lf 11611226276) (lf 7896134284241535614992) (lf 11611226276) (lf 11611226276)) (node (lf 16175079633) (lf 13825065012) (lf 16175079633) (lf 16175079633)) (node (lf 7584194665) (lf 945837291984273428) (lf 7584194665) (lf 7584194665))) (node (node (lf 12013756563) (lf 981891930814890000) (lf 846766897147379748) (lf 12013756563)) (node (lf 11363446580124630417428) (lf 113260167282716) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1761367) (lf 113262583201856) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 1004411579963850794) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506572230805) (lf 927848738507571264) (lf 7305793462074738245692) (lf 121506572230805)) (node (lf 68723839311925) (lf 131952670539816) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839366271999406669852) (lf 9298113889528636407886) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8657969249) (lf 1004421477447696454) (lf 8657969249) (lf 8657969249))) (node (node (lf 8486322024707295297670) (lf 7084324422609508073488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504384708614) (lf 7084369475098456277038) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990819) (lf 122609640030216) (lf 1990819) (lf 1990819)) (node (lf 3309867) (lf 81370839941128) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13624369291) (lf 3195235) (lf 972886377069330444) (lf 13624369291)) (node (lf 4362461229) (lf 8265123208911926280208) (lf 4362461229) (lf 4362461229)) (node (lf 102158438020455122562727954) (lf 1008923970718318644) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990835) (lf 1004403882979688484) (lf 1990835) (lf 1990835))) (node (node (lf 14295474325) (lf 1116999920441557020) (lf 846767996390572070) (lf 14295474325)) (node (lf 1515577) (lf 8043744272225569259548) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 9150539929242110165056) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926889492573) (lf 1004421476105519154) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1826971) (lf 963883583041880142) (lf 936856481880997956) (lf 1826971)) (node (lf 139100905906333) (lf 783720896652492844) (lf 139100905906333) (lf 139100905906333)) (node (lf 139103322218653) (lf 9150566961834990714964) (lf 139103322218653) (lf 139103322218653)) (node (lf 3195139) (lf 122609103339594) (lf 3195139) (lf 3195139))) (node (node (lf 57728185999397) (lf 8264925050528321617936) (lf 57728185999397) (lf 57728185999397)) (node (lf 14698537163) (lf 8265006131814288850990) (lf 14698537163) (lf 14698537163)) (node (lf 6912794663) (lf 105014769303564) (lf 6912794663) (lf 6912794663)) (node (lf 3326265) (lf 91266713174024) (lf 3326265) (lf 3326265)))))) (node (node (node (node (node (lf 548869) (lf 3522875) (lf 882806686598234120) (lf 548869)) (node (lf 57728185999369) (lf 837748699420852240) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027415749) (lf 117659421818926) (lf 14027415749) (lf 14027415749)) (node (lf 15503777959) (lf 122608163454988) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652997286160605194) (lf 3211625) (lf 7748371182666264117268) (lf 9887652997286160605194)) (node (lf 7583686697) (lf 9150593946049359642640) (lf 7583686697) (lf 7583686697)) (node (lf 120410819158163) (lf 7084387493895012302902) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980582643) (lf 891817740586237988) (lf 16980582643) (lf 16980582643))) (node (node (lf 3691175943) (lf 107213658423336) (lf 7969903258232626429990) (lf 3691175943)) (node (lf 66524816023607) (lf 9298239962830412316700) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769431) (lf 9150548936441364922432) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020102025498287898684) (lf 97863783407666) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1826959) (lf 1008922877850550356) (lf 972886378411655238) (lf 1826959)) (node (lf 1135012671898615964) (lf 7822203208151649861676) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 9298167940976811344028) (lf 9298239993616737894484) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3293443) (lf 1004418179583852624) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3260743) (lf 118754504278024) (lf 1597579)) (node (lf 129205167022219) (lf 8855256889685120040976) (lf 129205167022219) (lf 129205167022219)) (node (lf 100949364644900102929432590) (lf 9150548926545760272430) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 120952655151116) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222791) (lf 3449251) (lf 7748479269057321205780) (lf 11745222791)) (node (lf 11216124835161132302352) (lf 783712100559470620) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 51132995624981) (lf 8043735279319965663286) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 860280998456541222) (lf 7986667575) (lf 7986667575))) (node (node (lf 118759605059732) (lf 878307492130979886) (lf 7674728338052042227762) (lf 118759605059732)) (node (lf 16711622825) (lf 6715398561528040243240) (lf 16711622825) (lf 16711622825)) (node (lf 67626206978131) (lf 136353267253326) (lf 67626206978131) (lf 67626206978131)) (node (lf 909407) (lf 1004418178241675324) (lf 909407) (lf 909407))) (node (node (lf 1351717) (lf 1117024662070427760) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 116559775957036) (lf 106115624304824) (lf 106115624304824)) (node (lf 106390194929471083827036192) (lf 122608834625599) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3490065) (lf 122609640210514) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221798021) (lf 3293521) (lf 846767993437601804) (lf 13221798021)) (node (lf 3020201997) (lf 9150449830861283524624) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192783) (lf 12482723892) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 1004403881905946644) (lf 16175194319) (lf 16175194319))) (node (node (lf 1704081) (lf 3506559) (lf 765702103854563364) (lf 1704081)) (node (lf 31339638579221) (lf 7084387479601361141788) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295916693) (lf 136351925076026) (lf 14295916693) (lf 14295916693)) (node (lf 13872496543862660726840) (lf 990883183862710310) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14698111115) (lf 13087719478) (lf 7969903268128231079992) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 8855274917277769089064) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555817045) (lf 138553095848026) (lf 53332555817045) (lf 53332555817045)) (node (lf 1958079) (lf 107764958167108) (lf 1958079) (lf 1958079))) (node (node (lf 88859811120685952352403462) (lf 756683905725431824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1459221259480481796) (lf 8855446056262632734764) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990885) (lf 122608163454984) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 81365202731016) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740061023700435124228) (lf 3277149) (lf 882808885621522444) (lf 9740061023700435124228)) (node (lf 3154468903) (lf 7896161305839299887120) (lf 3154468903) (lf 3154468903)) (node (lf 50033618231379) (lf 16643981364) (lf 50033618231379) (lf 50033618231379)) (node (lf 17181843694) (lf 1004423673115541524) (lf 17181843694) (lf 17181843694))) (node (node (lf 29139004465171) (lf 1135014318145765392) (lf 7969885242734605287460) (lf 29139004465171)) (node (lf 93696104730989123407855654) (lf 136349911810076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426781003847) (lf 131954281152576) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255135803) (lf 122606955855914) (lf 8255135803) (lf 8255135803))) (node (node (lf 120958896808090) (lf 1135014321366990912) (lf 7748524327043827548220) (lf 120958896808090)) (node (lf 68723570810925) (lf 8043735271623384268840) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832853205) (lf 8265123242996786741326) (lf 14832853205) (lf 14832853205)) (node (lf 17249050849) (lf 108864469827654) (lf 17249050849) (lf 17249050849))) (node (node (lf 57727112241189) (lf 8264916043329066860560) (lf 57727112241189) (lf 57727112241189)) (node (lf 963883583311200390) (lf 8855256906177794457646) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047258149) (lf 14966128648) (lf 7047258149) (lf 7047258149)) (node (lf 3244337) (lf 90166933094408) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 972880879511109640) (lf 155659)) (node (lf 101166412513444) (lf 954842291477315600) (lf 101166412513444) (lf 101166412513444)) (node (lf 120960239354052) (lf 136351119769646) (lf 120960239354052) (lf 120960239354052)) (node (lf 66528037642281) (lf 108864469516300) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3154255887) (lf 3178861) (lf 7305712375291212873748) (lf 3154255887)) (node (lf 4362444841) (lf 9298275985030361579536) (lf 4362444841) (lf 4362444841)) (node (lf 133605092909203) (lf 7822284278442500816950) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980582613) (lf 936838888822538276) (lf 16980582613) (lf 16980582613))) (node (node (lf 1499287) (lf 107213926858796) (lf 972868786225610790) (lf 1499287)) (node (lf 66524279119913) (lf 6862963506918730334248) (lf 66524279119913) (lf 66524279119913)) (node (lf 1549304248486510676) (lf 9150566950839874437184) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 17249050845) (lf 1004411580903374904) (lf 17249050845) (lf 17249050845))) (node (node (lf 6509830173) (lf 1008923975214694486) (lf 6509830173) (lf 6509830173)) (node (lf 516151) (lf 9297942734051098345516) (lf 516151) (lf 516151)) (node (lf 778327) (lf 8855446079352376918102) (lf 778327) (lf 778327)) (node (lf 3178761) (lf 1004423677142073424) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3244363) (lf 828743699054886924) (lf 872488965)) (node (lf 8633913990596238000266) (lf 102264245534736) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967751) (lf 9298140893534214635566) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314408036) (lf 14966128652) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1187857) (lf 3219847) (lf 7453376399873705295892) (lf 1187857)) (node (lf 63225878454323) (lf 7822203199355556839452) (lf 63225878454323) (lf 63225878454323)) (node (lf 48933972254741) (lf 8265105215404137693238) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 860288695038050342) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 1008913530592428078) (lf 7305757431078695960632) (lf 1269787)) (node (lf 67623924949019) (lf 819747494782468136) (lf 67623924949019) (lf 67623924949019)) (node (lf 104575551798932480008470554) (lf 123159530176596) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105591) (lf 103361341546556) (lf 2105591) (lf 2105591))) (node (node (lf 95119098552453) (lf 702640710196887568) (lf 95119098552453) (lf 95119098552453)) (node (lf 1597507) (lf 131952938975276) (lf 1597507) (lf 1597507)) (node (lf 1153045214564942040) (lf 105013292728328) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293461) (lf 1004423677678944344) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1543577607) (lf 3424597) (lf 891806189405683724) (lf 1543577607)) (node (lf 7315234829) (lf 117657408552976) (lf 7315234829) (lf 7315234829)) (node (lf 1513271053890756686) (lf 12885426228) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16040911055) (lf 1004410478975811604) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570453523) (lf 878287698908119056) (lf 7305739405685070168100) (lf 5570453523)) (node (lf 33538930286629) (lf 9297996768450533867548) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564368581) (lf 8265096210403906191418) (lf 14564368581) (lf 14564368581)) (node (lf 16712130745) (lf 105014501408806) (lf 16712130745) (lf 16712130745))) (node (node (lf 33537050976269) (lf 878307492936286266) (lf 936849884811231288) (lf 33537050976269)) (node (lf 35738222026781) (lf 8855301938875533361192) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398294557) (lf 136355548954736) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067577) (lf 107759388057668) (lf 8658067577) (lf 8658067577))) (node (node (lf 100616656707719) (lf 8043537100045640073232) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026937276495052932) (lf 11677368366) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990887) (lf 108864469516296) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 103358119641096) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1138699) (lf 3408225) (lf 103361072824332) (lf 1138699)) (node (lf 131403384971431) (lf 9150539902853831098384) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033483997203) (lf 981897974504865844) (lf 50033483997203) (lf 50033483997203)) (node (lf 17181843664) (lf 81371108990996) (lf 17181843664) (lf 17181843664))) (node (node (lf 10182981046450943836164) (lf 878301993364799516) (lf 972867686445547556) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 8043708243428550230044) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 7896134310629814681664) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315739) (lf 1004403883919212594) (lf 16846315739) (lf 16846315739))) (node (node (lf 221207) (lf 14631329882) (lf 945859283089244220) (lf 221207)) (node (lf 139101174472891) (lf 8855401018067335692328) (lf 139101174472891) (lf 139101174472891)) (node (lf 14832853149) (lf 9298167932724164952142) (lf 14832853149) (lf 14832853149)) (node (lf 17249018049) (lf 1004417079669555274) (lf 17249018049) (lf 17249018049))) (node (node (lf 31338833174537) (lf 783705503489703952) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 7822257252446690033710) (lf 1663051) (lf 1663051)) (node (lf 1876165) (lf 81370235961356) (lf 1876165) (lf 1876165)) (node (lf 3522869) (lf 882796790993436680) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 972885277557686280) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 1080943082922737680) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14765605060) (lf 9150512897748741242926) (lf 14765605060) (lf 14765605060)) (node (lf 13282196222757368004648) (lf 111057050353676) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5301723143) (lf 3342701) (lf 7453313349478921994260) (lf 5301723143)) (node (lf 7583834157) (lf 92369446043676) (lf 7583834157) (lf 7583834157)) (node (lf 8929188018558074372242) (lf 9150449851752004452406) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 138555110080740) (lf 990882084351082532) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 12282159239) (lf 1008900885470511148) (lf 7748461266753439596586) (lf 12282159239)) (node (lf 12953526455) (lf 7822194198753371848744) (lf 12953526455) (lf 12953526455)) (node (lf 15101272279) (lf 9298167925027583557696) (lf 15101272279) (lf 15101272279)) (node (lf 1153060609606779068) (lf 990893079467360312) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 303139) (lf 1117010368419266646) (lf 303139) (lf 303139)) (node (lf 1564855) (lf 100067101294636) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 9298239996915272777818) (lf 1827031) (lf 1827031)) (node (lf 3326217) (lf 114362027966544) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 828752495148040204) (lf 1409392645)) (node (lf 4094009387) (lf 8855274904083629555728) (lf 4094009387) (lf 4094009387)) (node (lf 131405532717199) (lf 9150666020136072118318) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788191944845590572) (lf 860277698713649172) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5435957261) (lf 3441021) (lf 990873288862040084) (lf 5435957261)) (node (lf 133603213598867) (lf 10469408796) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510599237843) (lf 7822284280641524072506) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577781943) (lf 882810541465698342) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107389979) (lf 107215269134388) (lf 7305793459875714990136) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 1080956277062271016) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439131) (lf 119861129461846) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056439) (lf 909834883244310596) (lf 2056439) (lf 2056439))) (node (node (lf 8412490009117514285188) (lf 7822122127965194256400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 8265096202707324796972) (lf 680003) (lf 680003)) (node (lf 876645) (lf 122606552645640) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 120959097700444) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3178841) (lf 846777889042399244) (lf 11208351879)) (node (lf 59927477723149) (lf 136349106503696) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027448465) (lf 1008911876090232884) (lf 14027448465) (lf 14027448465)) (node (lf 1974385) (lf 1004413777510744084) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 878301992559493136) (lf 828752498637864996) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 8265006121918684200988) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14832803989) (lf 8265123232001670463546) (lf 14832803989) (lf 14832803989)) (node (lf 1153058410315055288) (lf 882810541734133802) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85837127663781805736280084) (lf 12885426211) (lf 972878681561825336) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 116559507521576) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057693) (lf 8043735292514105196622) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034801) (lf 936857580520210502) (lf 8658034801) (lf 8658034801))) (node (node (lf 8486322024707362447522) (lf 774698304234946576) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027736550504854511682) (lf 1008901980485484590) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925315) (lf 114362027737096) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 738671705165299720) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11476787339) (lf 3514795) (lf 945863679390810124) (lf 11476787339)) (node (lf 1071961176664260750) (lf 8855401004873196158992) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020456222141603906) (lf 981901273039798324) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023667) (lf 860280998322323492) (lf 2023667) (lf 2023667))) (node (node (lf 14295408787) (lf 963877533110681628) (lf 8117369124431514189862) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 8265096193911231774748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 8043735284817523802176) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298289549712696230074) (lf 1004411580500721714) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269911) (lf 16644595832) (lf 7674737355146901635140) (lf 1269911)) (node (lf 106115557073053) (lf 9150593959243499175976) (lf 106115557073053) (lf 106115557073053)) (node (lf 123709890928797) (lf 9298122900026426048596) (lf 123709890928797) (lf 123709890928797)) (node (lf 9482761497348356702400) (lf 1004423676739420234) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 2751766537) (lf 95667175669776) (lf 2751766537) (lf 2751766537)) (node (lf 12175256455500754599946) (lf 9297996778346138517550) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986815079) (lf 105014500835340) (lf 7986815079) (lf 7986815079)) (node (lf 3506487) (lf 972868784883023880) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 114356189265928) (lf 1204359)) (node (lf 129204361732267) (lf 7822239221555506102288) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535523139599) (lf 8855392014166615818286) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315742795) (lf 115455096930316) (lf 7315742795) (lf 7315742795))) (node (node (lf 11745239183) (lf 3252619) (lf 828743702276407316) (lf 11745239183)) (node (lf 7583637521) (lf 8855193845887406506012) (lf 7583637521) (lf 7583637521)) (node (lf 51133264076883) (lf 131953610063926) (lf 51133264076883) (lf 51133264076883)) (node (lf 138555109966036) (lf 122606553202724) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 14564139159) (lf 1135014320024813612) (lf 6936804531906789441586) (lf 14564139159)) (node (lf 16711622839) (lf 8855211866882985787432) (lf 16711622839) (lf 16711622839)) (node (lf 16711950553) (lf 117661569302606) (lf 16711950553) (lf 16711950553)) (node (lf 1007727) (lf 122607895412792) (lf 1007727) (lf 1007727))) (node (node (lf 1351843) (lf 1135026965952036954) (lf 1351843) (lf 1351843)) (node (lf 4362575905) (lf 7822284272944942678060) (lf 4362575905) (lf 4362575905)) (node (lf 106390194929471084095537232) (lf 105013293342740) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3260685) (lf 1004421478253002834) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 972867685371379724) (lf 4630683653)) (node (lf 24741897609229) (lf 7896071233846752313360) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297806) (lf 954863182198259764) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584210991) (lf 747678908379611156) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187982) (lf 3359103) (lf 747687705076613156) (lf 1187982)) (node (lf 1089973376418857106) (lf 7084369465202851627036) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14832804051) (lf 9150449853951027707962) (lf 14832804051) (lf 14832804051)) (node (lf 66527500640313) (lf 1004413778718703654) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698127515) (lf 138551552344116) (lf 8117450199120411656248) (lf 14698127515)) (node (lf 138001394393259) (lf 8264961092519480180776) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675162) (lf 138552827412566) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 1004418178778546244) (lf 2023663) (lf 2023663))) (node (node (lf 30239724216359) (lf 9150287701274697891856) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 8265105209906579554348) (lf 1728707) (lf 1728707)) (node (lf 942147) (lf 122606955347976) (lf 942147) (lf 942147)) (node (lf 3440927) (lf 122610311331932) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 945857082320945164) (lf 13356032135)) (node (lf 12617883818) (lf 8043708236831480463376) (lf 12617883818) (lf 12617883818)) (node (lf 15101206673) (lf 14227767348) (lf 15101206673) (lf 15101206673)) (node (lf 7584194641) (lf 1004418175557320724) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161240211) (lf 1008895936393117712) (lf 7305793448880598712356) (lf 14161240211)) (node (lf 1499191) (lf 117658213859356) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 116561118134336) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 1004417077522071594) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730843) (lf 963877535526600768) (lf 7674728343549600366652) (lf 121508719730843)) (node (lf 35738221912093) (lf 136350717116456) (lf 35738221912093) (lf 35738221912093)) (node (lf 12839492374438441861148) (lf 8043744299713359953998) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8657969217) (lf 990900776048754758) (lf 8657969217) (lf 8657969217))) (node (node (lf 1384489) (lf 94567664025616) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 100067235512366) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8929278100447367282850) (lf 122610042732552) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326251) (lf 747687700647411720) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13624500363) (lf 3228003) (lf 972888576092618764) (lf 13624500363)) (node (lf 3154485265) (lf 8855419019271705673744) (lf 3154485265) (lf 3154485265)) (node (lf 102158438020456222074355730) (lf 1008926169741606964) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 1004406082002976804) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408773) (lf 1135014318951071772) (lf 846767996659007526) (lf 14295408773)) (node (lf 35737953558581) (lf 8265105201110486532124) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 9298113881832055013440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68726792364093) (lf 1004423675128807474) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237135) (lf 1008919579315667022) (lf 972885278631592004) (lf 1237135)) (node (lf 864795044787617948) (lf 6715398563727063498796) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16980353237) (lf 9298140914424935563348) (lf 16980353237) (lf 16980353237)) (node (lf 3219847) (lf 111063493083210) (lf 3219847) (lf 3219847))) (node (node (lf 57727112224777) (lf 8855220860888101011472) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772377291) (lf 8855301942174068244526) (lf 15772377291) (lf 15772377291)) (node (lf 16040911047) (lf 122606955347980) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 972870983906312200) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p28498 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeec1f544ff8b2e13fa27ec59709f913ee2cb84fa85ef0e5c17b469f81461a7a8cfc395233d0b060d282c08577069415d42bf834a0afa118c1a304610fa61dd83e887cb0eec1f243e787760f9a24cc3bf093113de2cb84f689f3165c27c43a987260ea22d7c5930b5d468632391a08a8716542a1453f8b2a14fa29ec5950a7915062ca85408b5b164c2d645b18b2616c21f6c3bb07d94a8618f92a0a4f70efc93d52518346494295bc5f1243548fe0cf923ea383165c8e051f9834a47e28e5c397239509de0ea81db0c0209da95ac0d702051ef63de8174a567056c0c452b1807e0f2291bc0f3246e0f2242ac87710a91fd645387f4a55f192433352ad84360d02955c13d02c54aa60ea81d70026170c0dc52a780ae4a940ec43ed80be181c1f652a5814e028c01543c987620f220dbc01b0b9206da951c5d100460762950c3970d5e043c17b529f8b161d842d14931828a24c294ec2910526291224bc3bf092d4a6e0c6834f253304c40ab52978eb214242aa8d0d252b063c43c81570f7320543dc5293826e1b9c23385308b4f162c2d34b6d8a1214145b652918b2e164c290528f8c8a190c2ef42f3872e043c179528d90e2229645388a49a1b162c0c785550b4533ee6868cfaa51740447e9814f1fb9343668284671a194a261d8803f01e248dc1e444978d0a038424b5287877a18b42ef4345872a0d12942c17702454a0e31080710b82085c44187df90121f7a940c183024549fe06b8498a4fb1cc438b527b8b2a165c24952798c0a18043a5434384360d0a93bc3bf01ae125a93ac6ed068947f63b291fca4e71da41d45271877e125a937c5f900a6185c034926d91161e564358794a4d7043c17c526986ea16149324347872a0d1a933c3950dda0d1a932c13d02cd4946316807f045d41563a7870284f30e6413c43a787260e9a0ddc19f0be206ea826d25124b108de11b904d047641c211bc24d046e415288cc24b2231498e2f28616a4c302cc92fc9c513960a2c4e8525d84ea496e328864d0bbd143e26f850e878b0ec41e25259833601c410c5241848649021d6c7750759495e2f283c8a4ab067c10482f703b910b6202842d0831494e6078ce90512295a928d1b50f31493e05b80b91f99493639b872d0dad412610281eb20913ff67fe81ed2055492e08884faa4930e5433c867d0691491e01d83caa48b05dc0925243833601d410c43cb8bd20f2a920c5e90c420ec40cd8071007608643ec83ca903f21ac40f523f8be6011c0dc523d8be21a5a3d7c86b0f5d48ee38a923989961a6291bc8210f6320243d846f78b9a173c37b51a38c0e468a91ac0eb02ad48ce28485a2a4630e4c3ba83a8a45f1da438b522d8eea0eaa915c37b24531da41d552278eaa0e8a912c58b0eba11342d25223876217a41e3522180e2224a90fc3bb0b32165c1f6521d80ea085a90dc19f008606e290cc287053a27d290bc0a101814856070849a85d30e3c1744065806a0f1c03292138f222062908c035005e41d2907c035078d0ad60158113056a0bda3f0c8c10fc11ed645a87b4a41b0444095520b813e0312904c6250ca906de0cf81b683b306840ec51a38342468a903c3930759481637784850a7d480e408887590ee21d2900c10f062e04aa8ffc6e7026e0cd28fec6430e9547ee2ca83950dea1d2a8fcc68501c20af28fbc09f017d47d633b85df0d561a6a8edc5c123b618da8f9c5e7035547c62fe805507b947be8c891ed80ce47ae3e38791915e1e428f4c6490cd5479e02980688eff2064029877f0f2201a2317c61f0cba18ba8f2c6ed0e95478e8e887c8a3c3012c03451df83fe4642449c02f016a02123c1c783112618ca8eec77b102d476e44788ad10f5476610a825ca3af065c01c825503591eb630f86328f0b20743c287ad01dd47561e3863723a7206c8e8c89f1125473e2fc91c98cba18523ecd1c90fb147360fc9190a3971ae408c82f6905720ac8e4c8ad102d471e40d87831126471632e8632a38720ac45687c4835300ec0cd823f0bda06a28e0c6b9023213ea8dfc8990f5946f604491bb905622b43cc51b78c9209e2337c7f11182228231cc6eb0a7d16ce2c985b28c6b18e42db86348cd319a4398866e81a7187c31b40d181a603440c447cfa36e1f3a8dcc39904ed46562cc865308851f5e0d29194887f166421f478d8f1a1f5a414c86b1051208e456882a8ef71dec41151b7915a22128dac8ad0fb146ce08881888ffb1e343fe484d8f0a2132443c77f110d46c62f991aa8f131e243ee48338c6e20ac456888e8fa322bc3e84273873209ca3c4c789106546be3e888af0fb546b645687ce879f0ee41e751ab833e06ea8d4c0d70976040a3d2c89d0f49044e08b81130055469e086810b00550eae1c983aaa34b1bac09f853ea347017c0ed51a18b2a11541fe843ea33f0db41d5519d8ffe2304458519b81aa0af234fc7350e62087413b46998d3e171c34c51998492091c11a9054a32f43c4127903ea233093c11c9118a2b7198432f915aa32b035433e82bca327043c0955191832e06a2498c7350e5a08841a348e38e6a1cb409e834491a32344498828911c5463e06a802b0bb60afa468c28b05422342816c7350e663f5e02b805b03113f2618d8129821e04a27e3cfc91f8e00bc019902c9f8f3f247eb80391f8d3f260188037007a3f228c6c1950745) (ReplayFast.packedGroup 6 0x1ffc4588702a6e31ee40ac52bb8ac64aea9b7c57325754db643788990e0d4ae62ab92b8a6d708748dc53698ffe20dc19a8425025e0fbc2a05367910e21f29b0c1c904ea09cc39f9360a6cb10242a15363839209e49b0c17f05f14d7e303805f07d54c761b5931ca6bb086c95ec0ab25794d6e1e39359810a4d5e3d18820a6ab185c9a9c88710314d462228668a5074a0c2d152d38dd64b4a9a7c80902661b7c0ba84e30a614d3626c83cea69717142ea869aa68317c40da501f84424d027f1d01f1fc6079c7f9534990be21ba919c0cf24654d1e3db8810a68b4bf41e4486b8c8e21aa9a1c73925c54d06158802aa67f086c933531782624c5a99ec139027600aa98bc357262d4cee09f8166a67304f493353378f46225a99ac7650ccd4cce3b386ed0e2d4cc6358874aa65f1904212532d8ee60eaa995c04303754ca602191aaa64f185c992c8870f8d4c8e40888750b4d4c6609e9318a6431bac2b28716a5e30d5c978531f8aae1d4c2d2531d87564c6e10d872d0e620d1c0bc92e2a633086c9718739068d4c5e3708336a62b17bc1e751b38b2e46ca92ec77124b94c4e44c880ca62303ec07a802aa34346841fe80a9014a14f4243802aa61f20f4441530d8a2e4832985c13f25a54c26240924aa60f4a948dc410182020592982c88711214b0e3b3857925854c0e2308668a60309cc13c864d045d4bfe2f68041078606ac97ec7cd10414bee05f92f982fe048a8f4c45d23d1044e08982f8a5ef026421352f58ee64b7a979c6f50a854b8697084fea5e31b842ab875325df21bc44c8702a5db043c17b52eb88ba19a2974c77525bd4b9e00b82bc856f1bc40a082b706914b9604880bca5c7086c8dc52e1a3f20d2296fc321240d1ee63dc88bc826f04dc3738336a5bb414c12a911ca5b708c412e52d982fe049296bc5790b614b5609f8540a5a70ff42a052d18bd609548eb91e3a3c618da967c0fd02c94b360a486f50a814b2e04f92bea593043c19452c7a4061692962c779102d4b0e22f85b0a58304cc36f84670a614afe32491b8a57b194c8dc52bb8a3616ba956c1ed1fcd4a9e426881ca53b02443c5529382fe04aa941c89910dd0eb61c983aca4d7005c938525d8af616c292bc81f0f811f7e3ef87c2a4ab21fc43652338f0e1f02913c175110548863a985570b4548763248274a433201c43c520f81c21a1415f51fd8026007c08151f383364a0a216c3bd0859475692a81d8856b0e5c15a518f8762475213bc1a104ed46361cb926a91930e6492e406587620192463c1a1254d23163ac9232918706948c748c1872a4ab245ac28f253922ce2c69292915f00d492b46e98dd247f21a1c399068522b614f9218914f0e2c91343cb87620f2a44fc3b1241d2276311921c90ef090c910486b8ee619aa430c19723e508660cd8218842f066c10b45a58b1616921ebc3b307ad0f761d983dc85d70e3c17541c5833207120e0c1990381070e0cc81c2838f06640e343f9876a0fe2176c38f05d90b9e1c782e685cb0e3c1724333871a0cca135c39104d506ae0cb81aa835b065c0d64815871646321d1c38b07450f1e1d883c687870ec41e1447b876e11ea1ecc3b307b10f6e1d983da87bf0ecc1ef4477876e11da23fc3b708fd11e61db84788a5f163429744258b2210923dfc8150f7d204e40a8812900f205440347f9902a1fe23f7c8150fdd1f8e40a87e282eb21dc0ba485190ee21423dbc8770f6d20f643b883c901321dc43047a790ee1e9a008c80900211fa640487e88f9b20243e647a390121e8a3cbc8090f2d1e1e4358786908f21ac42347a190d61e8244dc89d113520ee44e883a909f229c42747ed914e1fb2429c8a710a5226645a88b290bf22d442f4801916a200243fc8c110fd1e2e460878a90bb230442e4837918220da3ffc8c10ffd1fc646087f090cf2264433485b9132216a3fdc8990ff5211644f8844905f227c41747e7913e1f9a3cec89f0f3921664578858908722bc42147e5915e1f9243dc8ad10f51de64568778909322b4424472b91921caa45fc8c30e55220e463872a91032314395487f917e1caa2e0c87f0b8121f643e85c090f721ec2e047c3910617023e0c8810b8105d63e081748f7f1f0c0ba47bb8f7e05d23c5c7bb02e900463c580108f0f1e1c00847818f0200423bec77d00211de63bc8010a573063c2c585a510de22d445986e10e050cc61c68330866b0e3419a4337871a0cda298c58d0a6113ae2c784ea89db163c27644298b2210a2213c591084d0fde1da83f687f70ed41fd43f5876a0fd223ec3b708f9168e2c585a28b3f162c2cf45a18b16168294fc195253d18e62ca8638a4e70e4c939527d8e7249f2925c59724954a1e0d19286a4eb0e5493a527f877e49fa912c1932449490e3119242a42b1a1490a51d78bd6475a8ffc38d23fd47c61d991f0a40b165490251b7873246da8d2c571234909d61cc82748373067c0dc41b3833e06ca0dac19f0369110e2cc84428453068c114422d834608b2115c1a3045514ee2ca853a880b0ef4202519b834a466a21ec599087910ee2cc843a8883166422042f5872e0bd217cc39705f10bee1cb82fa89270efc2494349872a0d221a0c3950681076e0d081da83af06840eb41dd83420772117c1a3045d0ae60d282b8857b069415e449b877e126a24ac3bf092907560d081d487d7)) (q (ReplayFast.packedGroup 6 0xe5c1cc82bb0572173c00f81dca86701c4042542f9d6617e46e754298f96207c44f542380661dfa0d4c1a91c61505e1ca839926cf18b403f8230a64f1f1c44391c8a3d720843cb80689d9f4d9c30b4ecb8c4221ea762c209243538de01980311c6d0b062e782c0904f213441348618bce4c9c4304ebda3d601a275bc591013205d2759c39707323abe303805f03b93a9e2e6801d03b939ce3e287cb0f92208c3d091d107f202142258632964b01cc5924e3da68a06b21ebc5f907ad37de32d86329b7301d431183fa9b4701cc0444b258f961e84044473d808e0e262f983ce84d3011c1e7406f964a508c739806f005a09a40d88df7007600dc75b934d1c7909a6037802d284639cc8d585f31d6e00ec6fb406f80de38f41348eb30e7a0e22134c06f1d5e3b3ca118e730e8e061439a8df7049e0e246dc80bf1d96199c059865d13d209641be82691d4d2b1662c828917b10e266fb8ecf0e8e061439a8db9017e3b2c33380b30cba285a134cdf71d9e38f46d18181072a1d1c0c2873507120e5c1cc8393158a36e405f8ecb0cce02cc32e8a37148a27fc4de8a27026209a4075818d055a4eb45368a770a2a0492757cecf284639cc1ca839307060e040a6823304b23a9c6fb86210ffa1e8c44b8ecb189b178c8e24ac5872a0e5c16394168e7b0e541cb82cb282d0c4e1a78c4c80df0e54a118e7300860e642f891ab04661cf41898ac5029a3abc7538df7011201bc0398ebc9d5f05341198df70ffb01c404443139d9e1cf4a118e73008617c48d58233093a136475b85e90796205c410881b236a1ff48e8831304b237dc75380710c4250a2562cb25158a3aae1938210958b508c73980430206009439e85f123560e541cc869b0baa08c47538db9046637dc03887fb8166021239ececf285e1e8c44b879f0ff61e648da83139bee3acca118e73008617c48d58233072e0e549ce8eab0e7a3b14a168ea709ae2b142c28397072a4e747558b2503be1a6435e83271d5e0b0c1ce8312958b508c73980430be246ac1ca8399020600941188ac50baa50c637c869ca85b0cb43109258958b08cca1686348e7b1cf41ca873502f60e5c2a281530dfe059c38b8ac5159e0ab455e542fa84639cc02185f12356096475382331d9e18843d18897285a18cc2f4934d1d6d50b632e8eca9d7b3af43168230a85701145934ab58f96207c1e34ab3956a2acc1a88abca8472c940d3820ca83717e493154198cea033c23d5415979e0a2c6324b278bde4d32592d4151ce65064592839707320e4c6dc803328362cec593942304fa4642a14c395072618dc04486f9029a0e0aa0cd4152831509e26c9425808a0f3aa0acb25072e0e641c9941518762cbc1418bcaa83f140409254199ce6179c7654b259b723b2ca0f8e7300660e4ca0c839903fe21845988b2528471f2c3ca828900d9508633d927ea83f50840c092b702460604a0f5421a8320e5c1c98c6706523abc183830916615056a0a8eab03020e5c1c992b71c7a0b1c7578329283f1b540925419a8320e541cc8393196a2fb41418b42a83b17c40dc5415872a0e5ca0a541b83fe3b2aa0cc395072e0ab4a0bceab282b19f415d541386ba229aa08c38d0dc221faa07d40f189e0d44623540f86aa0d7465a540d86a2042435382ad05fe0ba4453940b8fe2202aa04d4092816348c2258a52a81711342238a4aa813295469284491a91501e55b8c6906ae311aa02c04107864bf48c8448f8b9e0fa424754038346068413a448f891e13faa00c76b0ccd4ffe35282ad06060b9a9fec6e10e094dae01592a526d54fee345869324b54fe68dc8279043e07342ef53f7822216bc39784fca7eb1dc42d953f381324cba9f8c11102494fbe397873f0ccd4fb62a486df0ea6063c98f836925dd4e960c98091274a169a9f5c051006a01a490983c4a7d3052437a853ea72f1d4c9cb53e78136027401553e58eda16ba96bc76725ad4f8e09886e106694f861b99266a7bf1d4c2a485a4a7bb0ddc1d5502d8e6240b413c53d58d4e0424175432386464f529edc55702b14f663fa8802a417117c90553d7900222fa9eac76f240d4f4e9e9820503ee43529e9d00d03f23f829e8c24f049240da9e7d065048e435a8cbd1970492091c84053cd871a1b8431e887ea797046427f53c98d461b129e3c16724ca04ec11753c5872a04f40c453c3827a0d1a9e0c51b079d4efe396866a81f3160408080f900554ef632980ab08814eee52b93bb1a9d4e160849384a77711346a553b9900220329aad355078d4ce61ba93389a4f295c2248d26a76f161438b53b5827a49d29d9c2ff14514ec633e869aa46b04cc2a79234a75f101420b533f827a4cfa9d6c1090d4e05d43fb82e883a7029c0e98278a75703dc07f802aa753120427d53a780a207129c4c65327114e96212883b907621ca9d1c37124c903e609c80f902c94e8615691fea73f0ab419a539582124e529cec0d505714e6e08c84fca733044427e5397a5de168a9cac58f071a1a9c15682e90ff21caa9c9c091011e305a9c8d2a504f14e3e1df83bd0a794e360bf91b8a71703f40b45389815609e29c3c58102ee4b3a9c2c6a705d14e0e43685a4880310040a38540a70304ac09680ff234d4dee1fe937aa6ff1dd42d8537d8a2a13f29bdc72d0e6215049bcc179087d4dde18a920726eb1cbc3989362a6e7) (ReplayFast.packedGroup 6 0x12a47b38fa69f831b9c9eb93a09f6f164c2cb8d389a3f165c2cc8d1f0b2e34ea68fc4471a3d3e960ca87610dbe15241ae941326261c0a7cbc49d09423d8c7104f9181ae126a7bfc5970b2a032406680cb1c423804342849a9ec7165c2ca8f629ef312742548e211ecf19ec93d4f6381ae12527a9c3bf2429379630a8de500cd3d3670983ed1bf51c1e3a987068afb1d9c2be85ae9e8f152457a4f318c3e36be2f48dae9e3b117492e4f19864a481a780c1a1033e082a776c58b0aa62314774d28d0d893b963b586d69db71d948f24ed786360be2759d3530c293a8610291c89d1701540e14e878b7a11f2739c0730c3e39ca740c73f0cc939de14291909cd31bac29d4e3786fa098a718c073010938ae0398e2a87b717e402983da9c57187c1fc4e158c42090c92c4e0f8bf64e9a704c7d10ef9380e35c93ca9bfb01040d6483380e6187c41983f88fa71f9c3e94df3874637243624ded8daa48ea6f4c0cf0cea11f26f2c28d0385375e31086369ba71b5434d4dcf8daa1a626e4c8131155336666c8cdb0a962b3a6ded1ad038536d631086329b5f0f243fdd1d30c6518661e492a708f50a8e13382a2858312a41e441a984aa46420c0c0730a4a0fea037c7fb058218640c085e700de3acc0d48db5232236bc3e491d11d42188430f8edb282e3d4a6dac18103f218626d7c1810bf206a43fd82c10c32179c99391909b5317e4593c65b0c29224e044855101a506a6718806f1d663d9c3fd81a9058218640c085e703f246443e587c70f42221c4498f97080e3dfc0398085016637a2449c5f9192906a616081a911262c9c6e44c958cc21852593c18100de3acc79886190bce07fc8c88ab5a8821f2a449c1a9058218640c085e7239a18640c085e7156906a6160889300de08cc11586190302179c1e381a91b7a09046f441a990421f340378233045618640c08eb303fe508c76d82410351224e0378ed70c311fee30c82491c6d0b0630c8033008200b40d38daf164e37220c0cfc11c5618646f280330bd6095464a87fb1ef201cc0c087c50f961f2441187a1103e47441fd8089112618dc2a88f911f6e10341e38f468303325430c82550bd601bc7598f6300a600cc1d9819703020e5c3a183992322475c0ef81fb03ae0b0478c85cf0bea3c041668e69024213f4a1c8fa50cea48ca3fdc6191c5609542f58de50066505c77287fb03ee46423fdc0710f961e843fd4c958c42187c77294171ef1186630c8c951c5600bc6f24c958c3232546da802f1be5325630c8dfd192a01bc75985f31b5200c40178ded1c1e3b142fc8e03040e3a1c44491d11d42188430f8dd69b5301bc30c8dfd1b523acc6e783c1192a1d1c0c28735017e199ca27865d1d1622248e88ea10c3e374c8f04c95992a18626fecdfd006a00bc7044dfd9b9200ec6d44c959c6200bc6f44a2784fe0a545ff46199dd2077c740806f1d661d1c0c287351cee02fc33386191e8e3d8c6f28fc11c56014c059824f144e197c7c884071ef201cc042879b0f22019a30cc7470e6a01bc3338185017e08240ef8619192a188430f8dd70cba374a6ebcdfd282e38526e9c06f144e02cc05b8dc91bae101c6e94a2784120e5c1c98a45144e50d4a218a1705fe3bb230cc7470e6a199c0c280bf00de3acc1cc8f4d1ece37a478e8e310bf2014c05980670f261e5c3ce888d0c3219847cb84071efe01cc042828113ed18661cb83930c3229141838a26992b3254750c5e300de197431982330476093c1158dfc9d37197412786329d1717e4743c5e32391325603781df1d66225444887a1110e3a1c64a85e30cba093c6e1806f1d66373c76d80b3282e02140398f529d0f178c8e78e0e9b8717e430a4c959122221c44a87a1111e46d403780710486085c04285e30412077c1cb83930cba0a240598c95285e370c309830318b139de3a3873507320e4c74d8df31d42178c7438e770c42090c12e86670cba2e2c5d1863305124aa444a4e879d36197477481df1d3601bc7598e87045608cca0b8e8b0c3e178c2fc8615260a18ca954c7a128653ba68f08db51d361d1c0c28735288e02fc3338ee8a4bf50b43ee87a10ff9478603781a107320e5c9544ee987320e4c102925e9d030f040378e81287e3ba46f2942f078e2064443944f0c2a19746f44ee99d0201bc0d0839707323ba47409451078250fc44f8819110e20843cb945700de0e5c1cc94590c2a17d48f081dca8b301bc759865d1ecd515e7409451078250fc44f8819110e20843cb83990726014c2fc80670c2a515614682a117f1514603783c1287e227c41087971d663d8c029945100ce02cc7155453851a18caa28c06f289f06841cb83991dd3077c9544e81878201bc7598e811d363a1c6da85f9040a227c40c88870c2a19747504e3780de08cc11582351dd136be01e8e371b5d513606680f0a8972ad40d5544989a204aa76bc233046a08ac76b5447816637caa22c0350792484c0335243956a46423efc6230fbe490a8f5c207006a47aaa21c395072e285c51b82ad144d3a9e8da821884570e541cb839904563a9c114543fa87e3d1c2f48fc0a8831e548f3543f8bc617947a64e81a87e179c2f28e80a87f3d1c2f68e9aa87b2c241448b10892714cc2495415a82a313aa1dc67b2873035c263927085830e541cb839903aa075c00f82c0a86f50a40d55435872a))) (q (q (ReplayFast.packedGroup 6 0x207c1da87c10ce22064443865d1e62184412a86bd247a38ea7d3c07500e636cc0178fa71c9e17941e38817104646f27d3c40d1f4d46f67dd83fa9b07165c2cc85fb0bf239041f68e5295f335f46c1854b15f13f16573854b1a953eee30f8e709f4f061c2ca8e5b1b6603047d34fb1802e0f3a7d3c0b514a13d562cb85990bf617e475f83ed1ea93e460f993ea9efb11cc1e987789ebb165c2cc85fb0bf23d2e75c83ed1e693cb62cb85991d860fb47ae4f059da20fb47b54ee78b2e16547c84e9f8b2e16642fd85f911273b241f68f60855f01d41578893082e39b62f7942491273d9c7338e571cbe224c738841704aa17bc1348e3a912739c42f1861f0302208c44791c4855f39b47338e571ce201cc24e80750b2e16542f1861f055e397c261867b1c9e126c01d83c9002e205c410881b10461e8c8e883fb112608cc12a81bb1c750abe30f83b5093a01d40c08823102e223c9238e4f0bde3a7c1198255055e38ea74fc61f189939b626c84169c5f19f46fec0d5057d224e03988929bcf1f5c7844d1f8bda37f266cc2430ffa4d5c1e54afb914a220225ec5970b2a12f424a927b003e173c90f4853a51a1b223c2c2430ff912ee42987ba84af12ec7b1415390560f2a03ac7851f4e095c7dd81531efa149466c8f4b094a3f146f38de91e0a347c73687d715f601d474f4de78c3e212c426882f103a0fec00183ca95f7347c73692b719b23d2c12b8fbb0f0a3e9c25281531efa14940c1831b0256134457d40759a3e39b466c8f4b04ae3eec3c28fa7094a054c7be85251f8a17a430f80410796205c40d8823109247441fd8de900ea3c14773867d01aa0afc19c8f2d0dfe094c31b4d1f99b23d2c12b8fbb0f0a3e9c25281531efa3f1430f803f0796205c41181811c5d1e1612b8fbb1f8a33647a585970b2a0efc90a8f0509d239b401f84b101960f2c41087b123ca03ba12bc1531efa095c0398e2e84af095c0c18785157b132c092478582a63df47e2861f19b23d2c3c2881710460fec12b8d1f098213347d38fb108e62af401a8de68f0b095c24e8fc519b23d2c2f483c284af3f140a98f7d19b23d2c30f8d1f0b2616547178073007649742c3814d0f0a47247368f6302c23e9c796846704ae46f41fd47858b26165492e8587029a33647a58e2f0076054c7be80731f8a165c1e588210f621e8c04482571e5a0584736878501de3e9c0648494a4bb38bc38a86f919b23d2c01d81531efa01cc7e285e90c3e347c79682571ece18dc7d3888f112a208c40f83fb08ce0f2a66cccd91f6248ce26791e19afe3d969408e778daa4a426bfc5ef099e509266cc5ef03061404a13812495f716546964abd8b32165c68f84df1eca0fb4766819902a63df41da925c855f011c8d5415382a63e9c1578e6d09d3131c7b143d58baa126a157cfc51c5e00dc9138ee700e2165c2ca83bd02a63e9c90a8f050196090c1578f4b08163eec0a880890f3e46fc077849d1ecd0abe2cb859502a63e9c2cc82af080a009433d849a855f17a41d892271dce1884717803700e2165c2ca83bd02a63e9c90a8f050196066c68f85cd0baa49ec24d849d003e491c920921f102e20847b287790f620f5407882af10f5054e0a98e2e865b1be434b42618b26165457d8d7f0a9636120a9d2270e921d140c381830e8216542cc84e91cda3f141308e771f7647840a991b90be24adc34c869d064e173c2ea867d080a084400e91d482a73b9c39d87330b2605f42ca80fd24663cb41a386ff02a6336455e832d069a3c1456d939d062e0ea2919c0fd093a1ccc95b84d91e964b7c920832b070547862748e6d1f8a39dc9138ee704860984310873b0e661be438b932b06fa3c6c26c8f4b007617a48c74f1b830e489c3a291b9256e17c4021874903061d042ca85990206009400f80d5080a17342ea91d51d561a6a73bc4e91cda098444bc897154b058438a85930b2a135c2c34897a44e097c9954261a44e3b9c2748e6d1f8a188439d817d1d3e17ac12a8039112e09841a38aa51cee1be4205918f1e9539de7e28255154a39dc79680390b2616542c3814d01ea497c4db8f04954b3cb47e2873b0e6605f47dd871702ce2a9273bcf2d1f8a095439d873301fa135c7dd8717154b1bfc0a98aa4912f00e42748e6d1f8a09542f592271dce01c43108d1f0b2e166473b814d01fa02243d187a1112e1f2c31b91910df21a6478d86d51f62379c26f91e09e373c6c0fd8de69cef00e47e282550bd6489c77380710c4239dc3cc87a30f4246d444b87cb042e18cc1439190a44f16542cc8f9580fe18b42024e7780723f1412a94331cee3d2c6f380b5080e3e5273bc3b70b26165473b849d094a3eec38a85869cef01c4310803904aa17ac9238817104246d43e68e77042d26de33e82be89d33f1491384e90f0a3d2c072818702fa133c6f3840b080e3eec0b28f950182129c05a89b68f0b00dc06683b709521e1492344e989d2347a913cd1f0b2616540a68151029e3eec79687150b0e132c274d2331f61108627484e708461084913525d8ef2025e02583e6812b025404b8778a467137c91952598b2e16547a952339eca165c2ca859907ca0f9c2e6801d080947960a88e2e9a3f347c8e781870b2616647dbc0bf08c5347e3a287331f2a199468f8fb690b3216440c51e19eca07941f68ecca39f1d143998666a393) (ReplayFast.packedGroup 6 0x140400280750e8a1ccc2c98465065a136c20386651cb6196c2ce8d48865b127c2fa800704ae38ec2f88005244e390c310824300ea360c2f1832d080e393c2e0c03b0b82463c3389430865b01d43a287330b26199431b8e5a84af17d40038005065a095a31bc65b0b3a360212bc075244e39e43508e9904ae3a1431082430bc6101c7488df7112a1e8443b8db684af188412180710bc60ec401d86fb1d2a095c74984a5248e490440b882110360cac42487a323a238bc04486371cf615446f446fb8076188412180710bc6164c2ca84ab231e0f1c920881710420cac42487a31c5e022473d85510aae37a46bc84c71d251a869138e790c42090c2f1840b1d0a00ec1e3881b23a210246fb8e90865b17d40028897065917ce1e385bf8c42090c038803b1cad11b69a99262865b17cc03a9227065a11b476c803b0bc6165c2cc83c71032221c95b81df26aa506c2fd8edd07da3aa2236c32d0be601d42f1819b0d4216fc2dd86711dce4adc0ef86fb1e7e11b444286168df716ec2f1803b26a91a8619685f300ea18840cd85e3256e077c3508ee70df6188412185e30076471c1e346a183be18840cd85e3244e1d243a2818703061d042ca85990b9e175433d867d080a007490f86fb0dfa17ec2fc86a08dfb0ec4310819b0bc621f444392628df73cfc7ae83b71d9d1a8675d91b923a9170601d83b10c42090c0cd85c110f6476c3ce88170ffa1564923432d8be61af419684d113261a62304c621048601c401d85e30b2616242ca8599231e18241e386fd0df61a8440b8821103646d43d191d11c2a085c3fe94331bee18cc1c685510aae023c32c8d67261e4cba196d22700ea0cb47708f41048600ec31086bd0bc6463c30486f90ce248f2196c6bd00ea178c9138bc71dc63d141218621007617c48c78bc306592f1e03a86bf0bc6489c2f88bc71db23b5425583c31d8a20647548dbf110e35ce2fd8ea0978f4cac11985f100ea1af42f1819b0c422f0c773869b0d2e127437c8637111e225440f83c31e7e3d741db846c9787061c913874523721d240c187410b2a16642e786710baa19f4202801d23aa487c5e1803b0c112f0e2f18f351eba3ae41d9826723e51826310819b0bc60ec41e38817103621ec8e886090c6517ce2f98043269917d600380751ce23a9402185f50bc217949a68f5093274cac39d87330e2e0df478d45f58bea00bc6f545f580ea001473880071d4a1d1439985f5078e3d442038665080e3e6c913923f03be264c44587a10be63bac02185930b3246ac1199433015e50222facea51032221c2fa84071f36264c536c1df247d264e2398c948beb39c42fa8ea49313077c95b45f59ea2489c7758071265608cc2fa447583be06e2239c5970b3217ec2fc8f0488df20843d1943288db18848da887b1c2a19d41958e2f1de90abe2a58d98800f01d401687c923a2091c2f38005244e001c72182af1ce1001e91381a704ba1d14399866700ea00b43e491d10f961e8412380390bce001c2368eeb286602cc6f5446d8b26165432e91c50c6a2f1c5e186210a923b8a157c6212389001e3a287330cce01d43e084d7081600b43e5881f0072179c20483c7000e3cfa002c075055e11d400285e70072091c01687cb0f42207c2368f8300e6021405b8f9b081a0f1c7a8446d80ea179c01c8247005a394c30f807309ae3a6a1c4c8210f9a00b601c85e7048e4732002c2af08ea00142374007830e3cf406186611311001603a87450e66199c017803b005a1f042398ddd0712178c01d8007000600142cb8f391eba187c32e824f238a223c411887b07f611c423684d71ae50e2601784d51b6e00b41c44989816e1e062cb859514d911ce7528f5109aa0e22237c7450e66199c157847508de1f0403a8f831f563a9403984d7265608cc23986611f3610347a885f59bd61794059935a88e7061c2cb85951bd602fc7d3446f88ea0abc03a87450e66199c26b87c11f7611cc32e846e88e7187c2f185930b32093c8e288950f4238c405780b708c63e1a237c61f00e60ed42f185930b2e165412791c51eaa223c44a91d110461e8471583fb1c62022405b80b3029a161c37c846f079226246b9847108e63df48ed87810bea3d74025921f081a3d62237c5e30b2e119c237846d13261e048ed804b0bea17e490f8dd09f771f040c385970b2a3dc432e80bf1baa3e9e0598a6c9eab187c0398e578b261654410881b0f46395a3fdc3b70cba1fec9234e9b8b2616543e587c90f42395e8e880890c6e053437c85869ca701d46ea87c7110e1f2c40f8f550bc607fc5938f6f081a227c79c4a7f8bf601440f981c294db29b453f846714ed39062f391de8f8313047b1462f8bf617e4308ce7507da3a2225ed357078d11d61578e5708ea12f4727803b00ea17941e3881b23a239c430f8e9a897b103403a87450e66166472d841b1ce2199432d8d2488eb395c15780751ca63e9c3088e4f1ce216642cb83ed1c8236cc02881f3005e12f472f819900e60ed46c185e30c3e11d44428b27081a396a23ac77908ea21ea308c2af1cae3e9c2cc85971ca60fb47208199076a01d46c185e500763eec1e3881f1ce2187c31787c10df219c493d8e5f08da18427ddc2af0afe3eea317c81b23a217943174fbb9cae12747dd8e710c23395c03a85990b2e394c1f68e410332360c01d85e50792)) (q (ReplayFast.packedGroup 6 0x12747b3803d0bce3cfc6e68f21094e128c0ff926f1e8a3d0435e923a88d30fcc01e85e701d2013c24a84691b99125624e8f67007a179c2548ddd08d307fc55a889687e70fcc074849d1ece3cfc7498ec10bca1bec24e8f6709623e8c2578f9f0be200fc2ca8599041209a40dc81b50baa00541198fab080a3de47b88f55078d0fce074849d01ca1ccc0be84a9094e128c7428eb91e8a3d042f886fb0daa0824134923b0372173c33e8f210026076477a82cb1c1a058c9578c67029e2a4c3078aba84d317c46e940e98bde127402785970b2a09a4317849501ca12740748ddd09463d946ef40e981ca3f1c24e840b078203a474984a31eca3a52074c0530a8a0ecc02681970bce07fc8f3926f0f1e1e5c3c886bd0ef622343e383db07ba185444b85050d461d5c16a82d301d21b143bc88a910a212cc234887b07e63dcc91d8f248c5f127431780e51ec912567d884948c5f12747b3862e84d31274134462f8c5e18de25684a71f3d18be7d184a31f5d18466f1803123cd013e02785e30f81183607280978306507a027c8770c22183443e849d0d420304018804d0b2e166426784d31e5a025c1f68f61009e1ea4443923f03be082430b86bf0c6d025e35088770c22030443e860d09a612740188ec9009e1ea43c8923f1d761a8443b8611018200c42cb859903be025c034404f809e03bc0a8862e8c1b18341d8887d093a264a43ec8770c2203045e1873d10fa18325e1c8770c221cf430683b113271a844578819110e013475087c09237173c33246118b2e166430848778d4201343e087fb8066179c7508249111a1f3472047c18b2e1664782478181ca1bf60c181248c1b165c2cc8f4a8c17035408145f787ce004c1e740c989723d9a027c0cd019603243c08685009d1706177832884ef0ce413b40c98b2e165406480cd09361e022ddc0cd094603c2026c5fb0bf2013435044ed830612ee23980c0809b013428081830dfa11ce0728124809f165c2cc87fa809b17ec2fc8f2d009e12e43c084cb1d3e16ec24e87c10242360c066891b1eba00d42da83c9102e212423e852908f620843cb87b10daa21dc2fb85930b1203bc0a6804d0c1a3f12027c5f90bf63cb43e081211b061b5448d8f5d006a21dc2fb85b50b7616e42c48f670d321e0437c84a9019a0f2440b8821103621243d8879723a211ec23e80ef026601340ef81ff0c1617042f881b5046618c4239404d80da01a40c5804f009a12ec276491b8f82133c73b489783fe06aa43ec4a91ece1e0243bc5970b32369c1f68da08ffb048400347fb9dee0fb475647c18df61bf23c0c5970b323b041f68f5a8dfb17ec2fc80050c5d1bee07292808d43165c2cc8dd107da36ea332c5970b320f9231bc5970b323c3c1f68eb08c5f165c2cc8f4c8c1300cc75e45f5a35a1e3a2f9c1e703fe36ea2e0c5970b3218ba2dfc5bf058a0b3c77945bf9e160b24777452d9aae154c6b544218082512a1d0c2ef05750e7e2f381f919290cb602083c6818303040028df10b7e384c1968e350f8238846ce80750e8a061c39985970b1216542cc85f12656135c5528ec51c0e0eac3338279017e097c32e8cfb0f02489c1cf83a10512386460a8c25185a14b429584208b7f38d43e08e2100ea1d140c387330b2e16542cc83ed09ae2a941d5866704f202fc32e8cfb0f020a246128c1f08ce30b22cec1211c490cb60c187411c0a0cb417c8dfb0f8238842cb859509ae2a943eb8e071c020b0c1708c431882119c61f432d8b32165c1f68e131c0a38d403a87450e66481c333865d0bf2178c3e08e21076e061c2cb85951b5a02fc0298ea1110a1dec1ee84df065a389415784cd1bfe33ec3c09227073a0a5470c8e070c3e096448d887a865b1f04710859508e211a426b8d7a855f066c2f18eca8183001403a873b0e66165c0be8599000e030437c87170be24adc995825903be08cc9f08dff1c6a38bc31085e30cba3804318888f112246b444382af1c0a0cb46fd83ed1c2636b42fc8ea0865b17ec13382e103810abe2f18ec51bf635cc6d640c1800e001406082af00ea1d140c387330b2616547148e350dfe381c2f8932b04b23b148dc8dff0cce37ec133865d185a152461842af80ea1d140c381830e661d0415782f91c5238d47028dfb0dfe381c99587d704b238048dc8dff0cce0b84133865d17cd0abe1578733256e077c2f885990b2e0fb402180750e821af436b84d1079e38d47068dad1c26178c01a926e855f060ca24869884af0af41a440c1800e001403a87450e66199c12b80c11c51095e2ca82571b2d030612b85931b3203042a380fd1b0d095e32e8e3481830abc58340079be2001600280750bea095c1968e63000e132c9138e430bc6102c727803b0be5001e03a85f504ae00149138e43000e38ec1968e630b3a399c3a281870e663d9c72f85bf1c9e101c3328e5b1b66030432d80b50f0116fe2f886210486360c2f185c08b3b188412185e3093a12e42678e5f0ff6393a196c005244e095c72180750bea178c19684751cbe16742058e4f007612842df83c88b3b11d472f83b7244e390c31082430bc612742698e4f248e206c8e88df70812396a23ac4bf1ecd0cb600382571c7617c42fa8005244e390c03a8d830bc60fbc2cb85951cce0cb472f867b1ece126c26180171c9e00ec304847526a90cb62fa82571cce) (ReplayFast.packedGroup 6 0x37a61aa92b89ba717b430c44738a9611ca44bc5e7112d06a601c81a89b7717949584da9872a3b6a6d3c03b079136862f18da89b3b0e4475b4d9b814e40b26ccc371263104062c081009b2f153c96048c58b162312196c5ed06592f9e1218be68ff71dcc9034117822e1fea6c8c0331c81361e0f98e0e9b07043c76b4d7d8a2e4fda6bdc35727c535d61b9933e9ae7063c98f4cfb8ada4b4a64ac56f261522be1d89246913b0ec4457419b8336227240ac76110291bee22986fa988703940604c41898e508261fc5952349034e0698ecc985b05e40614c1f8bca227a60ad3d303ea080c7f34be780e2188410b4bc780862f0e0b0810296cb03440814b638d724e6a55ac5091dd92a4e2b58a92953b1a941744a998b4a20ec2134a93890229b23b1c7630dad29b609f853e932701741f3490d82ee0592247c01f022a123a43ec625080921de2ff83e890a301640c447fb839e0be23e0c20127a51ea614c82a117391e462fd81c28eff1664050818881d3141c07447498b16163c6c842db855a0b6a391c37924511bf632585de8df7158c9bd85b08d431ce421f46738122112c31e84268c5f1dd42d74619808238f2308c76f1e31170622b921688e704cc23945a18a0622cc9a485a089d3063c0ab4495832611249ef4473831e0562074c7592791032606485ef284e11ca064c0c9092a001471285c1092a001c27480c1000a03a42f2804f1c0238846fa8f970cea033c26f80410c31170624a800709d20324027800501a61f5c17787410e661b5c71285c10d7e38122e0c5971a7a137c71045278a621c8c3c54525862e049a273cb650a0e2da2259c8a50d891256072847381921bf2074c0c9030611cc1b240c9819248cc0748f50871319f434b40e9819248cc0748e85009a1fec6e64365800a3832157d227048237fa13bd425000d03a606080e504ee030407480c901a61bec0608dcd0be21d140c387330daa08240da8e0d055e18bc12c80bf0cce46e493042af9c1a03940be8f2102c6053c54b40e9819203a453682051b9903a606480e9055e039413b81f91d090abe003812106c909de2678f6481d307f41038db6819317940648277055e12540fe83891cfe37d40028037029e03a406682d1246d0e2610385e5018203a401f80cd0711125615782770192179424a80c101d200fc06684e707130f2441087b11b8e0e246d64495855e09dc06485e5096600146fa8e07092a0104167943689671794074803f019a0f2441087b10f9a12cc73f8df507130b4429242af84ee0abc1c484950bca00d42738005000e37d471a94290356464416282411c0237fc19c8e2e89cf00d402785e501d2139a24ac5e51b5a36dc0028037096603a49a24389855e032402785e5009a0304074803f019a0f2441088190f621e5c44391e70c2e36b435e923b092a1842157c20304ef0e24090800701d200fc2f283c910421ec406480cd0daa149c15781df01de034c13b923b07821d243a2818703061d042ca859903f217042f88469036a004c00a8259237247542e693ae8c5f09dc3a48745030e060c3a085f108d206d4009825906f246e491e85cf23a917066fa81511d3109de33e82ef057a0aec00f82768a4f03241c48121000e033407486d5055e077c06987330756170401f85e5079220843d8928901de149c1028dc68a4f053c1658e0087130d94157c5e5055e01042938e05000a03a41c483c88a4f0abc02085e50242001c07483c910421f34293802d1b59149e15780410bca013c090800701d20f2441087cd009a206444386152322014c14c9444855f013c2f282af1bea0304074803f1b5a139e3bf83c8855f0abc2734525829e03ca273c6fb00090abe02785e5000a00dc07483c910421e5c157804f009a1794002803701d20f2440c88870c2e18543ab88210f461e5c40b88491046032406680e50a02034c1d9859302fa16642f88209036a08cc8f38d9b0a4a139c2658de302ca05440c08a99153a022c31e84472749139e3ab85970b1216645b18b650c7a139c57d93c88a4b2124339847d0a4e1b946f1887b09962432064c04f0bca03247108005006e03a41e488210f2e14948f38ddc8a4b03241028ddc89670b4c0d544698be208240dc4365840a3712157d1e71b6d034e317804f01d21ea475c85e508d20f2441087970f82034c33882af0d7a1a6c2f88e751b7617cc8f342af89661ea475c85e501d2013c94480d30f8211a41e48819110e1e4476086a11d86165c2ca941b055e35d42388d7c855f060c3a086d51d620be41808c9a81a703a43d48eb90bca12cc94480e90f523ae423485e5079212cc3e088210f62164c2ca80ef029a149406985871d91034e37c80e90f523ae423485e50792205c40d91d10a4a3b2415787151d7e3ad4768836501a51f063508ec30a4a132c76442af809e0ecc02692271d520abc768452581d21ea475c84690bca0f2441087a30a491e1635e86968a4b15146fd81510f0906062928e8703011e166fd8ed1082e489c3c28ea88f531a8476184cf01ca1a847b28ec28f231a840648ec28d43060c28084730c5f00146fd44b38b2e165406680cb1d823d4c756400b801603ba24ac15101dd11a601f8041018239d213bc2ef0e92061c13b43f384364f82074c04f01d20fcc23482d505a6125424e8f67095e12c42548f9f1f463c9c6f68f10892b)))) (q (q (q (ReplayFast.packedGroup 6 0x1c7483880bd050a279498489e2817b24044818b151386222405e4aa18eb214242cf8871114a1b143528b9693c32e042cf48c59d3e19243088731240e0bf418b8aa125ea0eac1a588c524560dbc98189eb13ae27844d580eb252e04c44ed8285161d26ae4d58a90918b3a7c32486110e62481c17e831715424bd41d5834b260627ac3ac89ed13c214242a98b81118a064c4ef4b8190e221bc45288990d8a2dfe38e905493c327841428b1693db27b45914aa18b161cc431d8b87171a2dfc2848759071e1a9436288a9114221d443f8d0d1542467c9158b810dc22e3a11dc077045908d611a823a89671a9425951f38dbe04cc8f3c7030f72055a8f2d1e5051e09ec5fc51e5965609f45a44235846a4b728efc35d1dd9476e7f281f9204907860fc81e11ff53cb6796820ca33308140f581f7217d1e468cc8790a3ab1a94a0851cd8b1a3c6a5c1cbe5055a2fca4fac7590b4d0b963f882e48f530af43d48025003e02b2172c7ff05ca2776133833293ab2e0c8e689d5051e09ec4fa49d593ba0a0c4ea51cd9706270c4e2827d13952e0e8e6829105360a145c151cda87a0a5413f8b28a39327dc13d89cc8233046417d4b8988ba4b5a5becb23161e2c3458e8b190dc21d4c9ca49e793ce0a145c44707a5061c1a4ebc9d716160a145be49eb964227ac1428b8c935726ac1428aa093db27b41428b8e9f831d647e044eb821213aa7e0c5571ae60da49b64f1b871e3f02762d2950b49082e0e4820a85273c6c1498ec4a38f40e45898287170920a61408299140117f641485fca38b1d4c2a985a2a1bb155c1b18eec9ee3150429d814324e13b463b092c71029228e44c88a29d771d742d34ba38eba167a5c5c51b0aea16ba513c35b1e6927a65138ed113d23aec5d14425a1ba3dc42128ba305062e2a8e1cf19031146f67708dc29d7b1d7475e85a6a35f03740c451a586b63bb28c7c0331b22014c8f64e8b82320be26decdbd0f890106020924294ff3b6c53f45fd8bfa3a2a53fc61d175d17d62fa8a7ea2b706341b188a6a29f160496750dd9ee2109458f50c788be030a862d1c307f542e621390b587a213f2838cd73251a1b0a7ddc13101d64a5a79ec249048e41c2371c51b0dc53b167dd8b129cc73b2c79e8b1f13d20a145c548b5916a3b1458f8e6313d13f163a98de899070fa4053827298e731cc50b844919053ec650d8303141130de61b827f1515289e513829705320a044fa4fa7a2b6453c32e914c9efb016c0ed47d38fa640340f68fea8fa708140f590fa8f233e9c7e242a78f221f4c1534edb9f623df2765cedb05320a0414989c4916b3b2c45a82970532272a81ad035052e0a045fc4f719ee20a5c1408293165142ce81c904396ba09ec606503985020a4c5955035981a09f4673502d82920d227b8cf71169e09f45964fed80be07627e3d2ad1fbd08ee878823b21893f16863823920853eee14c89cc9f630a6414b8a3c9f5f08143e7c5fb14fe1f3c30a4fa7849e08ec81a4f978e624b7a7c3cee90b4d3dce15d80e29eb31a9455a4f1982f23c641394edb9db6274413d89fe9db709fc1488b2c8fdf1fbc3954e9f9f2e3b6c7ac8f731f0e17142e18e9f1ee647dc7c34f979db63d647b980c71f0d289e5138a4504fa27fa7c3c73125be3df652a829519cd3dce0458f649ee30a3c13d8bfe9ecb29541488b5c9d973b2c45a89d09ebb19748be4f5b9eba3d6a7accedb1eb21cc496f8edb05020a6414b8a3d23ee2fe27aec6610cbe42e27add0b50cba42ca7acc2930532022c4e64f558e9e1b1276dcbaf0be23b6c1098731240e399a7a6c83d11513cf679e8287053e27527a5d1af038520a63ea882923e13b6e76d832101163c6a79ec9c3051a2c2276dcedb0c393cd60ca8ee69e5b10bc02f83e89e372c4c14f89de9ccf399c589416b914222ac3f8881305d605ac1d14f19867a01ec9804f05867a08ba3d4c7470e8a0af415d833b01b20622371c5730c5d187630e82a113bd18763d489dc884b1094145829d161110965888287170502f630e8091017a109421380730bf218cc447882310f61b8c1fd48898c3a024432e80b9084e17e47078885111221ec8e886db0c61022e0458ef782fe02fa776d29f24062052773c76126462052770d26d00cd3b760298ec29db747dc76bcb8505162e72768ced1051a0a2c4ee4ed197060a844ea4ecf840a3ff2429c8530b4d1b260e48d82811717142e187471d6602fc3bf809f0ca9021e35286c88007022c00180869d8700d47614ecd8292150a765c29505222d3a762cec513ba0a744e14ec5853e0a845884ec380ce484c44f4ec1827a0d1275fc09f04e53af6439889b0cc53aee1448b8a9d730d9c6754eb797222e741ae8bb29d6b09bc32a4eb382f202fa758c0d905793ab601a805114fe17d40334ea98cc22eba750ceb3078d3a7e22b86549d3710bc43b4e919d22093412590429d2340e412790dc9d0f010c0d94e7183da08147f64e67853a2e72731c29b1745396e60f85fb1cad379660f881980a2205c4108819235a1e5c4438de49caf4d4c7074e53850e2eba721c5e526a91f7e1da87de9c83500c9b54e3da4b64fe2712c58f2759386639c93be885b189421642b58bb60ad22d0c5470b410b0601f82c0964f178c5934e1580760f1a55ac74f1569383e2f18ea09bff17b4a024dfb88924e926fbc18f27b5) (ReplayFast.packedGroup 6 0x19563ad875f1a9d022e32a80bf02fe049498180a1013a022c04d8ab0a47b3384674850519bd2ac6558919f13b2067c9d5869aa46f141c60348c381aa230a909c50719c147265688ceb182a3392461c8c327cd3d9686e8ab698970d6c5744b8f8bd23b0a583c18d06b6479c9a38154959b1d6432387390e6218ec39f87170d3619ec2a284ff0b3e0f44438886d114a20dc36286a517ba4bdc64648c38bb60af232ac8c50e7e02fc0bf809d0136028498189d9033e06bc558802b0caa0c6c97682b11186048a555c35b069a2aaa55dcacd15760d3c6254acd86b60d345664655817e4c0c04580a1233e195434d4ab18ba22e3a32ac0bf013a031c98189d90caa3acc92382110242058c17e819f088a026c280873125be146c91e91c9160e319c7b28d4f19d20a2c5584b078e624b7c9098b07246e0a2c5e78ab186b60d745584b0799ce31941ad835d160d27663a387390e8a1cc44ec52478e8e1ce43a28731248d496e1a483828cab195405f80a12606467c045869a9d7f0a2c6054655817e02743a387390e8a1cc432a89d98426083418d92468cab4c0c06380bf0142146c1a58445013602740bf8eb30a021cc496f819f2392195491e92131eca0bf44ec8ebe8cab1d1c39c87450e621cfc6c1831b24f2048c32a85d7275548f66058ce505163522909c0c7088a02fc050809b013a3acc39892df247a19542eb93ab01f2484c97d523d8ba2276407c921385fa3cd491b51c98e7215fc25c84cf0a7e470e2168416a087256c479835b127140e633e923c9ecb3cd467448c5918a40e47b2904284e31d1c3a2826f04e2470a7b2c0870c920a4e1498f6480b301641f45043918a40e4043921304fe472281cd04323ee231481c8086a4870ab49c25043a60647dc04388c52085109605f809f08493b6e03d8188918b2314043873125be490c76d5247a4f20772921d1f7010e231439892df206948de5688c4f182a33aa4ecc60104212316981873125be021c462873125be276404352298dc24e54681521f831a03ac50f4ecd89b619ec34b4c2d985a05924b0d2490d2d253e1df83bd12c23b344a752178ace14ea8ced19d27f948569e486a51441484e4fb82911655480e1e884fea1ef4f641984a2387a24bda50fc6df0aa204cc87b48d78dc2235692a85a6890b235446b8a1f144612142ef511982924462492c56727d1248e3ac858b124a475449151198ace481275dc18f02623aec90c8330846f446411b4e67a7a24f3a518c2ad146106fe48a89130bbd021e7339303037e021c48040218c8a191c39f8483022214544f084fd251e00841f441f9821e0c6c09541bf810e1cc496f9207062e399c32281d7017a06d45cb8b85162606fc8cc8ffb03f23f7a8f3c18d06b60e8a480c9011739399e7338bae9d3f3a7c09651df832611242d351db8aa6477a8d2c30d2349471e6e48f54a33f173c2ea8654a1ef055c3dcc7b920a923a61ad88e89f2f2054351941110153c662ac91e6982b1d3c60a4ed784264ca497d4ebf83ba084274fc1110a41399e0438ed70e624b7c04391c6982b063c2d14b8f8bae19525c6c3511e692e1e0d081a505e91b1e94686c68b470da42ab8b810b45217e2c78d970dbe217c45f4b7da5be398a37ec64f0df92c562228426961f06543b083071543141c2d389ed10e1120e28a8482810f021c3248bae944f27842ef4485890a29b24f6c8a5279127ae0e5806093cb0bfc513461d8b0e105a043c08723ee18724f0c3bf077613da48cc34d1e69245e0d283bf0d0a177a043cf97010d1b2e48b89190bbd021e3248baf1cce1b2c043920b1759021e32486cb017a18445d78b131762183c4f0891524b61cc49038317172e194c5d283ab05fa06d404f873f088e27945d3808709062ea428391db03ee43ba043c649175e1d5c17e87470e8a140408f8515010e06245d488a11e321fc44f3c1bd27a9279655085530aaa2ecc9158aa293c3068c0d08ebe8e3319ec34d46cb8c922782241c48324951b1e36587190d8d278e38a869893c30a4c5d749db87a22a623e0c7c118291ea64ed827d0f51276e5fc827f1479240e1938ee4920324045c24889827e0592266c10f25da04ac09180d5099a2f1a05ec889017912d608890b4817b12d405e890313b309fc13e8a3c93af1d644f049ab831e26ca481c4b5017a2e74480c28913bd12d674f9303096a02f474f88c58c921ea64fb829517f112d674f8649170909ee07584b4817b02f43d4827b05223a7c32489f711134c0c74f487382224df23d4ce9f25ea02f43d4827f260627323d4c649165502f674f80bd0f522e245d647a99d3e192497a80bd0f4a1b8c58e930313cd1e963088698817b231434980bc8bc3044428a93a8817b3a7c9a88e9f260618ec74f86490c8e4bd43088731240e0bf418b88c5170a162c2e181d707560d2c2e389eb13ae1ea44f687590f4a02f44d5919f0b02178414289d913b606fc15690f6817b3a7c3248731240e4bd430889eb0eb20eac1a582fd1ae602f42808b808f4b27b42cd87390e6218ec2ab85491356467c3d2828513b227944ed8a930dc24e544f147a58e7218ec5be8a93163517865868b0f0d4a1b84a0888b120a902f674f86490e62481c97a89d70c2227ac3ac88c507560d2c17e86470cae178431d873f1ae6063c9f68fc110da21bc4398b81106e22643d2850720aa)) (q (ReplayFast.packedGroup 6 0x18ec0828111021e25841ee8801117e2bec1868303188a2f946438c8d19221d3c2c58193071a1b8422485070d46235257dc73125be231468986470222043c4b083dd0c76022c0828801117e05dc57d834b070619a42228be317aa064c6008aa1192130060c987590b1633ac550929719712a863ac8aa097c70a240c8875b252a203c40887f510ea2f8c5f28b8315392f8e2d385a50a0e14242a292cf1831276608681b113b12bee087810b05720444323873125be18ec13181a7117e19a42228b0f15f62f569538cbb186a48a45f24afb8e624b7c088810f034e2c3c31d858b0eb233ac5ea8c8719220e3437086a315f603a25eac1a70e624b7c31d935a961f0a240c88b0f186a2f94611940d17e52c3e0c8828913ba504c1ae880f1e6a1fb428382d917e20ab45f149dd85122fac5878c28917f18ec9a9858b0eb2064c4408c5b1876314462a886d0892141c2d3488185122f545e88bcb08922c3a400cc330fbe319c4b1874926aa1d4c65f8c011a0e325c1c686e1055a1a9c44088bf0fea20044ee82ec87bb258408781111a26191c39892df011618ec7d893951f2e0f741a58669088a30c45248a43145a286c3a7858b252d30c63ad8c3114c22a245128a352737164494b4c318eb6162c618850714f628cc51092978dc21caa1eec17707ba058c879c0fd0d310f7646292970362022c39892df0222043c4b093951f62344c9a8863b1f2e0f7452489b3148643cc51643dd8c763e5c323838b242a29844dd8a89144a0f7451a5215a5ba48527cbca191412281c1a88a15143228245088a070b161d647cb539598661f7c5238c67147229e4514819528194df613181af26f925860bb88c50e724a5c0d781b126fa09644b0537d821e042c0bb925f04be0d1411082bd0bb6469a94bc10d13b1201e0d8825c8ff31d1c3a2862704624a5c03b81888e570e343528303055a1cac3fc880726db2a74927c16f0669477e39c87470e8a1a2c33e834502f22d9494251d58566497c19c9263035e098a2c1c373276a19f42c150718326305c2d24f4d8dc21d5467ad2ef0b4930e62848553272d24de4908289126d305e2248cdc87bb16441ee4a8f8362098a4d8c6a5136127ce927905d016640224f8c74f13e647544f84a6394c6305c1448cf48fbf30e454743dd8dc21d3c35282ad117e20046bd43b38c761cfc27d84ff0a020f443628f4d25ed00361d9855706d235cc437889920aa1b7436d871d1f8221c4452875301d241c42fc85e31b8622143bd887b001a0f723c6c75923be12ce2598870838b187c2fc85e30f861f7c3c6826b00aa071268bc449180532664df8a8f1a4e35ca61acd17051230d25f5cc9905122faa9b5c37d0e721cc49db519da33a4c5a9adc74f071e1a9465a82ad0dc20d5477887ef8fde0b6256dc35306aa2b6a9aac2890322319c61c8be917ea5034613496386ba0d5465f48e191c224bc1448962a6a7315c1448bd6a54f1d6c953534d8122023c6094be599260a245f24c3398662a1a50fc369143d4d1e1b48cda9b931d3c0c8830d282637249e4533f8a2e049a5bfcb7f1ea930761468c1ca6470c0c6454c4598b60c0c64c4c3b987647546224f2d8a02191439f8669004206c47969399246e0a249094d0999fe120c6844c219852120c61052d3832a4c8c0ca8ee7267e28641a88a06a42b1d640ca85a710e2229490a86c498631d640ca85a710f2204c436933f1861168e960875925a629244d985a314114d161ae8ee6a67f3b9ca098a3b869a28ea969c9af1dcd344e969873125be344a969c08b0e624b7c969512d8e7e045c97680ad225a00aa997c2891e6a0d345fa4919948e246451c52db8116295c963c73125be4b6a68dd2c711c930e661c82891a35214e3ac86a30a0e214a993d2d70d314c7e144830d060e2f2a98cc28905fe2fa27d8d3191f62291a98cd319061a0c1c5025319a766319a987cf4d084d01062f68040a6171124694522f8ea62a624e0c379245d19be3378f54935f27041ae8363135d27064e0835b14314b1e4b282891265237e46f88e1251d4a36494828912b534163ad875714892f3668289ee958b2b14150828d1799341650b828b141130c65028a111432281c352858f2821309660a8d50947f309451f89fa94ef30c453b4c25984a0a341448d04986330c415092c6984b2fec1508c2494ef4a345424a3f947e0a2c53b53098512302a010c50926120a24909802119bd4c26284923700423012982ca5325bb141c2848a4f0042293296dcce90512303a619cc3305123452954d2d31a2751549544c319a260a2461852d394aa28f414589f6a58f0a345fe52c1832a26aa946c9fd0516290a15ac73f056a0bdc946928ea573403c059906ca5630d5456452ad98160a2452952a9981a0a2467352a78e9e345a94fc461082546be1a98cb4a25b1d1c3a280d9235d43ce3a78de8a16f42dc87982cd2259160e39c873106fa1c5c2c1869a8ebf1d7c1d1529780f649ba94ac75b07454a3601482bea4c7407c931926e997b19f415e4ad9814210f255dcabb18b232f41a98ad8a507456432e9156a3df00cc8f7527b8bd23b72937c627046149b600a81af25b5498e01282bea4c317fc1f24ab19e6a2ac243bc05f10ed0ad608b82b4959f0d341ad835d159d497e0d1819f04b949764bb924792e6141c4b64ebf861a3282558cebf1a91) (ReplayFast.packedGroup 6 0xe340068877034e0b946898647011618ec1ee8c33254e30d49a98be50d4a0c0c3348445090a071465d8cf306aa4e6a242cbe5060630d4953863b161e48a465d43dd918a1cc496f838d001a21dc0d882e51a261914321925f0c761cfc0c987ef09ba0f7424284950b421f842d183030fbd1f862418515144d168e2d187df990e323c1aa86e11871168e3ac858b1eb2168c65b45a18eb2064c323873125be1cfc5f5930b188a259c352928f1a1214247c344958eb2162c323873125be18ec39f893718b630ec947886d090641c42a98c52890b13740c981b10e624b7c31d873f05124c7c9a88485092a0d74a098fa51e6a202c28085091246492c947848b0906306a24ac73f17ee24d41a6928f1e6a14246104485a63e0a240c9873f126e2f2c5ed928f1eb2120c5e943dd8326231439892df10ee06c4689864724be022c39f8d1b1a4e1f7c531939318ce258c9478753090a120c65f8cfd0dc2154c67a400d85ca0e3468986470e624b7c04588c50e7e0cac006831b1b064bb408b83dd077e346c49b85a111c21ce431d858b0eb21f844af895d129e259c49386a30dbe12541c892548fc30a2449a892d0a0e37221eec2b324be20020e2c647269a18ec39f82890322504c609880f1022229441e8f550a0213f433483d11629003639892df001a33941729309001b0f74172838d1a26191c39892df118a1fbc46a8c1711aa064c3ac832b0c8e1cc496f823303be18ec39f88d7189e00341818bdd191a25044a1808f100e2afc1b485571ae63f0454c887110da21bc1e888a50fc220dc44c939927e64154280871d0db60714360400d8e624b7c62781930eb2195c0ef863b0e7e23740488807001a2afc3528f59119e2b4c28093a909fa2b541e88549245d00363ac855700192376323873125be337246bc8d50e624b7c67548d58c8e0a2498f8d170326191c31d873f182223541ae94131e6a2044280883d09fa0f446018091084d23560c987590c761cfc5e58bd11eb202445e988070a2a2a9c27e855713b5201e39c863b0e7e0dc4932813d068a15148fc920315311fbe1ee82e51a26191c39892df0fde313c60b81930e624b7c4038c9111a71a941819213119f1d647c3480783261cc496f932315411fbe1728d130c8e0a2468b82e507ba4c7c4628d130fde1cc496f880706ba3cb479a48078c8e22023f7c73125be33ac323930b13b9121631d873f26320d7440a8f351022140441e90b887bb4b1c172c38d1a26191c39892df0116231431d873f07ba0b9418d8d8325da0aac90785a1090a21dc0d3880714c24a9c5448a43142a28d453a859107160c341ae86e10d461fba403cd130e7e0b946c1873125be0e341ee8669088a1214323831b25da483c2d082ab0116201c52c48778ff20972403c647147a1ce431d8195100e0c341ae8fa51542205453989fb14ba28cc40580990dc23d342a29368900f06541c587590b16284450385070d46235a242cd130c8e0e34172873f1b060f7418d92ed241e168439892df011630cc3ef8a791a4e12122d0c73f10ee13fa242c7530e624b7c0458a47032a28e46338d1b06361cfc976920f118a344c321926d0c8e497c39c8de9137e1fe4896825f04ba04ec2668a6d259e2a042d08a6e85cb0f7439892df011618ec17284851492290c5168a0914361d3c2c585a386aa4a5a242c08b0e624b7c1ee82e51a26191c31d875b090a29845448a25142a28d42c8835d252d1216045873125be0f741728fb1118a344c1c685a326a2065446a858b0eb6191c32286430e624b7c39c863b0e7e4b4c280850909fa0f44403834b07062054407881110161fe43f68875107a09742d28961034e06c42a2854913e2121416c92f71461201e54793048b47022c39892df07ba0b947d88d130c8e18ec7cb88bf18620d7451d42e59f6230cc3ef8a01148e319c4b18a391452205437082ad10161ffc92782e487bb344c3228643118a497c04587390e7e0f7418d92ed0566168c1b88339067609740d888df0bbe245c33483bd11ce234c4678543088a4fb446e45a3951e0e221eec73125be022c1ee8a3c801b003454c43dd900e022c39892df1f620f741c68d13118a168c54489fd26a228943528a150c8e29843ad863b0e7e0ecc8fc89b906e226ec8f3880f1022229441e86c525ee140485a49b986ba1ce439f8a8f068a237c09e8149090626ec53e921f14d5168e403808b0e624b7c7d8838d1a2623142d1834b06e24d4440a8811107a21d40ca86470c761cfc773850109fa0f444b08d731369258650192f714c9168e462808b24be344c1c683dd0e624b7c7d88807032a235432386450c862a3c96e9351032a1d6c9a287390e7e239c5018a2b14ca177c352848314e20ecc28491f91d82168a46ac6470c761cfc50c8a0d140a27bc04c8f59141e14549d484fd142619a41e88549088a48ba403c08b0e624b7c51e808b14a6022c39892df1a260f745058fb10c8a190c462925f032a22fc403834b06e24a5479a88110a0e21d453d8d731371201e5478806917f4d446894807832a201c46d8a7b1442177c7ac8fa514ce44645394807832a2a821eecd130c8e231492f873125be022c39f8d1b07ba0bf47d892ed0566045c400d1d5100e4a3a1eecc67148e1f7c1ae8c330ea6065440a88111a4e21d464c85a506e21514932438d9a26191c39892df0116))) (q (q (ReplayFast.packedGroup 6 0x25162bd8165248a146c28f869891cb269c4b282a111c9250e5a889d305422dea4a0d251082d235e46b8b60926f33ac1a68cc8924f0ef41dc84169247043c09149198b9e1a6a48bc3bd0772103a48aceb71227244c627836118d1244e1ac8eb891cf244c48a802a91c314146e448df8b9e016246eca4d1a620a8466f48d796662d645af89cd1b922d2246ac80f10161fd43ff924f05d122fe39c872d0ccd225e08782fa9103032403a48798a3e1db42d948778ed619b241fc3250d3520ee0fb81a89073014c32e85e3040a46f2313c5e51c29168e31385a2891f1ac424748078066225a0d4c5eb0351120e358848290031ae474547f98c0e3fb23f7c37527691f8e2c6934e8e2f4e3c8d044b38fc612cc6a585031a790c1638b830506120c44645430599420c1467443c3a3a60f0a259c7e30a1212ca3f1cd2f1a66141c69547e199f22b4c2a58cf6892b12543f08c0d0506339a3f0c287053a2fe23efc1770a7d1e3603e8539029510862f684208c03210c3cd41d78c02075a38bcb4916be0c1c59e45a38c023ad22d0c5e700a606aa2c1cef7025507be77b812483c346640f08fc683cb0334254928883c707940f18fe71fbe07c47f041e383de07f40f18ffa83df160c80641e583ca081c0f781fb217d07960f290bb03e643520f2c1ff03ca43ea2c1c1e71fd512d60f98eac8967141469c449596562d241458b5c8917148408884fe890b2d7c5ad850716b1109e8a690f903e640221eecfe307ba07cc0ff90bc87bb43ac0f2910887a3178c2f4917e835700cc8f681aa876710cc9044391a34e04aa1c6c25523c50cbe3c8808685cb20ec9f942e39a9e0c1c64f42dd9d3e048a15ac1330a9613a2135c6a505cd05563db8154838b0ff421e416f843604f41b8834682d7086c1b9825a813335cc90c93168117313c1448bce804306bc109400d9a264bac6898643118a497c39f80210636043c9768117001a49b404582b5004a26da045c5c901150036010831b0e7e4bb400688c50e721cc41b982b3151e1c5c34d84d709963f22045d25f0b8e06c4931825c80431cc496f809900422f949a981c51a26191c0b588c502de497c04588e1251e339418186a50c761cfc14481910eb62fcc6098b83069a16441d18f1b101e30ac3fa88a5270a308c24586c50a02492a010c16b013207140068d130c8e1cc496f88c504d6305c4628d13038a02640b5800d04d60b740108303118a344c135873125be322a010c8c524be344c0e2809902d605bc006826b05ba1914321873125be1cfc17181110fc20084566834b06fa0b946438c8f1f762afa172c759032612cc2d342e3a4261d640c985a710e20b8c1c8808f19161d640c985a710e221b42c58647065e0424172878a865f1e3467742e58fea18ec3528a9d10fe0cbc4f68cb885c727b45fd42dd8e624b7c627426b832605bc323873125be0a2498f826b1a2e1914321925f0e7e0b7408887e105c6205479a880b0a0214243ff89e109f62f845f793a1251e122c60d42dd85ba141c284892d18321a2c94742dd8eb23b9c2d3834d10e227b45f8426ba63e0a240c9864724be1cfc49b8bd1251e1124440848302222f4c28482e31dcd05be4ec826a82d702640e28d130c8e1cc496f808b1866349c531939318ce33a431d873f05124c645fa8be9265e0ab41a68501102a203c40887f5107a4e1421384b5184d02660e2800d1a26231492f873125be022c7d8809905ba238452189fd144a285451a875b0d4a0ab41a682e504d605ac98286c482d71a943ad88a102d61fc43ff8267153a05bc19842e58d4a1cc496f8a430eb6041408889d9153a29d494787f10d16228453585050d890b7604582dd0e624b7c51e42dd8132022c39892df1f62071468988c526a206543ac86470c8a190c92f863b0e7e0b7413592150fc20b8c1d18f3510221404284883d09fa27e45118a5a85c70d2c3fc825e85bb04444ec921484d706c443b409981161cc496f8fb1038a344c323863b0e7e30cc5318a01148e319c51c8a291a4e02643b08195055a0d3448c83a30a02203c40887f5107a4e1421384b514f107160068d130c8e231492f873125be022c3a387390e8a18ec1b98a8f04c6097c9be8583034e06bc10a8221038a0b941c688e126a64d345f2928f071e1a94181868b23be19f410492750cd204bc0bc8141088a2d94015812500c214041e883b319e62ff456b8cf90b22109c0c580eb107220fc3f687e30f7e0b74171826a87674d34144875b18264c3c362438d9a264d4468981c5118a00341b982630e624b7c92f8a8f0b0606bc172838d0e724df432387590e2e15148388c4f07ba21c445286450c861cfc1d987e11e5a2b321eec2fd060625148ef928e8767191c39892df01d232446778f2d0f190e363ac81930e621ce41b987170a8a4b7c144931f26a216944388879114a204c1d991e7071a2aa21d9c7590e624b7c5e5838d8d4a3cb436242e5a58e07160068d13118a1ce41b98a8f0b064df4323873125be022c7d892db038a298452189fd144a285446f89bb0eb622fc352867b23ce0ecc407930513da29d20e2c73125be022c51e81c501161cc496f88c5001a344c1b98a8f0b064b0496d87591f621ce438b8545117e169443892dd114a46944d886c4838b022c505400d918a1cfc1c6800d10ee071418d903925d90716462873125be) (ReplayFast.packedGroup 6 0x36c0e2c58d1a8105de0bb80db0032162c22283fd0a7a1204697417782ee006406d858b0b1e35c42c68d89088a0ff429e84c3081d05de06d858f0b1600646b8858d0ace362206dc6fb01b615cc00c89ee81b711142d84019888a00642d880db0af2006206dc49d01b61af434c401981b61af424e86990b1a162c2c780191b1211142b6858d0b16163c6c486eb093a0ff47b8867b0a79036e00c849d0e4216342c4817102da1c6c2c7858b02ee36244c8898f0e92036c57f8c7d01d607141a58f191b261bac37e86870d1a1c5421c8f712876100c6cf843288731bac37e86870d1a1c5431c8f7102f6100c219d1f50e9507160bb858f0032162c06d8aff18fa03ac3a4858d1b1212742c481c51b4a3924a1d84330b1a162c2c78d89195e1f5c77882ad19aa10de0a486f5068910ce35792a1021e19f46fe8149140247ec21b8188838b0da41ad8d931a061a1c346883f0751036e0bb80190b1e162c24e858d1b121d2421c8d93027e31f406d8433089e1a740e2835d1a0613f619283a8889f163c2c5867d0cf24a841a28caf19aa0d541568ef08867127400c81770b16163c2c68d890872036c1a581c50d3a19e42c5858f02ee00642c68c951b1107162c7858b088a17bc21988411b1e197c7d484a91e9d036e2c6858b0b1e362409f87490b12111433d849724e21a7495080db0b8a21046c781c50dea0d141a493c506e202ac11d4439827e30fc2b8943b02c910ce2c7858b088a17bc4208d8f0cbe3d3c7378f2f287605847d484a51f7907162c7858b19aa31f465782bb055a3c0c32d8f0682ef1bec00c858d0b1e11145064019803216342c58d41088a145c2d9401982ee06142c481c50cee05fc0bc849d088a0ff467d843b07760f8421985190d5a1d2c27d86f30a6a00642074433893a1a620e2c17702fe1cfc21c84fd0a321cfc0bb817f087213fc33d8445086e05e424e8cfb0d2a17bc2094177889e11145078177089e071427784450c9610cc29e856d2471192e28c8176838b11140e240198bde0f3c00c85de889f05dc28b89fa82ef05dc2c6858b088a16cc6a04441893a3d3c7d984af094239bc93f8fa882ef1114507817707fa0e7a0bbc44502ee19ec39f89e10c96193c4b885de873f17bc2f8839f08823cdc2278f48888311044ed8f7b1d1a196c42244419046205c416884313b20cb474e439f8be23e041cf8fc282ef1cfc22084fb086605da4b8c58b0df625c2350c14300550ffe1ff921682ef05dc0bf86a10a85283e1fe843e886b05e421a8542888313e427b817f0e7e1102506c8791b15281e2b98d56940b15cc2d6453d8a7614f439c9378940739cc8eb4a0182924bca4fec6ef0de6177a4fdc58d0b163502335c7650cd5113e32d844e93f3219c2ae439f873e3a8a4f8c03b07ee211e41583c6889f16442c589db089e210c41648418b22163c2c58d610e92191c43b43f58b1a162c2b7857b1a810e7e2c8858d0b1619842278841108e208c44583f50b720e7a4ecc5910b1627621fbc5910b1a0fda4f7c58d1a5927b6260927e93bb163c2c584a30a1a11e442bc84910ad276e2c8858d0c3e0fd21ebc5910b1e0f5a1fbc07307ed11e62c6858f019a11e24ecc65b089d274e2c585911a450f6602983d8908b16442c5884493a3187c1fd49cb80a247aa023c047236101b628c806c938b1d742d249bf832a3b4237ec6870d1a1bf24dcc05f137126ee7eb81dc9373181c1f446818d0219fc3a54845865a211422749b191464152422c8451035269e22e866c8cef19e433b874a92cf17c434e49658dda0d224b1d3b90665167e3a985530dc24bbc2cf49618b2e16542cc8c6d18de119c63546ab9e2a3c4c0c446a98d561aa42ef495f863e46324aece31237638aa4a2c6af0d9101b635684fc80d712442a1400180da0004035457d8afa2cb44e88289169d09c6301874a825725144ae8271218e04ac78e877516f925764a2877527b9056e0ad8262928b09c48638944926f503c49b494fa48a0592138c57b02f205944708271128b04ac78e92a891c3117c06345a3958a2f322bec57d05420a2c4e2457d96520a344e542718c5e04841d6412b8af606cc13880f501f604ac47082710afa047428b857b036604ac0d180fb0732164c9e28189027e04ec0ad895f043e249c43e88e512ba27ac20285a304c523969af82790ca649822bec57b036609c42be90f291c3068c49392a483671db428f85ae825747dc13880fd01f603d42bd8f1d0256048431785af0afa1cbc398940323724a944f088e512f224e44ad896d11b223844b5412b8af606cc2d7812b0e624e320d9c1b304ba09c408e81b301f603d41cc8593033e25140dc85c9254a4acc12f494584e2067c08e857b0b2608440e5892710fb03ec07a8399254a253a0d9c27101f603d41cc859310fa04740908945033e4ca40d985c904224a940e5894f831204ec988494584e221f409083ad1e3a23148dc809f042622d243ec27101f603d42bd85af0e62249ca01930684e32514329857b02ca04ec09f887d121a048c13888c502f209cc12e82090b4748fc20b4271928a194c2bd81650276491428d8517121a147c2808eb3027a05a478e82710b46253c1bb825903c2083446b495fa4a208bc2e293c1082d25162bd8165027a04ec0bc91b9248a146c28f8169129e25124aec4532779253e1be934b045d)) (q (ReplayFast.packedGroup 6 0x2cc83f90532102187c2f48a73113d29d680e8fd11ffe409c30f803b0bd20f1c539c817103646d48e89453033512f65398fd11ffe409c01d94330bd212f2539c03500a6019c3c9879d171e4204a19911c87db172400d83bb077a406c8c28035235608cc83e9187016601cc2f483ec94df135c20b4a6d8e2a1a72533c37709f910ee22a83bb077a10ea0dbd1f7036d28661b68a1894cb0bc40ed41b792b606dc532483b862e043c41d82f694cb1844531c5db0b921a5a518c72f09fd24161de83bf12a228044b741b792b6298c4828a33036e009c2eb8a31045e1e42482c8d914ca1da496f890494cb1da49574a638e46256a530c379245929161bd927294771cb429d491d8e5a0eaa416c35710592416482829f123928e61de83bf1cd128d69788d7294671da496f4a318ed20dbc1d54a2d8436097a515c11109f1278635689e094531dc48f44a2781d63c62511c65307760ef4055844294430efc27d443b8c8e10ea4bdc3bb077a18ec31e844312f5286e05591949433238c1d54a13936e483c06e86389423170c2e78432941b144c2ba4129863e04a2502cb131407273414a8b4893ff277c14d8b9c8cb70d8c32d43138cb62b3c18949f58ee60c5c90349ef88aa19a24eccad119d6026465a49c7a772456a4e2c76b255d258e37089628cbf197c04c415f802e00540af814a931f263c52a829b19cd269e10d838304c5263e14e829f147925c652a828713ed257e9b38416928727345a48289165524961b892aa915b4c0c24a48a1952e3f145a14893968603bc5b048458a2a492a41fc56d080918ae315833f04611f1641f87c4908319ec34e47c598b21f1450b483f907e282414f8b30907f0a7415089c690771cbc903482d8ea6155c8ce480384923a423f2c67b09311cc639f87310dad1a36343868d0bbd0e9e1bb83a68fb71f6c3308f5c8fb745ec32f91828fa311347e247c585362cda3d5c7ab12851f0e43e81268f571eac14f829d148d1eae545829b1a311e0e38a89668efb02dc0a780028dcb17543724749915a1d24142828314891d264ff829b17fd1cae01d85e50bf63a82006c64900191c9612582da8e1f1cbc740445b83ea4bfa21fc0a10c8e116c21f44fb82221ab428c84fa8e0f063c2a585a48e03064c4fa46fd8eca4aba122c34b048a3a42043c0870ccd046635c811888db11b460f46e5843e23222bac5750c271d9c2d742a38fb61f9415241c183da197412785fb0bc6193c13387db0fa2221c3f281c10c260c1c1514439805e10e2361c42b13711a86357895e8d2b0c841d3467982620d5c0ac44fd8ede13f2336c18f0a9627149a485308cb72acc5678adb158d19662998c408c9f099c5f3464b8b2e4cc22dbc379265916ce24089248b5b1dc44d345899f8a319a198c131066115c62f68da6866b1c7419a43a98ee60ea229ec37924e514be2e185cf0d3903be1aa80ee845308a403b8eda87f314c429786e507f111062f5844089370584131444fa6ae000a220c03904aa280a219d28f0ccd0cce70481c285b700dc0a780888487090c3a28733088a19b40c385930b32030ca0442439f1e0b6c7a280750bca0ccc74c80c1007e0f1c40b88210f46206c8e88417236a0b6c7a283331d32030401f80750bca489c1218ee31c523efc5f39433051a36d2121d2271dc638a41218fbe85b701d46f18e2906663a64060803705b63efc2f1804d080e3ddc30f8073076a165c2ca8599086611047b0804f03320f941f3877d0022173c00f87d10f86126c6c38fa305be19d415e8efe888338a41998e99018200dc7df8439816620e2199c3331bc50fb69ac889e866738a419981f701660fb47b0918f00e90fb60fb843300720ccc2cb859907da3b2421c8f77244e3b8c1338070887301cc0598039066602143d087cb10763efa219c5970b3201440298892866709247df42db819a032c77f92591f4504d63a9870680e301c409a42178286038a09ac1350b6e16d47a58216826b464409a87c50b7246d410b41359b7a4642077c303055a1a94370874f08661fac45088b105b60b647aa86c30e061c0401e84ad0bc610e44018d7b066a0ccc0b881350c420904395865901de1e0c3d544398dc20ab418184330d4a22843f582db1eaa140407287f5153a041409244358ee6199a219c7f10ffe4db2207c557031e4e5a201c6910d12177a1cfc3990ca21d2a00cc445073e006443c93268033006428d839e803300642c8858d1a4211141cf85630b5910062b68400828f051c350439f8b16164400c8d2282ef0ddc99640dba6e21c0a00cc17707fa0e7c222801902ee036c9bd870f0ace1a720bbc58d0b1635042c6858f1a6e00643b8858d1a86145c06d858d088a05dc2f7865f088228146964177888a00643b381770d7a036c502869482ef163422289fb10f2351206dc01902ee1d9c3b684030cfa036c3ba8501081e144c34c440f8e5e1c942c6816d0e36163c6c68d011b1610cc6f9858f0b1a10d46804403803205dc3ba87670eda036c33e872f0e4216340b6871b0b1e11142018d8d1a02362c2d685450866103c21ac2fd060e4bb465644338b1a163c1a5836306a22bf44718cd2881f1c0c98992948807006433d81c58e5e492a0bbc58b038a036e33d80190e621cb422283fd087610d421f4019880605dc06d80190b16159c697440381b627ea0bbc58b02ee) (ReplayFast.packedGroup 6 0x56408190a284a30d8c2bc8998847b021410c823d04a209f44ad83630af225e213ec14d0bb600a400d923104fa040c15a831705790ad653682d514e509f627e8c6684a315cc042423d810a08642b9814d012625ac0acc02900360efc24e823c810b053423582190052006c1df808512da0564049896b047b02542508103214d05660ac898b09fa256c1ad893a82b3140c4d184fd12b60d6c49e409587720efc25184af22c102162358545077a0efc042809513222634500856912a626643708d7b0ea60d5c9b94095810a127410c83bb077e02540ba8159047a137c81d82d509ae40c211ed03d05aa135c8194159804e175c1dc83bf02b2137c81e90771ba608cc1af823d036e08b48284159804e175c1dc83bb20e640ec6e9823d04660d7c1e9904e812b02540a7849d0bb600a41dc83bb077a0efc13e84df09ae29b484290a904a217b430c835b059e0af415f895b02b2425213ec49d09ae053c2ed802907720ef41df8a6d215a421c1288dd306b60b3c15e82bf12b6426c0acca010632267204ac49d07760efc2b58073012600ec1e28817104621241fd89d10b7a45bc24e84df08fa033426b90a481270ee41dd83bf22c2137c8ae40858432025404289a312fe288c49784fd12b610ec14589a0810b02542358219083a02144be8a23125a0ef404988db087e0a2c4ca409394460a244964085843211ac04a841d24ba02144b48a231251021614480850d1e0eba042c159011a024c0ba8761031e04cc2a283bb077a09f414582b510ba02147628445087a25a2042c49d0a8a0ee4042417587760efc83484df20d502160998037010a1e643cf879b0f46208c8df884310420fe422883c502ea436215ac86d0f661c1c239841f056905660ac856b0ec20e2c0c781330b1a09f414587bd0f161ed44368473056a1c1c039841f806e0214300845082b30eec1df84e309ca459a04ac49d08d608642a2857f012a056420ec95b09fa49720acc15912d9106e1b18761031e169443788990c4505d63b0818f1d8a26fc16985ba82b31d841c5818f0266163424e83bb077e0ebc2b581590836459c271852b0f1605d49c1441b8a4e106c9c141598ad60eec1df8159084614ac8b343af86c60d6c49f415982e61d841c5818f026616341dc83bb0ad605d42118ec5137e436c8ae82d308b5025609983af07720eec4d18991119a269436f8577071606341b1856b083a1edc40487e302ae05642988423006e033486d915d012a205c2b8441d86c61d542ed85c90bae174445d870504c6200c36541758ad60eec1df841b083a107c8b3817509c2220a2bbc4fd12b515ae1dd83bd077e459426f916a88d7140448742198a02243c474896b0bb6172410c86bd0e2a1a5a10cc21905fa176c2e487150d2e11ac95087d9064a0d2c4ad856b131a267c4a493850fe2202c40a915b133615dc47c47d99272086438a85db0b921a5c23592a105fa0d2c192895b0fba1fcc4cc87d927091fce2a28fa50c4622dc45e87f510264e148ad89910aee23da3eec545129a3e94311894b117a15dc409915b11dd1f662a287f30fe2226440588150c4615cc4d246238dbe1d54381456b877a0efc500856b070511ae2ed85c90e2a1a5c014846a843324e447485010bb600a44a882bd0432265c26b81288433176c01482bf06720cac1dd83ed0fb2086431187dd14ea29e482d82d3206129d61dd83bd215e0b4c8a147dda22a0b4c845462387720eec89b82d3215108661dc83bb077a437c87290c1207601cc311823904321f7440f862721d11f661dc83bf09be1f6453a83b9077a0efc1699033215a42c48468a7980e600e42f6823f0c460f24753881694eb438c81e90c3248243b23ecc3b9077a0efc8a290d120be445c89d8073047e188c10c87d90659254649c895109ae29d24a8c9390e2a25444cc4a7587760efc5368a7305a6448426f912494e70eec1df90cb09be4322536c3bb077e424426f908e92a30ee41de85810ae6159c20988f71322263422293ec8a4f21742c784df09ca149a487c3bb077e28aa474c49d0bb6172453648e782fa1d2a1f6c4d707d90bd635782f4919704f41a0447f8b1e163423f465b91d2243a189c65b06251e76308895a8f2715fc20b44bd81fa136a235c31f05790fb6014801b178501c601c807087a706dc1164235877208d48bf9017077645e483c8439230108d623581b707a600a401180270bae006c1f688e7045a08d21f6c46b036e24a44ad84bd06d60ddc1bc893912a223cc4bc879311b20fb4146890b25ea25d23c9c0c7088a117c7e28972897b0f4c131446b88d6077c1dd87930bda010425e82951fa23b7483e479387a60eec7f290e7207e014c0598b8f21e112f6123804088d70ee41de890b05360a7446c929f12e90fb614d8285036e24a21e9c5c9003606e48d584bd0f260f4c34a893912b64a34821835d069a25e46ba895087a712f42e4801b235608cc0dc83ed07760efc46c8ef709f225b406388cb075e0ef422b896907a61e748108fd108d601cc80e446b807602143cc87a30ef2208423583c48f3b2364063846112ea115c4b4863d08be25cc22281df171e3b0c2f28ebd032a1a544ad4793897a172400d91ab046606e40ef83ed077a403c8b6803500a629cc03387930f3a38c48364a73a57212f62e4801b235608cc0dc81df07da0ef412c84bd14ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114600c8f92887f00647c6443d80323be221dc0191d1d108e00c8e1a883f00647cc441d80323db220dc0191f090fee00c8f5687f300647c443ed803606fc95243dd8e9e2e02153c1ed054d0f4e2b38716878b0694461429384660a4a1dfc38f1c490ef60ff85a0877710642b7840487731d9c99042f5863a0bd21afc131144d01b6088806c866b067c0d081e0860314248e242e9882620fc20c429d92ca0dfa0dfc5dd033e172c2ec85d303461e4492f81be852f1544311427d866a0ba211ec3250d3108d636686d10e9508665b684e6836f353457185511a81056625884a922a5020e2fd85e703ce185a014c54f0ab215546ca40278e9215f2011c01b0d121a4471e401b847a009c00d829d0601006e00d81590046256c19189068047009c145801b23ee248200dc01b004e056414b879c80370ee413e801b0bb600a41df83bd14020afc2918545004e06dc0ac808312da24142b1897306be2e8c43887f524864a844a3401b810608d40ac851f12e6020c11a81590a3a0ee410c802712da25bc4b5846706be06dc0ac80230b92174400d83bf22920c9c18f81b91216076c1ee43b99442056213ec9170433020c11a81590a3e25cc01386570432118c51188d1060108661808445004e06dc0418f3505160d2c1ae835b069a086413e893511fe255404f8d9884fb249c2c2825f11d6086c47842198cb6247c9348910804f086401381590046174413e81dd1d5509f613e89748433009c48580230ba2076c2e4801b03720782013c08312ea08d40ac86af063e4a84350830107760efc70181b70106176c014851f0a3a009c951864912e625ac15f89390656476c10c89791e2236a2013c1590a3a4a8418f85db0052009c2eb801b128a0f1408183b90426259c116936b28010f160ac831f12450ee62ed80290b92006c0818e2f26721a721d7c57903650c661568eba84fb27140ac41b785fa056404181b7046a1474191895b0bb600a42e4801b04fa4a8449182bf020649a434e423d82b21af446c8301073608f494689c512e90c063ce8158836f05644858319036e4a8c3508947060224e218cc30b127105660ac85db0b921a6a128c6a506063d5210cc96d08ce24120bac6a5060e1b120acca6307720ef43c9412f8ece2e2a04ac00d0ccd024e1ae830d1029023618890dc810b0d5c94c40838a02243c0468501010602149f28972810b024c042896c811b166c92e808d11e625b4281809506960ebc27e895b06b624fc347893a812b020c28083b9077e0254097815909b603944bc854b031e1d4c8f9412f92da140c347896a812b02543b0879c812b25b42818083012a28e43478984812b020c28085db0b920ee41df869d09b625bc04a855712f1025607283bd077e28049c7853b1c5e04bc36c92a109d21ecc3db87ff11761c0c49f8955273e2532049d25d0a02020c2ed85c9036615d434b408d811a25b4280808327ca024c28189728127024c4b5408d812602140464093810614041dc83bf0979023610c812b132102164bb850512d5020e046859b08d6491c04181750b0223ca041c46b011a166c042925d0bb600a415e80830b92006c0dc81750a020c7404a4085810a094404984fd2542256c13ec93905fe251a128c46b011a166c92e81750d1e25e4041808502ea1274347827d06d2094213ec93f075e09462e4801b03720c9c1dd83bf223e44bc898850f09be033c33a885708f505d6046850102ea0944487821884a3140c283898a8433260c284899682eb023428089e102b325b4281896a810b020c04280830a02024c2e4801b03720c9c04ac4d70259024e046859b0a02243c92e408d812a15cc235925d011a020c28083ed0b92006c0dc83270259023604a857302b211ac4c8849d011a024c0ba803b04fa024c28888590789023604a857302b226942c088fb08d6023492e41598afe02564b9896b04a205642828977029a020c042857912f20ebc04a40858bb61e0a041c15907a6140c04282190b1e137404182ab07720ef492e896b254215fc2c08567128e25e4479896f071e04243a984130266063c222845508c21c1c4b4831911b10f4e10c8972810b08644ba808512e50ebe1a5808d86c615da042c21902b2020c155835f0eba140c2c784dd24ba25ac950857f0b02159c4a3897911e625bc1c786a71ae6063c36f886d010a023443f435f87760ef42228447089a25a456c88d886334a7443642b584c609741b58230811b18fc31d87290e3e140c2c7854507760ef4099866d09c61e2c046897b088615fc4c0892b083606da11ec2a1051a06dc4ad8611126502163ae84470c7a021210cc15901060aac2c785790ae615ec2b1897912d623cc4b78d970a0a04cc4318977254221e44a3845f08a60e3c08488d912d2062c04887be810b220c43a8706810711ac4b6808504a20ad404185810afe23fa041c08504320944041831911f608f428388fc8633021412885810569020e0498175007615ac03982b5093a160447d850711fa0f1427e882112b61e8c044829501050ad62ed85c90d3a0ad4281858511e90ad62c288fa84fb176c2e4878484a315ec479423d89fa256c1ae88ec810b02140ac850512d615cc04281590a0e14144c386bd0afe298a0acc46b12d902162358219010a08f44cb81590ae6260a0acc14d012a09442bb4095893a00a41dc801b012a) (ReplayFast.packedGroup 6 0x1a62233c2fd018a00a4121871508ea164c2ca84cb0b0e001c0a682d3058e37d47498e7b006e19f434e82bb0bde3a9419c8e851cf212a466c432d85fa1d040c181bd05f20cb21eac0e507a700146fa432d85fa00a412187d7154a16fc73d82c31cfd0bee1f38dd085c303940914181904621240c042cf83ee4bfa124c2411bad031606282491c8e0b3c725424985a60b5478540c59cfa38ec1688e7e8107137c17d8827283101a60c18126807b0f5420240298bba031401e80290306092404180691d09020e062803d1b6e39d403a8029093a020a124c03d018a36dc73a8029093a133c742807501070b849f5403d807a01d2034c4d9024900f6041803d0052133c3c0403d8192079c014849d007a01049f582491bd500f6041803d0bce03240f3804d1b9a01440348797111a0dec30a40838052001c26c84d10192079c06280830d7a164c2cb849f041a1212041c029000e136400280c90106222c40f832d1c190dee32e8f5085f7137c8f842778b26166463942618756168a0bac5071a7d059e2cb85951e123d4c7d540c5988603040c385930b32473c0b38fb7030e164c2cc80c52812376a0b3c545030e164c0be859902ca02fc23194091c3a054405989b4818750242318f8a8053151439d81830e8200a444081bd09760dec36a82770be24ec417d80c3065227040da40c3910206f43a0818306f612ec36a82770be24ec417d852d04c2059c23382fd0a02030c3a281870b26165c2ca859906421f8413c875b02ea22a445588551026479c57b8af315d62bd4557819502120f4c2948d9c84ef22040de807505c2083413b437b910206f403a837b03e209dc9408c43041d14b613080c30b2616545618ca70a9632a21bdc37b1e1a220403a82611f22371225dc881097609dc0de8183024a310c10644bb80ea060c25d82e0893f3d0474a804104923ed2233c2610186164c2ca8af886f7060c8f08e6d024909de13080c30b26165413b42e1837a17cc0f98db684ef2a6c5b4854b16cd098617085ef04c2129c13b42e184c2129424f84a703061d047278f4102423c346e68075110203040f981bd1d0a0be410787d71dea0b841628b2e84c33d9c1308f3f096212ac72f8f9f02423c446ee82af80ea22044e58c1e84c33d9c2f78261284a397a130cf67246618da014c0c300520abc13040298b261654014837b0a8e1534582437b8b2a164c0148b030aa62c02157c0c30b2616541578f4715ed0abe2c985950aae15446bc41678186164c2ca8c7918ee152c55c40c38a8a05f40b280c3188603940028df51cda151420b82af1c69030e061854502fa0592061c0c302ce03947b1837b06fa119c296437b9ec603942eb837b0a9a030c2ed852c86f7030c2eb81670a8a061c2c9817d0e8216545e093a306ee0df40b28c7f1a160dec17f830b19622dc436480bf18560a2453e437b9ec6039434c837b093e14b60028e2086f703941bd8503800a38121bdc5950b2631fc66b831f02424e7465882ad1df9030e2eb81670b2a154c2a385030a5a030c1bd8bc506ee34421bdc37d06f62e82296c5970b2a36341be8bbc8a0732041be8b948187175c2a3816701860df42ca8baa8187175c28185470aa6059c1a581870b2a030c79a82fd06162dd405f85d90a5a0bfc659452d8b2a1d143a09363051230ba061c187088a030c29645d78b2a175c69645df832a141c35185768baf059c1a585450306164c2cb817d0e82177c3008609177635dc9d1837702ca334463d8cff0dce06543b085d7195618b417e86188c5b33fc2cb8d7718f61d8437381950bae32ac0c18741102a202c3ff91ff0556177417d46098a8a05f40b2816706fa0d2c1bd8b9f0b2e2ed45c985930bbe18043b0837517361b9c0ca85d71732060c3a086090c3338bc17b46098b2e2ed45c987610dce06542eb8b9905fa205440788a5063e03a45dc4601976e0df46c245df8a92164c69745dd837a22020b3c54502fa059a233c5930b2e16545df8bc108ce2eda2edc5930b2e16546c98d9508ce3612296c5990a5a151c2a48d5d089229c2296c5950b321764224852c8bb329a42a98a828baf1a9c17f82ad11aa0e8a2e8c28b1555013e0288053009d13ae39f94008823142468643d38d4e13aa1e6c3511dd90a8e09f83d3079a104208ac2a3022a13e22e5c6091b21172624084f88b7b15bc44445bb98c2318c2818c5e80bb017442845a58a62059203fc07f0c5a08b22d0d28502c502a6054802a8ac3064c61c435f8dc20d7a151c4f716c61ac415e423984720a8c5f345138ac2144c2d7457d806201a2138c5ff04e110462c083fd082115de18691c72825006e00d87c28aeb006c3464573803628422b5c01b272115a600d86e48807006c2014555803627f2219c01b0865051e00d81468a63006c99e452b80361aa2293c01b10f9044e00d81128723006c1c845238036407a288c01b27f5143e00d8e408a0b006c9f344fd803638f2274c01b2621139e00d93aa81f3006c07c44e580364e02271c01b118d138600d88c889bb006c8fa44db8036469a015c01b005512f600d85de84fb203c40587f50ffe09f2250c829186d0cbe137825d065d11f62a9870280cb17a403243bb8776104a0bdc17b11cd0a5e1b1829686270e6c189447b814e27aa239c317124501ae0a1806a88d7006472c446180323cea22dc0191bb1)) (q (ReplayFast.packedGroup 6 0xc400284208053001c019802901ca0abc1b240298052090c26b8e6c8067001c17e92808063001c17e8183024600c41ea4007806200cc025804d1d0a01d40038e891bea36dc21c8ea4809b00c4019804b012e01d40908e3b07820192019c04b00d200cc0268055000a4a4424e80c4809b025c0258069006604846f88f79018100ce02580970ffa01a402580050052090c0198e0d1c6a001c20680751c2638740ff8807264a3682019c0050052090c0198f51000e103403a8f6b01063e6a019c033000a475c12a87cb0f5e1e84026814d0112003c076404d800a475c3e388870052090c2c9859501861324205840d00ea161c02681ff0df22c9c968861f1edd030e00291d70f961ebc01980290486164c2ca80c30df2161c24e84b7289a3cfa061c00523ae1f248e885eb04924b4476c861f244e3ce2034c0050052090c6d680691b9a102c6ea8deb088210346ed4069818636b40028069018b15c441087cd048e347a061c04b012e04846d940698052090c254806880cb001401482431d0a17940f284751d25013e02980648097012c0188e951bbe01d400285930b32013402781ff100e179c0d587c7015e221c30a86570185012e01482430306032402580c4819300142c98597093a16ea062c00518bd030600282ce812f060c1708502810702d41de40558d7a00cc0028075009a07fc43040318062310c94040318052090c0c18c43157a00a412184750062077c060820901a6015403a85e5007e0ec40cc804d030e1d1413c80050b2e16540418ddd0952258463b8c7517a611c41338dbf244e37541f892570791020e2f2803f009a379202ac055239e025c0418031030e1d141048279000a1ccc0238259017e098204bc73300621d14333820901a6099c0c3827900ea001401482430b2616645e88bd717b21974223840d1f35020e03a87450e66199c775865d000a00a41218187081a02fc13b8ede806300c491f80559b9a383403a80050e8a061c39980bf0cce0dec0598a168063030403a803100aa36b401f80050052090c2c9859501060334254824110421ec4079814d029e161c38a8dc6810700a4121806988ea377202ac0c1007e0ec403a804f010638d403480551f06059c039819d01964b1460f4069806201a4276408380ea013419640698b2a1664a0e8269002a175420240558bca00140f2403180ea17940608005093a00c47bf92888063127403a805510421ec40184055913a22bc6f540318182127401880cd007e001407840318052090c27684b7093a01d40268ddd1f56395c44e40078052090c2cb85990cca13242e185f6800b00140148243154a0b4c06240058062001c6e38db705aa00146d64007806200a4121805500d2132c26b8f2b1d2a0b540034069818a01a404180050b3a001a041c0c505aa39dc79540698062031473b8e9480ab0154306808280ab015403a888103e6013403485e7012e03940f880c90c2e221444691ad0f9a361c6c882df04a6379a064c1f3009e031403485930b2e086418d87d70b96094c784405580ea22040f9804f006200a4121849d09ae134c003857d0f2e208444e8e8505aa3c82025c4d7024900c6014824308ea310c034802904861cec399817d00963bec77983451b8201d444080311dea058c20686691e120eac32e8aba806307cc0268c4300d2391401881e680971cec0be804b068e03143a0867d0be20322025c1a718861ccc0be816300ea0304026867d110207040ef83ab009636b4710803100aa38340f3c5e50952206444e4055818a310c01482430306134c1348124809722040c380bf0332030491385970b3200dc0f38ddd1baa0edc06680730e4a1e643bc804b00aa0bea120c5e50581079e44081bd030e1d1413c80c1029e1d1439980b3135a26cc1458667137907060de8745030e1ccc33383ab017e09e401341a798863c9c72583b7019a079c70392271e4a01cc6218e4b1b8e00c403481c1034e0b643f587f10e8a061c399859700ea2204026804f03e60664199878704ca1f549d393850cce0eac05f8a3e83cf17c433e80c50e7605f43a08347019326dc1d082bb002e360c0dc40c5838201a477780290486060c3a0867d00ea22040de82f90fae0aec06480c51cfa1c5419c81e71daa0b1c2f78f0d1e3e090402042c78cfa00a412187330e820e2434e84cb0dad03260e080691dde19f43a08183110206f417c82bd002e17c4233406980d20b2c164808381820f4a034c1c103060b1c07280691e1604940148243099639da034c2c7093e01d40e08029048611d478882cd1cfa061c0c1817d019201a4787846d0d56128c041446d819200a4121923b0d7a06f402681c11b8a07cc2368f0d042248fa034c02904861c5403484cb1236259a034c0e500d1127e16380e50052090c169c18305a50cb672b8c1e85a737b409242c783e2001c0148aa5048507c60028e068383220417e818305a6030416382d11886049c2f8807503e206f417e80290486132c19686bd093e3bcc70084bb04b23b4c0e08f08897701340238ef508da370224fc5f10e82060c17c867d057a005c233c21103710cb6014824313c61a6c33e8ef285a70b4c03a81f111010b4e440832d08ce0b4c0034467865a38ec014824305fa031438a8741030606f417c8467093e134c742803f1d2a01d402686bf1c85127e39987410dae) (ReplayFast.packedGroup 6 0xc5628a93f085f70c9c10942e5877a4bb203dc07b1e090a6628a80890d750a06279804c83571dcc19940bd8dea40b2033c0bd035608cc03388c5086a1ea2122c12102c907966618c9d048a318a0d5d30300cd03e60c280be80cf0e0405e8067046603e476581ab06da0794140847310764ca42e38dfc83cb03e405e8ecb070206ac191806724560db414c41c38b86020a0d5c0bd01f23b2c1c08a33035506ee00b81ba835702f407c8ecb037e0e040338233070a06ac18a82810422011c0e78315075a11cc96f883b00860354397833b005613340f881e5083106ae05e80f91d960e0497483810c2202f407c8ecb046612840d5821307420fc417282fb07920c0c60a8501265604b20d5c0f9017a110476540f987620e040e1922b017e026c04e8eb3064606ac18a8f0101f21a620d5c381064602f403381c306da48ac0d541c3838602f48598381017e3bdc0338233062a0a041ff804308e5070e05e90b3070228cc2108381017e027475980bd00ce08cc1c28441240e084439681dd0456170c2e781c3069111061908380884302f485980bf1d6608cc106822b0f210ffe903872f0ed22e1c17b838505621412140c315042506ae1e481ab1aa2331464f80ef1a9d06ae1198281035630445f680ef181d0fc660582811a910f265e7828118c90f1602d81d4876302f485943a1955a0a045724381817a40d219ec06501050a4e02183c4849b1c341e4422b845608ec2e68082817b09348fb8233118a10d405e8292852b00141f3424d817a09341d0411596923cd45ad410585e20132080d1f9022902f605e92f5017a1bf405e8101257e4abc3b88669088a1924a00921d0392015c051817f259606fc0338233070e13a4082812484a3192c35a84bc820b1404033834b020a094414a8ce519d2322c0c982eb8d4a0b8618188ce84a328f47d882ea820302f497a80bd0dfa040405e81bf00ce08cc4e292af070e0e04112833d1b3613a4128812d24760592128c06704660e1c0df80bd255e366c27491f70e5e1b243b88669088a0bf410491b702fe0494280806704660e1c1a5914f02ca15142b782e1052a09446758cfd13ae33e2128cceb04a234546878193076109461db8c571a16324c36f89b104a10ede0c985610e3a2ad2170c2e11e6a28545448a87144a29f412888a30c450ec636f939685d73cd452942e19492290c5238a410a92275a080c0bd25ea0402122c0ef1a95040605e86fd042608340338233070e0e0419e832705c2040434c410594160a5462740bd876208441d083b104660edc9bb81bd23ee4cac96f8611025a048c3b48501020a02f412282fb05ca1a94181866f05d50f5625c826887a73e542b6841887931c4c02643bd8d6e1acc25e43b784260ec619083a08533091417d80bd05ca03bc6628299145d0ea6314804c874308cc8fb8a7e873f0c8410943978eae1d646a443898d9e1b4c02642e1837e09b411282e085f7327c14c8a1c851f038c1f6424594ae0a646a741b58c7a473205ecc650532282a033c2fb00ce08cc122828f23ca10d405e81b4851f0a3c17dc2fb255e1dcc033824c85f7019c8fb8292851f019c859424da6060a3a11bc20505a5019e1198067046e01fc12280470d2a1ea494f903480cf019c17d824d255e1dac3b99375046e084413680bf1f620a54627834799160c0c674424d872e019e12682650466091402381df0412019c1c4424d846609341cf83a9068e244a1cfc24d072f0844119823704da1a5405f8a7e849b08cc122804704120932196c07701590a4639a87470ccd09fe08e804a849f3acc0b141c3a5ce46aa033c1c300ce0cb413f41c3a026093c7e7406780ce070c017906684ff41bc13f906680cf01440e180670bea458a126c24d04963f54841904b20f609fe148828104fd0e26823824f21fd0dee396834486cb181453243478eca0cce4628666865b093c059901285f70bec126824b20c90bee82b824f22690a3e1478a0285cb296414c8d50852309fc14c84b4851f0a3c1488a3c85c3136c06442d98ed21a620e1c051006a019c3c78797235a20840e185b5113d0b5604484bc85a71794750427f80a217ec10280350bca1f3c30a827f1dc1091674882451e790b3e03281dc859314c402542c781aa00aa06dc1330dbe036a160c5ef09862102157d04d28650a0e2ea82ba84f309d44f442778aaa14ea10bc143042e48140bf84fc84e317341184261949e0a2467042538c3e4312124c9f7147a0a0c4e642478c521012121c9cd08922d52120cc17147908d60a2802a84532ec45d48507175908662ab854915c105060a28141005507d61728d7283e30e5c087804a83cf0c749b041e5814a026c23141c1813e012a0d5cbdf05022e5a0d3d2870825067624083fe83330ce490741898ece15942d7418789e614d429b8183809a001474d417d8ece15e42d741678ab24152078c111267d016e02d8057009503b603d804a81a71b841ab840e80bb04f41b68162800b001402e40d1800a09c2065c0050469032600293c48037001400d40c5800a08a2061c005073d03060028526812f00143404089800a19da041c005137501d60028b6480d300143744065800a49e202ac00501a10136002874a809700140c4403382621b8406d403186422912014c00500ba0fa2003c363137d00160258031000e07d401492331b9a))) (q (q (ReplayFast.packedGroup 6 0x1dda31dc5912799189695e86248157239405380ab07cd0ade27082b70a8518e681481eb2221189631289b90b86320a244c0b320e90a3e244828e8c6f2d844508b5a8c6725c414f82851819122627084890a870fb413943538a860d4c9a3428196c22d7c5998b5b1f822a5a04bc09705010a2e6758d510516304217cc98f05f118b62a6869a869f311c627834f156d17d6106831b1d5d12ee25d8c4e859f083418d82ce877b0ef42fa462998d2313c7b28c628c4b4af44dc84e111be09ca147c27302f205fc147462387da46e2310c505017d1866a03861925622ba230cc36906a6332230bcd5306d22b9a30aca0b189e0a84632460da5fa369a304c9cd16ba11345ad40a98b024e2a052c0a5015118061a68ac88beb225c194453594161134631415d82ba012a140c9ed0a6a0a042fa45f7a73a466c34193c28a47148c0ec45f5812e49da2f9c7f513cd179e8cd82bd021604922aac0df0f19150e58283551595094639b873f0e86094219dc33b05790d861b0863285cb170c2e685cf1bfa0b9229fcaf7010229aa04ccb5b16862d8404c8a9689430a24584449f8aaa150a1c2c06716250b4e10887fb05a61dac29f42d384221fec2f382d304224adc2f983851c6e0e1487982d38fa617cc1c285a106fa0d2c2ee8545025a140449189250ff608442508eed05a6127a1c2c2110ff60e143b2853fa55e14fa1c2c2110ff619a49f7844508ba463418287d304af095c1c245f384221fec98193ef231a281418287d285a716a416945e7a7de463418245dda50a05922edc0b312b9176680280b320ad175e033890088430ef48c64307868e0c1a076c07701d90c1e6338c3d060e313a1acc3591616108458844498b7e11222ccc03b1b5d109e3108dae8483090467242d3a606195c4e682d3084d0d868e983c685a70d8416980b5200e1cac7f542d39f9a416401a82d320890d8680680b520c50b4e2fd906305a641621acc36116a60d6459c4427884e453489c90f90e5641721b3d32b02d10d861b38361166114fe9818248897b1a2c34984bc849309244a145278c92149a27cc73d04b9081e1038b4916660c345af43e5a27a010486942e187ca0b841d684f887cb0b8422e93f505c10be64e68b4905422d720fec9b903f90b861f284f905c2291409680fd0f490b8694980bf05c2184417c42e18b060b8417cc3e511690b861f2929305f2480490680bf00ce2c745908b1f15222c3458c89c30a0e1134352818f05c22c2a27cc58311690f964f793ef1dca1fec981929305f204b4743859913724e64242919716250c3e26c8a6e8487090c5ad430b96be2cf41818b3285f304b474387c0840f0c2c674830f189d07fe29f8f9483fb20041f289930c060be20fdc1ff040e07f40fd43238646104a068c04d01a21aea0fdc1fb204913de8e091a309ee13e43028f7c8b7f16fc675836915a1172e674860f19cd0d465b08b4906a22d0a2dfc35d189516ee6758ce50a92338a2cfd40f126e31a21e9c3d3082516760a385428b3322d48db89d48b2f1cdc5494595967a224c5af459398d2311c04c8ab68b132c4c5d8860f175d15f64d3825c8ae70de413145718e121bac12384168ad732f433e833b81ba036419d82ba8ad3319c599860f18c9159612e826306e64d9a2b0c07f06d64d9a2a6d19f01110ea631283a88a970ddc99d42af8c420aba15fc339057d151e19c89b6834f17342e281a6879b339c6a88d49079a3312296c52d26cd14c67ca84168a5b10dc7ca452980ce2e147298b128a4f074c28745238dee019223ec3bd02250e8623e85230a4e187c1d04527a31607b4887419b83361e246dc4523a20607b48bf447da20e07b48c4427b8ab209ea151c45505450d7e1aa835e847f1d4c23e4023837e008a038c23f00e108ae136822a8a07500c2b544fd8b8a15a2276c067189913860df84e08553019c15442a580ce0a9226fc18f24410676379819c83830e640e044118eb2104223dc10d08f501ae377806a80cb06f403244d586d2289a125c24b0ef913361aa859e8997069429141a78baa069a124c249050a0a6c5fc43138626503c67544c984ba0ce411844bb99c62b449f68cea8673097419c826282272e1c0894347868e0bfc75f44b584b2496a1c2c38516b626fc5a443639c624cdc3d64257952e2d841b18b48828b00940a2825689473bb479a8545088a30b2250cb5116762d045a980ef166111c62388ab6893f2cfc5bc8b3516ee03bc5a2447188e22b9a133c2670471126615c848f057512466a68ae319ca271c5719317198507960f28d4c88eb33a42848cde88e72b7c2838ae688e32b2457480ef158111b65738d531f8a331a233cd5315ce16246634449956e313c1b18c68888f2e745d8830d17211106356876288430d7459142919e0201a63b2829127de15cc034857487ff259c10943c3973a0f0c10c425184a201321f8c76b0ae5075e32481d6810f019c3b580868793016c0ec43c395460d6c5c843b18eb21b1c2084311974e2eb42848bb086170c2c1888c66845314049068228853b0a741c343a18bd20f0c31941ffa1a6455c0ff900a80df4fa424b80bc80cb01bc0324219973a3cd45d641b7836e0864574854b1a8d0e165b08b5b0aae2a5a1c0d2cd09310d26248863886770e540254323808a0f3c26a841483e743fc80981f322e9081e87782071fc9) (ReplayFast.packedGroup 6 0x31419083870e22048a062c45f064e0c8498180bf23ee026c04e80c504ba18ac0708777059d038612e862b064e077407082ce818b027c05f92d901363acc8fb845f08ae0c9c19081f9009e06bc06f829301ae03141c184b5070a0662062c457009e4c0c06241a1837e10dc138849e8247048c190838706fe1bb404f81f91d663bdc0e0833d0419048e190809f03f23acc05f8ef703824b64149932904760a72071c1c30419038638983a4813f031c07080e3013e08ac0278ef723ee3acc05f80f90246026c0d092a10d42182c0ff83c88343027c07c868f01c6038477b81230c22147c0f184450341078e95b81e2834314045998a97167a2d6c4f28b4881c3038c115804f08ae117c2908247096e07f48e58e030342038434282dd0c42010c15f424788ae117c027809f0a024c0c1238b5b16be2a5c5ab8b3d072e1044352830b1dd1091e04f80e3009e14848fb81110f823acc05f80f905ba010c1e287d32352486c18285c3240e016451841ff8b9a010c26441dd8aca105a071c0e3064a027c0d2d30303fd038e04f822b009e4c0c2e091f71d66238405f80f90a42026c04e925f01c60a5416c81a481c7098c12e80e30d310696a0e82690be2125400985d50cfa07641de4199848e18720c2c36b0a71038e3918373065208c42e681d9005204640cc8e02813f038c05f809d013605fc193812303ba010c0d292a1009e1cf4050809f030a05e498186d10a9a08444b385710679077617d80e3817e028404f809d013605fc02780e3024623842908213008606948d491cb042207744dc86050915038e06388e1045602fc0bc817f030a026c04f831b009e14841c080a1081a123c090822b009e012434e826304ba0a0c071848d09e2161c126837324dd0e0605f80a1009e148418d8121013e027404d822b0a5208240ee89b90b8617342e7860509160e04024869d04ba14c420b4381880e0f3c12e8017070208c2298c48d1f2914a605f80a1009e1484115820d091f067c0d78621091e09a227fd089221612a4882423b8b8a08ea115c22b0c22109411583271dee048c05f809f013a026c10982111dae010c2e181a52542077215ec067057908ae11584d9817e027c9818528857b4c0c2c482fd009e0c5c34b8aa303c22c7458b82bd164108ae063845f04550a562a68268845702fc04f809d01363bdc75980f9052a08ac09184d900864ca410881a50b86472c04144d98456084a14ac04f0a4108d689f8159213903162f8829480ab04740d1805504fe08d406244b790021a8429044958b8624621c2c6f526ca4fa219ac25109fd0a56388862c81bb19f406e404f809e3acc8a7428ba82a2aec2e88287a35e2b42140d02b03d6444a0f9c5150222049a07bc0ab0be9013e07b804f25f507562b084128377155420b411f866a188206fc19f0c41013e07b804e80fb08340d08620809f07bc08f851d0a361454280807d05fa136498180af0376075406f828707260c5c063872307561a5c75984450e5a0a540f9804f0c3240e41a241f38ad20a2c32e828103e6183c30b428b9a9e2b946128d4883e707cc1404287a606037c0ffd1f70929037e0ea91f7260613640dd851d0a36140403e819f05fa0c8405f81af018e3acc12f809b0142188422280df03fe112414541ff8f2615fc2b881fe83ab01f40ea83212681013e8ba91632022013c8b441d58a36140417e81d48377147428d85150a020bf498181bb23ee031c2228385096e22b418b836b08e207940c78531050e18c460a846c8c63319c4298c608a7318dc599428796c235441438c108a6315a431b846d0c1e309225bc3850a36031c22291f726060d2c28e850105fa0c84145d41515620a2c6748ce5182a2b421c2c1bb23ee1c8c45681bb00fa0dcc08f8eb3033e0c6c0d7862109721a2c7b941bba60606ec1c3832123ee14a20ddc07d268201f426c8321063602fc759809f03760a7403f8792837706ec65e407d83de01f48fb84d9023e01241c28317017e1704759925f04ba188404d80df0506038a1c2c07d23ee136408f8049017e3acc92f825d0c42098c05080df01c60ce41c193670f25037e25b84870a6100f606f803c8457140417e832103ab031c222868c80fb08ac05f809d013e01f40ea81e1070901f618b8424807b01f429c803c84570c6c190851b0a020bf406380bf041a1114115879107850cd619a890880031974318889511221e5444380011b86406a07bc0f701fe1a760df86208d2f0e4c347ceb323ee0f12141c33905061322346c06707851096981842489b3136426781ee8d131d4c2d3454996362c742a48b228d0705e495f46398c7208140f68ff882032d8c080468183924e2233bc4a7227519be2c5858f0b223582295c5750a56030a336d01103d643f232dc1f7040a02cc82044fd84da0cb21a4c2b10cb50a8e0df82a28287050c1a443f189ae278a115c17904550ec62e983f0858f06fc27e41a5834a0b1a14cc72f0531085e0df821681b7154406d42bd8a120ec211bc035046d09e6462827881bb0af415d80dd24cd199618d892284a31cbc12841d1832626aa030c1d100c1025e260809680eb010c03a45358a6a319232dc9310055143e0e5850e877b0ef4194402380462372325ca0b18ca0a345e745ab8b561dda0a3c147093d18fe10e854287330e4c1cc92a8852b1dfc14a43a5874a)) (q (ReplayFast.packedGroup 6 0x1a452c4199a55206fc045835d076250043348643088a06644df8553080629320ccd2a9011619a42eb9401088a190c1d886f9037e0bf417f8731143a100c28092a1149a133433e8a2f12ce0ce20b1c2ff1439022e0458a0a828b1be40b1834b012a05142cf41638bae058c3708cb506e2051404a41638492494c6728163147a064c5fc874f0df24aa49cb8c390a8a16ec66f82a319ba02543208dfb0e5a0fbc96a4163a426066423a414591c60ac415985d7049206fc0b181450691025695480950491066618d80fd03e5060e28d84e482ef4bac95641638492073c3978d82828b06bc15f4119837e1d943458432805327d497a86690ee64abc3fd82fd0c224cb40148501023206ac2db836b02ee11743348445260611c40f2814508da305452c82851821046697a8611265a27d408c4029a5ea27d421a81d7005248fc0f0861102324cb2014c43502c600a4334844513ea4bd40eb8773255e184499693030cae019c46285b706d605dc08c81e1028a1a6424e85f11d9a117420481e508da0e840ff8285246d046603381191625058e4fa92f50c224cb495b843503ae1dcc0f08333023316dc1b5810c80531dcc01493dd066500a6996802906d606aa014c4350c8e19149f7839302c614544229399062a046426081bb0051058e3b987a50e460cca0a2cb33179e0a1450541298b26079208cc045098a4ad2086c5951665042e3af88151a91041608287590eb63392082cd4b0ec233a2056cce5089a339a04fc0730352094c30f82550232154404f409b818e2952029c05303ed021e3b88094810730746c0407f862e0be203bc7470e6a199c000839880bb010c71784d70be2182c9d8801d803a0174096801d00ba04a403b809b0fdd01de00e805d0252049403f8077021a0c9c041852f03b60782041c01d041d01fe02e8925064e4d0203bc01d00ba2494092810b064a0c9c17e8129072a000465e87ef06b201dc0338b1113862c8c0c88755114e203444c807f07121924250407f96461b6437a87030a8a06cc2a44077864e0c9402e89250331017600080f501f601741938325023603241f689d5003a017409e80fd06e201dc3f783450de2259c1314077863e0c9c2f385c72436098a02ec05d027a007407d807f23264934924814480bb0e5409e801d01f601fc02e80fd00ee08941138221278e07c41708375030614bc041407f837e0e4202ec01d027a058402e924d0fae0d1203cc13d0bee0d0202ec0fb01ea007409e8395000206fc35081f100b60fb4052832d249a4f0a02bc0ab2779007600e8001124a017402b88c510ee29fa00ec0570a3a04f41ca81bf023a03d407d827f014a021c2b7807901da00741118e6d077501e628c851d00ae03ec09e839504fe03d41f681bf014a01fc46585f70d42016c27480791cda104a00ecf95003a171419140878a32147402b80fb027a0e5413f80f507da06fc052926500ff0dc40b0841500f201fc037840508321714a124057827a0e540df8087034a021c22a8001027a058c1b6805706e227a202bc0870a3e015c28c8104810f147c28e813d072a00042318087024203d407d827f015a35fc169805b09c613f499c852e815b084409e839500b613f499c924907fd021e492851f0002021c2314057827a0e5400081bf080e1024122816501ea03ec13f83ed014a01e4056846300ae0b4a0d2c0f501f60692116d343068508ae0bf8126841f03f49c3812483ff295c527850714a507de03381f723dd07be8e583ea806b00d432e85e300ce08dc2dc836083c7019c75441dd8ed21d9445a40cb809a032c9a584dc81f350ac1be80f883870df471b92b701f1070624a85f105a901ee03d8164834b029413f411980722c9408c41a18642398a0ccc0011169060e995820e82470c4c24889bf13b1047e25984e725b1046601c919080ab068c26d8118803b047407d80f50346046400e80770182015208cc22f045a0fb406441058156286a07cc58502d1038e5d789df089a2eb2070c261180d037e1c7838b1915031657289b505422b4205fd3890ca60412057cecf05010286738866c813b17fc1d9407d896a0e1a027c4f30c0619fc35d400181f2031c03e8001009e03d407d811e80fb000402780f501f601f2027d2fb009e0c9c30881a4809f07bc000804f013a4a1416e85a902c90276000824f013a02bc26c409d815e0004981892523ee0ddc1be83290b56000402780bf1d66027405081650b5216f4290852302321ae49078e0300521bdc0c140af8002093c062834b06420bf42228001009e3acc0b285a900ce02ba062c34b0642199417e8501088a0004492837d1d6605942a285a9260607941e684a3174633a41ee8cea80fb037c03e409f8bd60e340d44001818e03e4000809f0b0502be5d68b9d06223cd204dc6870bcd000604d8001015e117c04f8ef7024a3a1c19282bc815f026c00084248137117c04d91f70002111413188ad062e1c8c1b5869703c214e204dc001256e027c0f74059869e0a1c1ad860080030004027873d23ee027c0fc8eb303de038ca12400188be115c22280c5064e0c8417e804f0002019c18883c28003027c05f92d901363acc0df91f7064e0c840fc81df009e4c0c057823304be098c0d881af0526141429680d7082e06842c386f924ea08c430d85cd00b228ac259828b22e645c41e88000818b) (ReplayFast.packedGroup 6 0x34b46988cc10d4a1d6c0da40c389f217bc2bc876724be087c078870b09ba14ac06181ab044a17bc078925f043e1d9c385852b0d3619f426e804d04de09642bc8a2914c203e4a1581e1041a03b45988a95169607b45a6854f216d03c639e826281db15e4514920b01da06fc11683af045e03c41508227139d08be15089c8845b2d1c1d7857901e22dcc113c5ef03561254112c277080e4b5a078c227042a03e409b80f1044e085409b87ff1016298407c822d044a1eaa116c75f054206344d44227a47e0972112c30d14c21f12078c7ff1016201440487b716f62dac54f875b0a9e22cc0c683a325362dbc17e80e501e103b61b9821b247e096a03bc07701d9070603b81c0817f01dc05f422380ee18b203ac07700e9025e03b809682bb01dc0ae40d180ee034210bc0770751036e03b80da841f01dc1c4420380ee46ca0c3c077030d016e03b805a800b01dc002408980ee0222026c0770099012e03b804a84031dc422e85630b6107f69d484810fbd032e06583ac83ef00949a5869b028610120f9c4cf262906860338b8513be0a345d740cb80ee48b41bc817d037e1dd438581a1099e17bc46280ca834307cc916837917124b0c0d041f380ee1dd4916870b03e601340fb91b904ea029c190836483ef48b41bc836f0af225020f9d22d06f223120f7c3fd143507b62e58b4883d7005401280a0815f005405741e986e206ea004c86d0ffe00220e3c209036206bc0f9411383924d8410e811281e701dc16440af804a18fa050c50f0a05003e087801a800f155c0034009a3b24c5a001c1df03c2019c0fb81ef007607a40f5800303da0024057865d084e07f47f44009800607b40fb81eb03d207bc01d806703c2077c05080af0cba22bc798882110363fc43d191d10c6a1bfc95b86391fb2092c2048ff2800707ac0f481ef03ee07841008ffd01423fec01d806703be22bc40b8821235a1ec43d192b7283a3f74945801705b6000c004800f050a0a7c0798599059616e480181c705be32f2100c1e103d63fec0f481ef03ee077c05788af102e46d4327900103fb09649a041eb83d207dc0f7803b00ce07840ef8205016607ac9a081fd04b2444c87a846f115d07f610281eb0166262484480670142053c889844f115d07a60fb81e103be07a4100820503d61f4c0fe92b7211107f61e080e5095e13fc0e8910c83d307dc0f081fd1ff607a43e989891fba12bc254902503a2408a0fec1f703c2077c10181ed0fa607f495b8fd883fb12bc2548ff703a23fd20fbc1e103be07dc10281eb247e44120fbc1e103be07dc0f6923f1fdd07de0f081df247e40620f7d0491fa641240f68fca83a319ec1ea41cf839e1f6c0fb41cfa56e4cac89c81d104b241d48af839d202a031c05981cf224e0b0c34a8a08839f4adc99580430be2067c33e8dfd039e1f5a0e8d2b703be4cac119911b0fb641d48be9015242202cc1338239220209948bd883922ee017c3038eaf03de19f46fe832b055d073e26581cf03a107de95b81df008611a48bd9015220217ec8be85e31c1e3ebc44682650fd2045c24482a883eb1a5462c409b888a198404d41f384360ada0ebc5510dbe203444c905483a3088c110847c8377086c1a08179045906de00084628357130c38c407d8d0601f20d2c65d01660d8a091c1b70245066666f8b57053629320bbc2ff055a0b5a0a2c06713fe2c4a09ac0f9008d027e2f5809e822f0e6c03440e1832a00040e840db8a3a0a6204ac487042d024e2e982e4811f15bc2a5408ba06e010482c4069800201a404992a90492003408b92a90492024c0069253012a140451e85ad19ca064c5fc81050116023c06d8ad1028a322c9a882ea81b725644ab855709be0da4207813510e21c7438f86dd0db6229436084ed0bc619a4447844508aa21ec66e85f9245d024e04a92a9280219a4222809301b633ac07081bf0116190c1d881770806337a0bbcce50a02133400e8cb481c34aa407080db255250042248a3d15a2062c045864719ba19a4222850119d62fe434481f510e221bc1f7884f0f6a3f1465a851d19be09ec91a84651402338a06dd2a904920c9c1484095812a4aa406d80e1a5d6339206dd2a90492003406d80e1022d036e9548249001a036c08bd33519d5036e124831b0b36036c9298bf901164aa437c814515a212ec7e28d73196a21c40a486f5109e19a422a8cdd03fa07d45b183ef24261504500856708ca09ec66f40dba4a64aa4124800d147a022c22280bb016e19ac675809301c21d3c1208145063616fc56880db19c64a4c50740e180d20254929808b191603bc65a8347147a024c67281931eb2337c37c92a926a22a8407085b3097604f48a7409584924aa4275890281274bac9544069a55205dc045824925520654034800d24a60c3408b819914b20d7404985df1f4a203c408880d01c22944452887511320c045268481012a26fc5bf84450a021c3c92540958aae26d4549872d0129066699a92a8822f4aa41448117266a304208bc289061a0d7404985df076e3e9440880e1180a302443a84812552045c28093ef2495045e60a8701155a111470c8a9280d3065404585d704924aa40df84eb00d20a24193802105223b9460885010a3a14641ae8c0523b6154c17f939717be1b6436f86e12542045c6048bed0cd2125c2ce840927d101a695481bf0332)))) (q (q (q (ReplayFast.packedGroup 6 0x32c4b3813f028e10dc035806704c62a8a0a3c7d716c6146491c413f80a6020402e80110782105c29b867b00e649dc073803d086213d4025408b81ae04fc04540e78196011c02e8011078216442c58d6f082e162c03980470b223564029872102e205b438d856f15e2135463840cb80a6017400883c10ada105a045c20301f60292040c05d00220f0420b805300ba28042b7806300d7014c2b6854500e6011c02e80e5007a00fc390859102e205b438d858b0116055c3d987b70ffe22ec3818d6f19b6115c19b8a89042a02045e4856d04ba097c4b3806b178d022e029856f0ada011c2c583531892011c029856f0b1615b41a98357190901ce02e830e80a727ec023c5910b1a163c03980471882357c27d851724961cbc0be936f0d31011e02e808b008e19ec93b851700a6062434c404780ba022c03980e50ac628040958e690a76011c39b85172495022e26b84c714764aea039c4530079014e356805280bb00f4073845300b9011e390859102e205b438d858f1aaa2bb46b2804719950176073807300ba16442c6858f02ba051c0008d7d036629746af86990402032c0458d6282bb04ac8fe4147836612541f440e793a60ff44fd40758086084a039c05d007a131c268807300ea039c215822c81cf00f402e84c709a201cc03a81b7038a4dba01cc5130e5e00e203ac0750c5e00f42c8858f08a6117c067cd6314ba022e1508cee80eb16342c7858b0cde0ff46c44073807a01d4039808b07fa19ba045c45d007901d601e845d0b16164401e8455098e01742c68d6727d233340ce84d1238232940df807504a222fc0fe40758b22162c348869318e235b40778d6e80e716442c6858f0b16362422c8d5e80bb102401e404786ae3c6201ec011083e17a4023803d08d600fc01d922313e2205c20e884900ba10f4067807280bb114420f803f002200ec91188210f9a011c01e846b00ba0782039c6590835011e00883c1083100f601f8011007616342c5841f007a10fc25881ed079500f6008841f0bd200f420d803f0b1a12fc02383f9095e06d420e85331a59011e20f8451008e0fec01e841b097e004433d83c109de124c2094047807e004401d8222807b00fc00884a908f2213440e88af083d00e639681fc806f129c23c4011807200dc726803f007a00440398f42802300442c8858d008e114c2b18d20808f00f42c6858b1a82159c2c58037007239345718d2f01d6318a01ec3f5002200e42c8858d007a059409f8046807b00e42c6858b011500de00880390b1a162c01e80370a8a01d4045c8891a8101d601e8165027e16442c6804788a6348201bc0390022103401e814d007e399401b808b1d2e011c119840700ea3dd2045c037080e3ef47ba825500eb0fdc8dd8da2807b00fc2c88407081a01d4017803d00c605440c38fbc807b103420385911cca39bc72a83f71062213442d886700c6022c117873d0ab238e42f5803c811717bc2c6858f0b16127426184cf0ab6397473086f908ee142c338878480eb36c420680731bc1004601c803f08c211ac03a8011087e01ce0a880638b2216342c58add15c61bec570401188d600dc2c884d30816107420f83b500e60fdc41a87a30f9a1cf421d845b032e09548eb81a91b4625740738063002101d60a6803f08d601d41fc83f5087e116c267808b10d21f3420f873d08760894228408b8b1a162c2af855d0df2129c0f9407588d601d421f89dd0836161416040758a0215144a74039807250ac2304039807e022c2c6858f0b1650ac11d84d7035a10ac21880391d06067c02185f100ea350469c83e307c2051c06b84f502ba040a03ac4d7025601d20d6c5910b1a162c69085631a4500e611c823309ae022ca15842b1e6e3d3c01c87210b2205c40b6871b0bd6276c419822f106a1e8c3e68da309aa06b211dc08b28563d3c2c8858b082e10ac69192eb1a4a19747a442398b22162c0338bad08a62e92045c08b28563cca0f9c2c10835022ea158f4907ae1dec44285f91b96383c7a7403f807e37bc045942b1c15033e33a80cf08fd022e6d584231c5a38cc60f8e5b102e37e43bd88230116276c70886c31c2d00fe71982391c1600fc0f9849d0b1e162c1e58817103a212442d84791c3e12e42868e22847307cc24e84c31c3e11e4425882f0472385c4ed8e328473101c21141f39c5a08e471381f31c2208ec70584b1046d08ee21185911b56101c1ed8e331c2e209441789da83e7090411c8e270476129c2588e1f1c1619ec277926b03e5090611c8e270846388c256822e847708bc2114239884608e42068e0a847300fc71684230bca10247198e17108e276a11bc1ab1b75054e0a989da845f16442c58d2f08a63472116c5151455089e2c8858b0cde12046ac4083a57a020a0c3c1871ee900f612a8832800b13bc21583e7007a0012112c2551b21088e0d5922283db20740a889f883c300b421d41b587ee20ac6d341aba3ba0f5a0c3c0670bb5022e2c8858f07b1014e28b924b27321db40d9818710f1010604581ab0166010486690cf24f6435a020c041228244dc2f580528357401c0208fe082d706fc1f6821d09b6012a078c1c702d5030e2a2937e81130ebc2bc87670b5e4b5c2298b8901e217bc2bc8767099e1a6c111808924fa0d2c06140f18bde1d9c1d7812f0d36231404440ed98be326c6998cdf1a3a) (ReplayFast.packedGroup 6 0x13c021820d00d2098c12e857d043609b4309818902be012a006c041009e010c0428097002e003499a832101f615f40344017810a013c022804304ba01041068263012e000400b8015064203ec08d812100d2086c13683830096052c02b803d0e2a105c361841880af01dc07b808300ad00f6515939900ee155401e4097810a0c9c020408d8aa626fa042c0750083010c0208085009e098c1b5853d0f82481c3b7810c810b010c02780410ae603fc11e40418082000417c404180860114009808505a6076c8d187c107620c140204085808e0ca203bc46307a5013e07f804f010a231499a8698809f01dc0274085810a0c9c029408580ea014a03bc05300860e7a02ac1a3010a035409092010236040c8cd8077019217541f682b500a9021650c91fd0c1605041bd83aa80ff0dac1bc847080c301840338b9117622ecc98189df025600a45d68915173a111c1db85df1f4a2e9c5d48bab0b2e1782030c06717222ecc98189df1546062c1b48029173a111c453880d11320a5c5d5820126a22ecc5d680071739013e0008a7e807f1b843dc80848013002426f403d8e7e013c221403b863601fa01aca571a9e0a84674402fa016455c017914b20c202d4334809a805f00fc119803b006a44f439e9061093a1034203802f22aa451ca1584c300c600f48a8403b83f600fc119803a807f01842229283118a019c5d78435266a16b401f4061a29602e4033806103c500ee1f281fb081a101c01d4035806a4562045c23502b219da041c1ef08c501067338040810303f418a407b839201ce16384210362082a035c5190881019652b8a5914a628f404689b4807b03340a8803c80c740bc03280632132101c84b90a100ce427c2f18fdb005e0692032d093213e428401a8fda80c7111484f90990cc20004334902f016e2952030d30313bd014e0338b1300ce014c14f800113bd014e029802900bb019c5d7405380020512026c51b024d01260878524808f2714034403f922a086201ec1810f32368a01dd0d322aa4564830809f228d006603281d8801700640054005800a1eea01cc00510fd00de388870b009900662c28037000248ac00c932b0be204d41b385dd02ca22241ba8711064e08240bc813b260200e408c89e8807306fc9a591c30381006600c8585007217744a78165027605e40b4870b0e220c9c18d890d111206fc3458315099e01242d2803b02f6034403080da8077133c21687928033161401c85dd129e059409c8169064e222401b81bf02561f949a5807b003201242f784dd064e122c31285f4803300e42c2803702d21774193934b00f6059409c80012456006401b88c4807300dc462803701ea03ec109811b01fa0c9c9a58039000248ac00cc623003100e603b8054806f03e41be858502d2070c9b593a304be105c07a80fb01424d9a00cd33513d1004607d80f28017070c000922b116a0774199400580a600f42048019000a18bc02e803d0b22114c22f845d0016004401c8ced14b60a846ad4011803200f422e845f08a6001431785910b1e033a005c03d0032117422f8453000a18bc2c8858d19e235a41508a5e800b017401f80110b1a162c035800b007605442ae886510ce212440e8037115e014c01e8f69000a3ea201dc03d00a6011c0088e510d8638fc7378db11cb639aa005c04700c639ac01f8011007616442c6858f0b1605442ae886510d2219c3bd87b1103a369c2da800b07bd01ae0238e6500ba004401f8de100d63a5c03981d11f4211e4426881d115e3ef2039cde1008e399402e8053007a004478b8fb9113a08dc4e58f5f0d863b1a035c0110bda01ac02e803f0c1a0042035cfb9007e08947de405d8022017403984b109523eb47d0806b1ebe018c7dc407380ba011c0088e651cc2129472e806b1ca2018c735406b80a6001401e40638022179401f803b03560f1a02ec047002212bc2558e6480a7017400c856300a6006401e85910b1a114c503405380a6006401e85910b1a114c2bd8aee80a7006401e87210b2216340b8816d0e36014c38a84531ad613546374053807a00642d48047002200fc0298e5507ee208c40b86271cd5014e008803f029e12bc79440198b1a162c6a0803d007e1c842c881710e36162c03585450812159c2b680191402014c0318d591b0a0204667845708aa053c535870311621ffc19b82150105018e035803d0812011c01f80631caa39bc1fb861f1046223c2768e6a80c7014c00c806b0ada00442c7858b01d612a42578f9d247213ec63e405380a6018a00cc05300c619ec035856d0ace00f4204854500a600fc008803b00321c9c390871b0b1601cc1138d8508ae1154535853f1b020a7c6ff8081029e1c0c45c889b0116054c0da85e50cc5022e79187831d190206023803f002200ec72a81531cdd01ce035856d0e4205c40b6871b0b16353426a8c6280d701ac2c8803d08aa162c691406b800200f402e83fd08c5017600883c1082d014e1fa805300220f042c6858b082e0ff46a0405380a616342c585911ace011c01e84091111014e2c6858b0b22359c00883c10ade105a023c07300a6011c02e803d00220f042c580810cf649dc06b80cb12ce039c22b8455037e022c20b806b07e201b421780970ede0e1c2a38387070602f410d8a7680d7017400883c1082e014c040867b00e649dc07381bf0116)) (q (ReplayFast.packedGroup 6 0x6600480070016031453f806901e200ac0c582fd064e00d402c82a1252a327c407880b055a1fd43ff826b066206f410a8018805732d41508cc480330064004800700950066004800714fe002c034801900564d7402a9389257a016410482592266176489a865d14a900ae004800714fe01a40df84630ece15e40448417005a00ac2e685d526960b1c10b81c9141a1aea016c00b0af2017402c8089035e009405781eb00ea0724104851101da1f94183810300d500ae2bc81af036210141dc8259005a07340e584bd03ee00aa016c5430286138200cc009000e29fc03481bf003201047d389f314a900660df80f1041202bc163938905d20f0439e80890afe502420a802d080a284c05781af03620a3c04a825924fa0062020c07b060d001e00480690c92001c99a8069138a0182003c00900d24fbc364800900d227140438105117e4fbc3249335060e001c6728a53193a07946318d4d06ba06441d1821b0082203c13a85f31a71001e00480690c924cd44e2808727de22fc3348445060e01240b780410892038403f804f000e11cc79a404f989e322c4698ce88093002418380690b3e00cc028804900fe013c01f8cb4809f001c4df8f3508e21514280804e80ff33ac6a981751e6901462cf830700a233ac6a98d350a123cd2024c3070bc2012410a80810245014618380511a6602346744051876e317c66080ef1935012631288730d310106971821b02f205fc31292e0807f313c64580ef19d1005e2598521005d002697a805125d20c843088067001206845c880e3175a277c5d886810081002602892df0ed21d3434a834b25d20c8430881bf074e0dac04580170d021a7c95e807f042a0964019803f001235446a98ca3199211340428318807f14d409440098066063c0df8009198a331c644844d010a0baa004c1bf1f8a002404293ba8067287452b8a0b145e03bc52c40178c22005c3258093012e3f140c78557277600fc07780e501a600cc28080b700922872045cd4914a6079414686811815014696f876925d20c8434a8611281201441d3836b0116005c3258093012e3f146a48a53051a302a04bc9b515ca0a345564093998a28bc1468bec8117502419083a70ed20dac041874d037e077c13293770d3e01fc0f2818f010a169c438886d0fea20dc0458a591aa2328c6948c69199219cc18193ff248617f2045c18f0116327c61e8c890fa22872045c5a710da1a941758c5d18ca18ec62340858a0214242728c9b1982317c0778d3480a34ba4a0483210c22019c0d08b91175a277c5d893770083064c5cb822905d500b6a1586690fb641d4042826522f6022c00080410126189410f821d012e00b412c820922be40548809389016601441e983bb135e0a9a016c09303be41d413290e1005a1f243f382a50166405204bc085011645ec31280930426010412c913922be0e7404b81f4810b0214020826301360214870808b0002010420c841304ba02749b38339067e449c2d182cd058a42ac89c820f07e1026e042804104ba01040ea8262810b1f6c04280690642026c244901481370eb402083a70a7a44e40008a17151a26f454280971f8a457c1b58a36812f0b440e790aa810b022c3fc80030109024e5ae82052029022e83a917b22ee405421c917c810b1f6c5ae4041a2fa45ec33480408107119c6a540798b0200442ee4077843602f203ac6eb080101ae045806280bf339c2258a3c80bb0dcc999405b864e01aa02bc373068501561038681060d013e008894e8097097413c40458a3a011497180a70456028c27340458c9a1944201404380220492020c65d00b900f618b83ac806f00442d0403182563392013c3770152002c5338698802300c4008825d002200c407a80fb004e056c0b54027806e50ac013895e806f004424d80308023004495b4027806e01a407d813d004e00c41b8801101fa0c5c03c891d062e04841a285e70b8e06e402a4027806e00c41d38026806f00c41b8813d01ea03ec1f6816f118207c4378833a804f00c41b8825f00620dc409e8011000206fc11084e900b6009c169923f04c500c602980118016004419390f2802303f400880310d321844008c01100d200dc07d80f50e6202849958212806f047428c80ab006d0046008803d023a00dc034403da41a03f40958521096607e401e401184224d7c08880f501f606fc02f89b9014a004201ec307005d00de0df847b0181006601581cb0a050056280811e8027282c0b18a3c801b03ec0068043009e00f42be803d00d10036021804f04c60dcc006876504ba005437e926f0ccd003601e80190026013c02180fb008215f40069389000204840be8462801b010c02780fb007a004c020857d04c60034178832f006d0106009800d007a000418d8026807b004c18b800c8033004c006804f0086011400a82630832058418b825d04c6006410d80688033069c20c838304620f4c3868713017d004e027804300ea004c1d3853d075a1f0400c80c7007a0614131403d8c1221ac12140198026010c02780750f821114131836b075a14f41d38538802701d400680130002043c01e82f305ee1cbc39b8019255e0be201ec00100ea0be402780430672011416980fb00ea003402780430026024c0ec8649266a15f200bcd5114b20a34608400d8082010c10981210236003402092e901f6) (ReplayFast.packedGroup 6 0x27341468b2b263a1c8c08640338012014c01586110c660a7c01c931d0e4600ca01cc03b00560a7c00480530c664c7451783ad0a7a0e9c5298a59136a00e410a865f105900e61d389b50a7a29641d68a53263a28bc95e94091f8a282a015c01300ce2ebc673800916ba1844319931d198a00ac95e80391aa201041d683a71a92502451a8ae48083353c63280ef062e327a01cc37904bd00ae0098ce700ce2ebc01587231aa100ae0098ce700ce2ebc0048b5d0c664c74662802b06aa3192015c01319ce019c5d7800916ba18cc98e8cc50dc208543088d4f14aa00e440287ff005622c405b802715ca28d40b38d490dc634c201cd317026e2b940478d42805729540098ce700ce2ebc0048b5d0c664c7466287b70f4e00e40138ae5031628d40158d49245a114c12c8d250cb64b9201cc01319ce019c5d7800916ba18cc98e8cc514aa111405d802b004e2b92015c1311bee19e40618d4880270e6c53f82f9022e06fc30a80390056012c020821b0c4a079c50e801300ba29641ae9413101e20443fa87b7003a0c9c022806d018a23745279235270a29441558076808300ac0258a5500720e6c30a82f9022e28bc1a680410c4a079c50e80130ebe203c3fa924300da293a020c02b145e0e6c10a8055143a004c020804b832a0634529812b136901061cd8615055a0d340158a55009a1d7c52c880b00161ffc19880c4805700e41cd861505f2045c0c882a100b60104015804b042a25141a6839b05f2327c17f82ad009a35440058019018a018c19880eb0ffe2374405812f0215013615682ff069a258ca09404b87361854020802b0542064401c82f9022e189495e81e71a4a327c04882ff009a2b940058d51281a012a026cc9f055a04c40274041854200e41cd861514fe0be408b821b0082079c02640398736045c17c80390093012453f403980720a840c8839b0c2a00d418682f903be045c1328c9f00ae00ac1a682ad01de4a546a8880f1016002c00c87f50ffe03149ff9243066201442fe82150c4a448202bc03905420e6c30a8a7f022e0104026c05d06ba354201cc39b0c2a00d4186865514fe045c02a805700ba29641ae803903d201dc0628a5103ae479a01cc39b022e0be453f80570072071c19c4039873600d402a8615022e29fc186805700ba4d7401c8a550d3219f47d38eb1009a118a02ec3f306e605e42b581ba80af0e6c01a8055143a00e430a830d0caa0be408b8a2f00660d34156800b0032031403191e7026203ac13e802d11ba04240978a4f08c6502424c912280ab0e6c17c8a7f022e06fc01d807a80730034072839b14fe0be408b8615060e017402b82a10db21ce450e80a101aa017c1cd80350d4a0a8432a8a7f022e0e2c8f3880f10161fb401c80550c7a28bc9ae8a4a80af19541cd8035001a039453f81170c2a0c1c02e82a1143a015c15580d5273a0fb410d816f04e603140de91e7281609aa02bca1d07360c1c30a8a7f022e015c02fc9b5001607a401940578caa0e6c01a8a7f022e06348f3880f0fda0154517807700ae294450f8a5880ab0d6c0c6805502ed01761cd83070c2a00d40728a7f022e295464f819100ba017c02092950056203c15680ef0fda354416b800b00aa031202eca55001a0e6c53f811700a203549ce8ae507da366202dc00d0736185452a8a7f05f2045c02d80d507da028439f805d273a01046cc835b0189017618e811280b70e6c17c811700b6072417a405b8736295408b8a7f0c2a017c020802b193e0ab402d813100b9017e1a5834d0376331202dc39b05f20c9c1cd8615193e0bfc88f805b00bb0044572405b87362954020802b0c2a327c17f80e503220be40a6838300b634ec92183bf0fee02c40aa4055855a04c41ad82ff07360be40ef811704ca00d432a86a5252a2c1c407880b04fa1fd43ff810705ce01c4198405185560a841718c9f0caa0e6c01a8117037e18548fc835b23ce0104407802b05760ae43fa81312486173c2ea85c7003e03640168d3b07d20cd2024c1bf03920c6c0394041873629fc17c82a10322045c10d86250092031402081e7193e01446a1814900ee0fcc30a82ab1aa20bfc3aa83a3101e1fd49c2804a80a30e6c02480c5008229fc17c82a10322045c0df813300a206ec1b986151aa21d5436f84d511ba0c9c022405187360124062813305420be453f8117043601040f38c9f26ba3494048862503220aac30a82ff009f0efc025c06d1a75012608b839b14fe0dc451640418542319432a839b006a045c53f821b0c4a0be41508191061a479c407880d0fea22640209361193e01246a886ed06e6037402b40498d4a0c342bb82970a02350c03b82ab02024e1469d40418736053453f82f9022e03c40e3857c8033002c004800714fe01a4078805905fa0314132806703be0c9c01a8019143a28f46828a2f0d4a0ab40c683a3026200b440788111016235413e8a4b0fea20f43ff871f0dce05cc084826b066217f40cd84288033001c004800b018a0bf453f806901e20c9c01a80df00b2062c01581310032322c156802d19ba01040488a9d000b1fd40024041800e002400580c505fa29fc03480f1064e00d4015801919ce1d5c02c8c8b02620ab40168cdd0c7a1a948e68ce30212338424c80410a2e0622020ccdd00be339c231912b0cba44a2016d389257a06f410a90f704d5))) (q (q (ReplayFast.packedGroup 5 0x1a2443888a5138a0d2c79a8ce901d2373c28a8ce0802f01a400289c50012001c00b92c90085005e03480050c924cd4009c00500d2001c2be8052801300140348649000e014c0df8009236e48740bf80a7042a086c0098669000611141a88017138a16b400d82070a02045200bca290131004e03486fd00090046002800714a62d6c14d8ce4801f28f45298b8d145d002600280691452003c004400d800a001c0068b60801f011c002400d99d60a6c52c4009801201a400286fd001a145434c400d800a001c1038009000a001c02980690dfa140446b800b002200dc97c92bf04b21f02005c62900ca0a6c8e48ce8801301a40028007037e27140058009004a007c09684e701ae081c27b8016801700145148068801301a400289c5000e014c005800d060a00bc0048485053607fa004d1a300110036002800700a6149c006812c801719a42228649266a27140df8b4919d233ac672800b1916149c0e9800d001e08ac56892e3146a32d2005c2df0612468c017921300134fbc9cc40058012001401a8013004e322c51e8615003a3394056819300161404175400b8026002451e801d015a33940028027060e185400c8035191601a401784752426120c0108cb5057600fc1568ceb2246002c23180c500b204c40164021802600240028035003a339400c8027060e00bc909811108ea28f40568a7f05f201a40df821b00ba189423d85c9003612ea00ec0050012009c1838019002629fc034801d005e0084986923c804306fc0c1869f26dd00760048013000a01a453f80270c2a28f401a812b018a007402e851b0d3100760c5812b060e322c65a8059007e0ab40988ceb005a05f466e851701220efc67040198012001401a8013004e322c53f82f900d2185400c8ceb01de32d410d81c704b9001600482f9064e0074002802b0012004c51e8031001633ac010886f113232d4370807911ba167c11f4021802248942a285dc800b0024009801d196a00cc0de80271916037c51e8069018a062c0988021000a0ab4627402180120be453f80690066073410f826d037e15d40048615002628f4062818b003a32d453f82f900d200ac675875106be008a002c625257a01b466e8ce101221a9c084800505d900760158013001201a453f82f926ba337431e821b0c4a00cc0e580271916037c0df861500720074010806d008a03140a08ce111ba03ac1f986a719d61d4442f8ce300ee01bc8fc860b140210247ad403980120c9c17c403380120be4193800904220be2013c00905f2012403440098056002401989cd007200f43048053051a2cac98e802700a61c8c29c40398c22002402980330056) (ReplayFast.packedGroup 2 0x1a400480130cd211149f788bf255e271419482fd037e095c001800b05de005c98d80830a12066400a8215024617840ff829b24250056280864903a6189495f8b630146005200bc25900f9004e002800700a6098c002800700a619a422280690012005c37e800d002604ac0088501117e05bc17e800f0326)) (q (ReplayFast.packedGroup 1 0x1c0298009266a00343348445117e2714194810f05fa0044001804302de14042cf800f1e6a064c6748aa1076e338428a819880070044002800700a6) (ReplayFast.packedGroup 0 0x1000a00a400280690c9216b400280690c92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28498 : (runProg 6 (evenMask 217) (s28498,get4 s28498 0) p28498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h58 h68 h70 h76 h80 h88 h90 h100 h102 h116 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28498 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R (R Z6790 u68 68) u116 116),(R u1 Z3 1)⟩,⟨(R u24 Z987 24),Z4811,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z1906 102),Z5462,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2633 113),(R Z6052 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z261,Z3773,(R (R Z7029 u70 70) u118 118),Z261⟩,⟨(R u24 Z1186 24),Z4896,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2110,(R Z5580 u90 90),Z2110,Z2110⟩,⟨(R u113 Z2955 113),Z6194,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z503,Z4189,Z7355,Z503⟩,⟨Z1396,Z5183,Z1396,Z1396⟩,⟨Z2242,Z5738,Z2242,Z2242⟩,⟨(R Z3199 u58 58),(R Z6438 u116 116),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z752 79),Z4648,(R Z7761 u118 118),(R u79 Z752 79)⟩,⟨(R Z1548 u90 90),Z5315,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u102 Z2392 102),Z5847,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3321,(R Z6623 u118 118),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,(R Z6869 u68 68),(R u65 Z26 65)⟩,⟨Z1057,Z4832,Z1057,Z1057⟩,⟨Z1989,Z5493,Z1989,Z1989⟩,⟨(R u49 Z2707 49),(R Z6080 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3858,(R Z7116 u118 118),(R u79 Z335 79)⟩,⟨(R u24 Z1202 24),Z5073,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2138,(R (R Z5615 u36 36) u100 100),Z2138,Z2138⟩,⟨(R u63 Z3019 63),(R Z6226 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4316 u90 90),Z7569,(R u76 Z607 76)⟩,⟨(R u76 Z1437 76),Z5206,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2289 u100 100),(R (R Z5763 u36 36) u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u63 Z3239 63),Z6496,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4712,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u24 Z1621 24),Z5368,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2476,Z5890,Z2476,Z2476⟩,⟨Z3378,Z6659,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R (R Z6914 u70 70) u116 116),(R u1 Z45 1)⟩,⟨Z1083,Z4854,Z1083,Z1083⟩,⟨Z2028,(R Z5515 u90 90),Z2028,Z2028⟩,⟨(R u63 Z2826 63),Z6108,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u80 80),Z3881,Z7193,(R (R (R Z401 u68 68) u70 70) u80 80)⟩,⟨Z1287,(R (R Z5117 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2169,(R (R Z5665 u36 36) u100 100),Z2169,Z2169⟩,⟨(R Z3092 u58 58),Z6272,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u79 Z656 79),Z4425,(R Z7650 u118 118),(R u79 Z656 79)⟩,⟨Z1494,Z5247,Z1494,Z1494⟩,⟨Z2345,(R (R Z5779 u36 36) u100 100),Z2345,Z2345⟩,⟨(R u127 Z3258 127),Z6552,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z939,Z4767,Z939,Z939⟩,⟨Z1712,Z5408,Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R Z5980 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R (R Z6702 u116 116) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3739,(R Z6977 u70 70),(R Z139 u68 68)⟩,⟨(R (R Z1127 u70 70) u118 118),Z4879,(R (R Z1127 u70 70) u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨(R u102 Z2072 102),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u24 Z2878 24),Z6151,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z452 65),Z4036,Z7250,(R u65 Z452 65)⟩,⟨Z1343,(R (R Z5152 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2192,(R (R Z5711 u36 36) u100 100),Z2192,Z2192⟩,⟨(R u63 Z3128 63),Z6332,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z716,Z4536,Z7691,Z716⟩,⟨Z1515,(R (R Z5276 u36 36) u100 100),Z1515,Z1515⟩,⟨Z2375,Z5824,Z2375,Z2375⟩,⟨(R u63 Z3274 63),Z6588,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u24 Z971 24),Z4792,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1808,Z5436,Z1808,Z1808⟩,⟨Z2541,(R Z6015 u68 68),Z2541,Z2541⟩,⟨Z3536,(R Z6752 u68 68),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R Z6822 u68 68),(R u1 Z8 1)⟩,⟨Z998,(R Z4815 u90 90),Z998,Z998⟩,⟨(R u102 Z1952 102),(R (R Z5468 u36 36) u100 100),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2652,(R Z6062 u70 70),Z2652,Z2652⟩⟩,⟨⟨(R Z272 u38 38),Z3795,(R Z7065 u116 116),(R Z272 u38 38)⟩,⟨(R u24 Z1190 24),Z4900,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2119,(R (R Z5588 u36 36) u100 100),Z2119,Z2119⟩,⟨(R u122 Z2994 122),Z6200,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4214 u36 36) u100 100),(R Z7380 u116 116),(R u15 Z531 15)⟩,⟨Z1403,Z5193,Z1403,Z1403⟩,⟨Z2254,Z5742,Z2254,Z2254⟩,⟨(R u122 Z3209 122),(R Z6444 u118 118),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z4661,(R Z7809 u116 116),(R (R u79 Z757 79) u80 80)⟩,⟨Z1553,Z5323,Z1553,Z1553⟩,⟨Z2401,Z5853,Z2401,Z2401⟩,⟨Z3326,Z6635,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R (R Z6878 u68 68) u116 116),(R u65 Z32 65)⟩,⟨Z1070,Z4836,Z1070,Z1070⟩,⟨Z2003,Z5498,Z2003,Z2003⟩,⟨(R u113 Z2743 113),(R Z6088 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3863,Z7128,(R u79 Z344 79)⟩,⟨(R u24 Z1208 24),Z5089,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2145,Z5634,Z2145,Z2145⟩,⟨(R u127 Z3045 127),Z6236,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),(R (R Z4332 u36 36) u100 100),(R Z7615 u116 116),(R u76 (R Z615 u68 68) 76)⟩,⟨(R Z1442 u90 90),Z5211,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2302,(R (R Z5767 u36 36) u100 100),Z2302,Z2302⟩,⟨(R u63 Z3245 63),Z6515,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z887,Z4751,Z887,Z887⟩,⟨(R Z1655 u80 80),(R (R Z5376 u36 36) u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2491,(R (R Z5954 u68 68) u70 70),Z2491,Z2491⟩,⟨Z3413,(R Z6667 u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3697,(R (R Z6929 u70 70) u116 116),(R (R Z87 u68 68) u70 70)⟩,⟨(R u24 Z1089 24),Z4858,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2039,(R Z5528 u90 90),Z2039,Z2039⟩,⟨(R u127 Z2841 127),Z6127,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z406,Z3886,Z7218,Z406⟩,⟨Z1293,(R (R Z5128 u36 36) u100 100),Z1293,Z1293⟩,⟨Z2173,(R (R Z5671 u36 36) u100 100),Z2173,Z2173⟩,⟨Z3096,Z6280,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z660 79),Z4452,Z7667,(R u79 Z660 79)⟩,⟨Z1499,(R (R Z5258 u36 36) u100 100),Z1499,Z1499⟩,⟨Z2351,(R (R Z5783 u36 36) u100 100),Z2351,Z2351⟩,⟨(R u127 Z3262 127),(R Z6559 u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z948,Z4772,Z948,Z948⟩,⟨(R Z1736 u36 36),Z5414,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2528 113),(R Z5990 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3491,(R (R Z6714 u68 68) u70 70),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3749,(R Z6983 u70 70),(R (R Z165 u12 12) u36 36)⟩,⟨(R u24 Z1132 24),Z4884,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2086,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2086,Z2086⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6158 u116 116),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z469,Z4128,(R Z7262 u116 116),Z469⟩,⟨Z1364,(R (R Z5156 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2204,(R (R Z5715 u36 36) u100 100),Z2204,Z2204⟩,⟨(R u127 Z3152 127),(R Z6342 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),(R (R Z4560 u36 36) u100 100),(R Z7702 u116 116),(R (R Z723 u70 70) u80 80)⟩,⟨Z1519,Z5294,Z1519,Z1519⟩,⟨Z2380,Z5829,Z2380,Z2380⟩,⟨(R u127 Z3294 127),(R Z6595 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u24 Z975 24),Z4796,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1814 u100 100),Z5441,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2547 49),(R (R Z6022 u68 68) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3551,(R Z6764 u68 68),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R (R Z6836 u68 68) u116 116),(R u1 Z18 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z4820 u90 90),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u102 (R Z1972 u70 70) 102),(R (R Z5472 u36 36) u100 100),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R Z2668 u36 36),(R Z6067 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u15 Z309 15),Z3811,Z7101,(R u15 Z309 15)⟩,⟨(R u24 Z1194 24),Z5057,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2128,Z5602,Z2128,Z2128⟩,⟨(R u122 Z3005 122),Z6208,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4268,(R Z7392 u116 116),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1412,Z5197,Z1412,Z1412⟩,⟨(R (R Z2268 u12 12) u36 36),Z5746,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u122 Z3216 122),Z6472,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u15 Z766 15),Z4680,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5330 u36 36) u90 90) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5858,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3352,(R Z6642 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,(R Z6892 u70 70),(R u1 Z37 1)⟩,⟨Z1075,Z4841,Z1075,Z1075⟩,⟨Z2010,Z5503,Z2010,Z2010⟩,⟨Z2775,(R (R Z6094 u70 70) u118 118),Z2775,Z2775⟩⟩,⟨⟨(R u24 Z356 24),Z3873,Z7146,(R u24 Z356 24)⟩,⟨Z1273,Z5101,Z1273,Z1273⟩,⟨Z2154,Z5643,Z2154,Z2154⟩,⟨(R u127 Z3056 127),Z6248,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4360,Z7637,(R u15 Z621 15)⟩,⟨Z1468,(R Z5224 u90 90),Z1468,Z1468⟩,⟨Z2318,(R (R Z5771 u36 36) u100 100),Z2318,Z2318⟩,⟨(R u127 Z3250 127),Z6534,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z903,Z4755,Z903,Z903⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5380 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2504 u80 80),(R Z5959 u68 68),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3420,(R Z6680 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3713,(R Z6940 u70 70),(R u1 Z91 1)⟩,⟨Z1093,(R (R Z4863 u36 36) u100 100),Z1093,Z1093⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5534 u90 90),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2850 127),Z6135,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3992,Z7232,(R u65 Z434 65)⟩,⟨Z1300,(R (R Z5138 u36 36) u100 100),Z1300,Z1300⟩,⟨(R u122 Z2178 122),Z5692,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u122 Z3109 122),(R Z6288 u118 118),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨Z689,(R (R Z4476 u36 36) u100 100),Z7673,Z689⟩,⟨Z1504,Z5266,Z1504,Z1504⟩,⟨Z2358,(R (R Z5787 u36 36) u100 100),Z2358,Z2358⟩,⟨(R u63 Z3266 63),(R Z6564 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z953,Z4781,Z953,Z953⟩,⟨Z1765,(R Z5423 u90 90),Z1765,Z1765⟩,⟨(R u113 Z2532 113),(R Z5996 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3500,(R (R Z6726 u68 68) u70 70),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3760,(R (R Z6990 u70 70) u118 118),(R u1 Z200 1)⟩,⟨Z1171,Z4888,Z1171,Z1171⟩,⟨Z2095,(R Z5562 u90 90),Z2095,Z2095⟩,⟨Z2912,(R Z6164 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R Z483 u12 12),Z4144,(R Z7285 u118 118),(R Z483 u12 12)⟩,⟨Z1376,Z5168,Z1376,Z1376⟩,⟨Z2218,Z5727,Z2218,Z2218⟩,⟨(R u127 Z3163 127),Z6407,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4574 u36 36) u100 100),(R Z7724 u116 116),(R u15 Z734 15)⟩,⟨Z1534,Z5303,Z1534,Z1534⟩,⟨Z2384,Z5839,Z2384,Z2384⟩,⟨(R u127 Z3298 127),Z6608,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z979,Z4800,Z979,Z979⟩,⟨Z1885,Z5448,Z1885,Z1885⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z6032 u70 70),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3572,(R Z6771 u68 68),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R (R Z6845 u68 68) u116 116),(R u65 Z22 65)⟩,⟨Z1048,(R Z4825 u90 90),Z1048,Z1048⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z5488,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R Z2672 u36 36),(R Z6072 u70 70),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u15 Z320 15),Z3823,Z7111,(R u15 Z320 15)⟩,⟨(R u24 Z1198 24),Z5065,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2134,Z5607,Z2134,Z2134⟩,⟨(R u122 (R Z3014 u90 90) 122),Z6220,(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩⟩,⟨⟨(R u79 Z557 79),Z4300,(R Z7442 u118 118),(R u79 Z557 79)⟩,⟨Z1427,Z5202,Z1427,Z1427⟩,⟨(R u76 Z2278 76),Z5750,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3233 63),(R Z6482 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4692,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5345,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5870,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3372,(R Z6647 u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3683,(R Z6906 u70 70),(R u1 Z41 1)⟩,⟨(R u24 Z1079 24),Z4847,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2022,Z5508,Z2022,Z2022⟩,⟨(R Z2779 u38 38),Z6103,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u24 Z372 24),Z3877,(R (R Z7170 u116 116) u118 118),(R u24 Z372 24)⟩,⟨(R Z1282 u90 90),(R Z5108 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u122 Z2165 122),Z5657,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u127 Z3063 127),Z6256,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4384 u36 36) u90 90) u100 100),Z7645,(R u79 Z645 79)⟩,⟨Z1478,(R Z5234 u90 90),Z1478,Z1478⟩,⟨Z2339,(R (R Z5775 u36 36) u100 100),Z2339,Z2339⟩,⟨(R u127 Z3254 127),Z6540,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z914 u90 90),Z4762,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5401,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2514 49),(R Z5966 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3458,(R Z6691 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3726,(R Z6972 u70 70),(R u65 Z127 65)⟩,⟨Z1107,(R (R Z4867 u36 36) u100 100),Z1107,Z1107⟩,⟨Z2064,(R Z5539 u90 90),Z2064,Z2064⟩,⟨Z2860,Z6143,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4012 u36 36) u100 100),Z7238,(R u65 Z446 65)⟩,⟨(R Z1310 u58 58),Z5145,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u122 Z2182 122),Z5701,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3124,Z6312,Z3124,Z3124⟩⟩,⟨⟨Z695,(R (R Z4515 u36 36) u100 100),(R Z7680 u118 118),Z695⟩,⟨Z1511,(R (R Z5271 u36 36) u100 100),Z1511,Z1511⟩,⟨Z2367,Z5819,Z2367,Z2367⟩,⟨(R u63 Z3270 63),Z6576,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z966,Z4786,Z966,Z966⟩,⟨(R Z1787 u36 36),(R Z5428 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2536 113),(R Z6003 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3517,(R Z6732 u68 68),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3764,(R Z6996 u70 70),(R u65 Z233 65)⟩,⟨(R Z1180 u88 88),Z4892,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2105,(R Z5568 u90 90),Z2105,Z2105⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6176,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z492,Z4172,Z7336,Z492⟩,⟨Z1392,Z5176,Z1392,Z1392⟩,⟨Z2237,Z5734,Z2237,Z2237⟩,⟨Z3177,Z6423,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4588 u36 36) u100 100),Z7736,(R u79 Z748 79)⟩,⟨Z1541,Z5309,Z1541,Z1541⟩,⟨(R u102 Z2388 102),Z5843,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3317,(R Z6618 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u24 Z983 24),Z4806,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z1894 u38 38),(R (R Z5454 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2597 49),(R Z6039 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3579,(R Z6775 u68 68),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R (R Z6815 u68 68) u116 116),(R u1 Z4 1)⟩,⟨(R u24 Z988 24),Z4812,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1911,(R (R Z5465 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u113 Z2634 113),(R Z6054 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3774,(R (R (R Z7034 u70 70) u116 116) u118 118),(R Z269 u38 38)⟩,⟨(R u24 Z1187 24),Z4897,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2112,(R Z5581 u90 90),Z2112,Z2112⟩,⟨(R u113 Z2956 113),Z6195,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z510 u90 90),Z4191,Z7357,(R Z510 u90 90)⟩,⟨Z1398,Z5186,Z1398,Z1398⟩,⟨Z2243,Z5739,Z2243,Z2243⟩,⟨(R Z3200 u58 58),(R Z6439 u116 116),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z753 79),Z4652,(R (R Z7766 u116 116) u118 118),(R u79 Z753 79)⟩,⟨(R Z1549 u90 90),Z5316,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2393,Z5848,Z2393,Z2393⟩,⟨Z3322,(R Z6624 u118 118),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R (R Z6871 u68 68) u116 116),(R u65 Z27 65)⟩,⟨Z1058,Z4833,Z1058,Z1058⟩,⟨Z1990,Z5495,Z1990,Z1990⟩,⟨(R u49 Z2719 49),(R Z6083 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3859,Z7118,(R u79 Z340 79)⟩,⟨(R u24 Z1204 24),(R (R Z5078 u36 36) u100 100),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2140,(R (R Z5616 u36 36) u100 100),Z2140,Z2140⟩,⟨(R u63 Z3024 63),(R Z6227 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),Z4320,Z7571,(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨Z1438,Z5207,Z1438,Z1438⟩,⟨Z2295,(R (R Z5764 u36 36) u100 100),Z2295,Z2295⟩,⟨(R u63 Z3240 63),Z6503,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4716,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1629,Z5370,Z1629,Z1629⟩,⟨Z2477,Z5891,Z2477,Z2477⟩,⟨Z3380,Z6660,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3690,(R (R Z6915 u70 70) u118 118),(R u65 Z69 65)⟩,⟨Z1086,Z4855,Z1086,Z1086⟩,⟨Z2029,(R Z5516 u90 90),Z2029,Z2029⟩,⟨(R u127 Z2834 127),Z6112,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3882,Z7196,(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1289,Z5120,Z1289,Z1289⟩,⟨(R u122 Z2170 122),(R (R Z5668 u36 36) u100 100),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R Z3093 u58 58),Z6276,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u79 Z657 79),Z4427,Z7652,(R u79 Z657 79)⟩,⟨Z1495,(R (R Z5248 u36 36) u100 100),Z1495,Z1495⟩,⟨Z2347,(R (R Z5780 u36 36) u100 100),Z2347,Z2347⟩,⟨(R u127 Z3259 127),Z6555,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z940,Z4768,Z940,Z940⟩,⟨(R (R Z1733 u36 36) u38 38),Z5409,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2525 113),(R Z5982 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3467,(R (R Z6703 u116 116) u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z147,Z3741,(R (R Z6979 u70 70) u116 116),Z147⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),Z4881,(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨(R Z2081 u100 100),(R (R (R Z5547 u36 36) u90 90) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2880,Z6152,Z2880,Z2880⟩⟩,⟨⟨Z455,Z4040,Z7251,Z455⟩,⟨Z1355,(R (R Z5153 u36 36) u100 100),Z1355,Z1355⟩,⟨Z2193,(R (R Z5712 u36 36) u100 100),Z2193,Z2193⟩,⟨(R u63 Z3136 63),Z6336,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4540,(R Z7694 u116 116),(R (R Z718 u70 70) u80 80)⟩,⟨Z1516,Z5285,Z1516,Z1516⟩,⟨(R u102 Z2376 102),Z5825,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3291 127),(R Z6590 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z972,Z4793,Z972,Z972⟩,⟨Z1809,Z5437,Z1809,Z1809⟩,⟨(R u49 Z2542 49),(R Z6016 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3543,(R Z6757 u68 68),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R Z6824 u68 68),(R u1 Z9 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R (R Z4816 u36 36) u90 90) u100 100),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u102 Z1955 102),(R (R Z5469 u36 36) u100 100),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2654,(R Z6063 u70 70),Z2654,Z2654⟩⟩,⟨⟨(R Z273 u38 38),Z3799,Z7073,(R Z273 u38 38)⟩,⟨(R u24 Z1191 24),Z4901,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2121,(R (R Z5598 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u122 Z2997 122),Z6202,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4216 u36 36) u100 100),(R Z7385 u116 116),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1405,(R Z5194 u90 90),Z1405,Z1405⟩,⟨(R Z2263 u36 36),Z5743,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u122 Z3210 122),Z6452,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u15 Z760 15),Z4668,(R (R Z7846 u116 116) u118 118),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5324,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5855,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3327,Z6636,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R (R (R Z6881 u68 68) u116 116) u118 118),(R u65 Z34 65)⟩,⟨Z1071,Z4837,Z1071,Z1071⟩,⟨Z2004,Z5499,Z2004,Z2004⟩,⟨(R u113 Z2744 113),(R (R Z6090 u70 70) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3864,Z7130,(R u79 Z346 79)⟩,⟨Z1235,Z5090,Z1235,Z1235⟩,⟨Z2147,Z5637,Z2147,Z2147⟩,⟨(R u127 Z3049 127),Z6242,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u80 80),Z4340,(R Z7616 u118 118),(R (R u76 (R Z616 u68 68) 76) u80 80)⟩,⟨Z1447,(R (R Z5212 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2312,(R (R Z5768 u36 36) u100 100),Z2312,Z2312⟩,⟨(R u63 Z3247 63),Z6516,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z888,Z4752,Z888,Z888⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5377 u36 36) u100 100),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2497,(R (R Z5955 u68 68) u70 70),Z2497,Z2497⟩,⟨Z3415,(R Z6668 u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3701,(R (R Z6930 u70 70) u118 118),Z88⟩,⟨(R u24 Z1090 24),(R (R Z4860 u36 36) u100 100),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2040,(R Z5529 u90 90),Z2040,Z2040⟩,⟨(R u127 Z2846 127),Z6128,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3934 u36 36) u100 100),Z7221,(R u1 Z414 1)⟩,⟨Z1294,Z5134,Z1294,Z1294⟩,⟨(R u122 Z2174 122),Z5681,(R u122 Z2174 122),(R u122 Z2174 122)⟩,⟨(R Z3097 u58 58),(R Z6282 u116 116),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨Z669,Z4456,Z7668,Z669⟩,⟨Z1500,Z5261,Z1500,Z1500⟩,⟨Z2352,(R (R Z5784 u36 36) u100 100),Z2352,Z2352⟩,⟨(R u127 Z3263 127),(R Z6560 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z949,Z4773,Z949,Z949⟩,⟨(R Z1737 u38 38),(R Z5418 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2529 113),(R Z5991 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3495,(R (R Z6715 u68 68) u70 70),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3756,(R Z6986 u70 70),(R (R Z166 u12 12) u36 36)⟩,⟨Z1155,Z4885,Z1155,Z1155⟩,⟨Z2087,(R Z5559 u90 90),Z2087,Z2087⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6159 u116 116),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z478,Z4132,(R Z7275 u116 116),Z478⟩,⟨Z1366,Z5165,Z1366,Z1366⟩,⟨Z2212,(R (R Z5716 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u127 Z3153 127),(R Z6344 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4564 u36 36) u100 100),Z7706,(R u15 Z727 15)⟩,⟨Z1528,Z5295,Z1528,Z1528⟩,⟨Z2381,Z5831,Z2381,Z2381⟩,⟨(R u127 Z3295 127),(R Z6596 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u24 Z976 24),Z4797,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1815 u100 100),Z5442,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2548 49),(R (R Z6024 u68 68) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3563,(R Z6767 u68 68),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R (R Z6837 u68 68) u118 118),(R u65 Z19 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z4821 u90 90),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),Z5484,(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨Z2669,(R Z6068 u70 70),Z2669,Z2669⟩⟩,⟨⟨(R u15 Z314 15),Z3813,Z7108,(R u15 Z314 15)⟩,⟨(R u24 Z1195 24),(R Z5059 u90 90),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2130,Z5604,Z2130,Z2130⟩,⟨(R u122 Z3008 122),Z6212,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4274 u36 36) u100 100),(R (R Z7395 u116 116) u118 118),(R u79 Z550 79)⟩,⟨(R Z1420 u12 12),(R (R Z5198 u36 36) u100 100),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2269,Z5747,Z2269,Z2269⟩,⟨Z3219,Z6474,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z767 15),Z4681,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5333 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5859,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3353,(R Z6643 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R Z6895 u70 70),(R u1 Z38 1)⟩,⟨Z1076,Z4843,Z1076,Z1076⟩,⟨Z2015,Z5504,Z2015,Z2015⟩,⟨(R Z2776 u38 38),(R (R Z6095 u70 70) u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u24 Z365 24),Z3874,(R Z7155 u116 116),(R u24 Z365 24)⟩,⟨Z1274,(R Z5103 u90 90),Z1274,Z1274⟩,⟨(R Z2157 u58 58),Z5646,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u127 Z3057 127),Z6250,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4364,(R Z7640 u116 116),(R u15 Z622 15)⟩,⟨Z1469,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1469,Z1469⟩,⟨Z2326,(R (R Z5772 u36 36) u100 100),Z2326,Z2326⟩,⟨(R u127 Z3251 127),Z6535,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z911 u90 90),Z4757,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5381 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2505 u80 80),(R Z5960 u68 68),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3451,(R Z6683 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R Z6941 u70 70),(R u1 Z92 1)⟩,⟨Z1094,(R (R Z4864 u36 36) u100 100),Z1094,Z1094⟩,⟨(R u102 Z2058 102),(R Z5535 u90 90),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2852 127),Z6136,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3996 u90 90),Z7233,(R u65 Z437 65)⟩,⟨Z1302,Z5141,Z1302,Z1302⟩,⟨(R u122 Z2179 122),Z5693,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 Z3110 122),Z6300,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z691,Z4492,Z7674,Z691⟩,⟨Z1506,Z5267,Z1506,Z1506⟩,⟨Z2360,(R (R Z5788 u36 36) u100 100),Z2360,Z2360⟩,⟨(R u63 Z3267 63),Z6570,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z960,Z4782,Z960,Z960⟩,⟨Z1783,(R Z5424 u90 90),Z1783,Z1783⟩,⟨(R u113 Z2533 113),(R Z5998 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3501,(R (R (R Z6728 u68 68) u70 70) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3761,(R Z6992 u70 70),(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),Z4889,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2096,(R Z5563 u90 90),Z2096,Z2096⟩,⟨(R u49 Z2929 49),Z6170,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z484,(R (R Z4152 u36 36) u100 100),(R Z7287 u116 116),Z484⟩,⟨Z1388,Z5172,Z1388,Z1388⟩,⟨Z2229,Z5728,Z2229,Z2229⟩,⟨(R u127 Z3164 127),Z6408,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4576 u36 36) u100 100),(R Z7725 u118 118),(R u15 Z735 15)⟩,⟨Z1535,Z5304,Z1535,Z1535⟩,⟨(R u102 Z2385 102),Z5840,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3299 127),Z6612,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z980,Z4801,Z980,Z980⟩,⟨Z1887,Z5450,Z1887,Z1887⟩,⟨(R u113 Z2577 113),(R Z6034 u70 70),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3574,(R Z6772 u68 68),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R Z6851 u68 68),(R u65 Z23 65)⟩,⟨Z1051,Z4827,Z1051,Z1051⟩,⟨Z1978,Z5489,Z1978,Z1978⟩,⟨Z2700,(R Z6075 u70 70),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z328 79),Z3829,Z7112,(R u79 Z328 79)⟩,⟨(R u24 Z1199 24),Z5066,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2135,(R (R Z5610 u36 36) u100 100),Z2135,Z2135⟩,⟨(R u122 (R Z3015 u90 90) 122),(R Z6222 u116 116),(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨(R u76 Z594 76),Z4301,Z7446,(R u76 Z594 76)⟩,⟨(R u76 Z1428 76),Z5203,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u76 Z2281 76),Z5752,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u63 Z3235 63),(R Z6484 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4696,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1606,Z5356,Z1606,Z1606⟩,⟨Z2454,(R Z5874 u68 68),Z2454,Z2454⟩,⟨Z3373,(R Z6648 u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R Z6908 u70 70),(R u1 Z42 1)⟩,⟨(R u24 Z1080 24),Z4848,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2024,(R Z5510 u90 90),Z2024,Z2024⟩,⟨Z2806,Z6104,Z2806,Z2806⟩⟩,⟨⟨(R u24 Z373 24),Z3878,Z7176,(R u24 Z373 24)⟩,⟨(R Z1283 u90 90),(R Z5112 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2166,Z5659,Z2166,Z2166⟩,⟨Z3068,Z6260,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z646 79),(R Z4396 u90 90),Z7646,(R u79 Z646 79)⟩,⟨Z1479,Z5236,Z1479,Z1479⟩,⟨Z2342,(R (R Z5776 u36 36) u100 100),Z2342,Z2342⟩,⟨(R u127 Z3255 127),Z6543,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z915 u90 90),Z4764,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5402,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2515 49),(R Z5968 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3460,(R Z6692 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,(R Z6973 u70 70),(R u65 Z128 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z4876,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2066,(R Z5541 u90 90),Z2066,Z2066⟩,⟨Z2871,Z6144,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z447 65),Z4028,Z7239,(R u65 Z447 65)⟩,⟨(R Z1311 u58 58),Z5147,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2184,Z5704,Z2184,Z2184⟩,⟨(R u63 Z3125 63),Z6314,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z703,(R (R Z4516 u36 36) u100 100),(R (R Z7685 u116 116) u118 118),Z703⟩,⟨Z1512,(R (R Z5273 u36 36) u100 100),Z1512,Z1512⟩,⟨(R Z2369 u38 38),Z5820,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3271 63),Z6580,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z967,Z4787,Z967,Z967⟩,⟨(R Z1788 u36 36),(R Z5430 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2537 113),(R Z6004 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3519,(R Z6736 u68 68),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3765,(R (R Z6999 u70 70) u118 118),(R u65 Z237 65)⟩,⟨(R u24 Z1183 24),Z4893,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2107,(R Z5571 u90 90),Z2107,Z2107⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6184,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u76 Z496 76),Z4176,(R Z7340 u116 116),(R u76 Z496 76)⟩,⟨Z1393,Z5177,Z1393,Z1393⟩,⟨Z2238,Z5735,Z2238,Z2238⟩,⟨Z3185,Z6428,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z749 79),Z4624,(R Z7751 u116 116),(R u79 Z749 79)⟩,⟨Z1542,Z5310,Z1542,Z1542⟩,⟨(R u102 Z2389 102),Z5844,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3318,(R Z6619 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z984,Z4807,Z984,Z984⟩,⟨(R Z1896 u38 38),Z5458,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2598 49),(R Z6040 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3585,(R (R Z6776 u68 68) u116 116),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,(R Z6818 u68 68),(R u1 Z6 1)⟩,⟨(R u24 Z989 24),(R Z4813 u90 90),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1923,(R (R Z5466 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2635 113),(R Z6056 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3793,Z7044,(R Z270 u38 38)⟩,⟨(R u24 Z1188 24),Z4898,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2115,(R Z5583 u90 90),Z2115,Z2115⟩,⟨(R u113 Z2958 113),Z6196,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z512,Z4192,(R Z7359 u116 116),Z512⟩,⟨Z1399,Z5189,Z1399,Z1399⟩,⟨Z2245,Z5740,Z2245,Z2245⟩,⟨Z3201,(R Z6440 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z754 79),Z4656,Z7771,(R u79 Z754 79)⟩,⟨(R Z1551 u90 90),(R (R Z5317 u36 36) u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u102 Z2394 102),Z5849,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3324,Z6631,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R (R Z6875 u68 68) u116 116),(R u65 Z28 65)⟩,⟨Z1063,Z4834,Z1063,Z1063⟩,⟨Z2001,Z5496,Z2001,Z2001⟩,⟨(R u113 Z2738 113),(R Z6084 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3860,Z7119,(R u79 Z341 79)⟩,⟨(R u24 Z1205 24),Z5087,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2141,Z5628,Z2141,Z2141⟩,⟨(R u63 Z3025 63),(R Z6228 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),Z4324,Z7572,(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨(R u76 Z1439 76),(R Z5208 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2300,(R (R Z5765 u36 36) u100 100),Z2300,Z2300⟩,⟨(R u63 Z3242 63),Z6504,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4720,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1645,(R (R Z5374 u36 36) u100 100),Z1645,Z1645⟩,⟨Z2478,Z5911,Z2478,Z2478⟩,⟨Z3395,(R Z6662 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R Z6920 u70 70),(R u65 Z70 65)⟩,⟨(R u24 Z1087 24),Z4856,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2030,(R Z5521 u90 90),Z2030,Z2030⟩,⟨(R u127 Z2837 127),Z6120,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),Z3883,Z7197,(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨Z1290,Z5126,Z1290,Z1290⟩,⟨Z2171,(R (R Z5669 u36 36) u100 100),Z2171,Z2171⟩,⟨(R Z3094 u58 58),Z6278,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u79 Z658 79),Z4428,Z7661,(R u79 Z658 79)⟩,⟨Z1496,Z5254,Z1496,Z1496⟩,⟨Z2348,(R (R Z5781 u36 36) u100 100),Z2348,Z2348⟩,⟨(R u127 Z3260 127),Z6556,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z941,Z4769,Z941,Z941⟩,⟨(R (R Z1734 u36 36) u38 38),Z5411,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2526 113),(R Z5984 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3488,(R (R Z6704 u116 116) u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3742,(R (R Z6980 u70 70) u118 118),(R (R Z163 u12 12) u36 36)⟩,⟨Z1129,Z4882,Z1129,Z1129⟩,⟨Z2083,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2083,Z2083⟩,⟨(R (R Z2906 u116 116) u118 118),Z6155,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨Z459,Z4044,Z7257,Z459⟩,⟨Z1362,(R (R Z5154 u36 36) u100 100),Z1362,Z1362⟩,⟨Z2198,(R (R Z5713 u36 36) u100 100),Z2198,Z2198⟩,⟨(R u63 Z3138 63),(R Z6338 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4548,Z7697,(R (R Z719 u70 70) u80 80)⟩,⟨Z1517,Z5292,Z1517,Z1517⟩,⟨Z2377,Z5827,Z2377,Z2377⟩,⟨(R u127 Z3292 127),(R Z6592 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z973,Z4794,Z973,Z973⟩,⟨(R Z1812 u100 100),Z5439,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2544 49),(R (R Z6018 u68 68) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3546,(R Z6759 u68 68),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3615,(R (R Z6826 u68 68) u116 116),(R u1 Z10 1)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z4818 u90 90),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R u102 Z1961 102),(R (R Z5470 u36 36) u100 100),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2656,(R Z6064 u70 70),Z2656,Z2656⟩⟩,⟨⟨Z300,Z3800,Z7076,Z300⟩,⟨(R u24 Z1192 24),Z4902,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2122,Z5600,Z2122,Z2122⟩,⟨(R u122 Z3002 122),Z6203,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4225,(R Z7389 u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1407,Z5195,Z1407,Z1407⟩,⟨(R (R Z2264 u12 12) u36 36),Z5744,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3213,Z6456,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z761 15),Z4676,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5325,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5856,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3328,Z6639,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3663,(R Z6884 u70 70),Z35⟩,⟨Z1072,Z4838,Z1072,Z1072⟩,⟨Z2006,Z5500,Z2006,Z2006⟩,⟨(R u113 Z2745 113),(R (R Z6091 u70 70) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z349,Z3866,Z7131,Z349⟩,⟨Z1236,(R (R Z5092 u36 36) u100 100),Z1236,Z1236⟩,⟨Z2149,Z5638,Z2149,Z2149⟩,⟨(R u127 Z3050 127),Z6244,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u80 80),Z4348,(R Z7627 u116 116),(R (R u76 (R Z617 u68 68) 76) u80 80)⟩,⟨Z1452,Z5219,Z1452,Z1452⟩,⟨Z2313,(R (R Z5769 u36 36) u100 100),Z2313,Z2313⟩,⟨(R u127 Z3248 127),(R Z6524 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z889,Z4753,Z889,Z889⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5378 u36 36) u100 100),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2502 u80 80),(R (R Z5956 u68 68) u70 70),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3417,Z6675,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3703,(R Z6935 u70 70),(R u1 Z89 1)⟩,⟨(R u24 Z1091 24),(R (R Z4861 u36 36) u100 100),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2050,(R Z5531 u90 90),Z2050,Z2050⟩,⟨(R u127 Z2847 127),Z6131,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3958,Z7228,(R u1 Z415 1)⟩,⟨Z1296,Z5135,Z1296,Z1296⟩,⟨Z2175,Z5683,Z2175,Z2175⟩,⟨(R u122 Z3100 122),(R Z6284 u116 116),(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨Z671,Z4468,(R Z7670 u116 116),Z671⟩,⟨Z1501,Z5263,Z1501,Z1501⟩,⟨Z2354,(R (R Z5785 u36 36) u100 100),Z2354,Z2354⟩,⟨Z3264,(R Z6562 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z950,(R (R Z4774 u36 36) u100 100),Z950,Z950⟩,⟨(R u102 Z1756 102),(R Z5420 u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2530 113),(R Z5992 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3496,(R (R Z6719 u68 68) u70 70),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3758,(R Z6987 u70 70),(R (R Z167 u12 12) u36 36)⟩,⟨Z1167,Z4886,Z1167,Z1167⟩,⟨Z2089,(R Z5560 u90 90),Z2089,Z2089⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6160 u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4136 u90 90),(R Z7281 u118 118),(R Z480 u12 12)⟩,⟨Z1367,Z5166,Z1367,Z1367⟩,⟨Z2214,Z5725,Z2214,Z2214⟩,⟨(R u127 Z3154 127),Z6402,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4568 u36 36) u100 100),Z7707,(R u15 Z730 15)⟩,⟨Z1529,Z5299,Z1529,Z1529⟩,⟨(R u102 Z2382 102),Z5833,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3296 127),Z6603,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u24 Z977 24),Z4798,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1817,(R (R Z5444 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u49 Z2551 49),(R Z6030 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3566,(R Z6768 u68 68),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z6841 u68 68),(R u65 Z20 65)⟩,⟨Z1023,(R Z4822 u90 90),Z1023,Z1023⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),Z5485,(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R Z2670 u36 36),(R Z6070 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u15 Z315 15),Z3816,Z7109,(R u15 Z315 15)⟩,⟨(R u24 Z1196 24),Z5062,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2131,Z5605,Z2131,Z2131⟩,⟨(R u122 Z3012 122),Z6216,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4276 u36 36) u100 100),Z7425,(R u79 Z551 79)⟩,⟨Z1425,Z5200,Z1425,Z1425⟩,⟨(R u76 Z2272 76),Z5748,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u122 Z3222 122),Z6476,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u15 Z768 15),Z4684,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5335 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5865,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,(R Z6644 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R Z6902 u70 70),(R u1 Z39 1)⟩,⟨(R u24 Z1077 24),Z4845,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2016,Z5505,Z2016,Z2016⟩,⟨(R Z2777 u38 38),(R (R Z6096 u70 70) u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z366,Z3875,(R Z7156 u118 118),Z366⟩,⟨Z1277,(R Z5104 u90 90),Z1277,Z1277⟩,⟨(R Z2159 u58 58),(R (R Z5653 u36 36) u100 100),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u127 Z3061 127),Z6252,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4368,(R Z7641 u118 118),(R u15 Z630 15)⟩,⟨Z1470,(R Z5231 u90 90),Z1470,Z1470⟩,⟨Z2327,(R (R Z5773 u36 36) u100 100),Z2327,Z2327⟩,⟨(R u127 Z3252 127),Z6536,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z912 u90 90),(R (R Z4758 u36 36) u100 100),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5397,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2509 49),(R Z5962 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3452,(R Z6684 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,(R (R Z6944 u70 70) u118 118),(R u1 Z104 1)⟩,⟨Z1095,(R (R Z4865 u36 36) u100 100),Z1095,Z1095⟩,⟨(R u102 Z2059 102),(R Z5536 u90 90),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2855,Z6139,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z440 65),Z3998,(R Z7235 u116 116),(R u65 Z440 65)⟩,⟨Z1305,Z5143,Z1305,Z1305⟩,⟨Z2180,Z5694,Z2180,Z2180⟩,⟨(R u122 Z3113 122),Z6304,(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨Z692,Z4512,Z7678,Z692⟩,⟨Z1507,(R (R Z5269 u36 36) u100 100),Z1507,Z1507⟩,⟨Z2361,Z5817,Z2361,Z2361⟩,⟨(R u63 Z3268 63),Z6572,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z964,Z4784,Z964,Z964⟩,⟨Z1785,(R Z5425 u90 90),Z1785,Z1785⟩,⟨(R u113 Z2534 113),(R Z6000 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3505,(R (R (R Z6729 u68 68) u70 70) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3762,(R Z6994 u70 70),(R u1 Z213 1)⟩,⟨(R Z1177 u88 88),Z4890,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2102,(R Z5566 u90 90),Z2102,Z2102⟩,⟨(R u49 Z2932 49),Z6172,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z486 76),Z4164,(R Z7304 u116 116),(R u76 Z486 76)⟩,⟨Z1389,Z5173,Z1389,Z1389⟩,⟨Z2230,Z5730,Z2230,Z2230⟩,⟨(R u127 Z3166 127),Z6412,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4580 u36 36) u100 100),(R (R Z7730 u116 116) u118 118),(R u15 Z741 15)⟩,⟨Z1536,Z5306,Z1536,Z1536⟩,⟨Z2386,Z5841,Z2386,Z2386⟩,⟨(R u127 Z3300 127),Z6615,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u24 Z981 24),Z4802,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z1892 u38 38),Z5452,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2594,(R Z6036 u70 70),Z2594,Z2594⟩,⟨Z3575,(R Z6773 u68 68),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R Z6858 u68 68),(R u65 Z24 65)⟩,⟨Z1052,(R (R Z4828 u36 36) u100 100),Z1052,Z1052⟩,⟨Z1980,Z5490,Z1980,Z1980⟩,⟨(R u49 Z2705 49),(R Z6076 u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3830,Z7114,(R u79 Z331 79)⟩,⟨(R u24 Z1200 24),Z5069,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2136,(R (R Z5613 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u122 (R Z3016 u90 90) 122),(R Z6223 u116 116),(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨(R u76 Z595 76),Z4304,(R Z7481 u118 118),(R u76 Z595 76)⟩,⟨Z1429,Z5204,Z1429,Z1429⟩,⟨(R u76 Z2284 76),(R (R Z5761 u36 36) u100 100),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u63 Z3237 63),(R Z6486 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4704,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u24 Z1617 24),(R (R Z5363 u36 36) u100 100),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2465,(R Z5878 u70 70),Z2465,Z2465⟩,⟨Z3375,Z6655,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3686,(R Z6911 u70 70),(R u1 Z43 1)⟩,⟨Z1081,(R (R Z4849 u36 36) u100 100),Z1081,Z1081⟩,⟨Z2025,(R (R (R Z5511 u36 36) u90 90) u100 100),Z2025,Z2025⟩,⟨(R u63 Z2814 63),Z6106,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z375,Z3879,Z7181,Z375⟩,⟨(R Z1285 u90 90),(R Z5114 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2167,Z5660,Z2167,Z2167⟩,⟨Z3071,Z6262,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),(R Z4408 u90 90),Z7647,(R u79 Z647 79)⟩,⟨Z1481,(R (R Z5237 u36 36) u100 100),Z1481,Z1481⟩,⟨Z2343,(R (R Z5777 u36 36) u100 100),Z2343,Z2343⟩,⟨(R u127 Z3256 127),Z6544,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z917,Z4765,Z917,Z917⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5403,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2518 49),(R Z5970 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3462,(R Z6695 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R Z6975 u70 70),(R u65 Z129 65)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),Z4877,(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨(R u102 Z2070 102),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u24 Z2872 24),Z6147,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z449 65),Z4032,(R Z7246 u118 118),(R u65 Z449 65)⟩,⟨(R Z1312 u58 58),(R (R Z5149 u36 36) u100 100),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2189,(R (R Z5709 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u63 Z3126 63),Z6316,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z704,Z4524,Z7688,Z704⟩,⟨Z1513,(R (R Z5274 u36 36) u100 100),Z1513,Z1513⟩,⟨(R Z2370 u38 38),Z5822,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3272 63),Z6584,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z969,Z4788,Z969,Z969⟩,⟨(R Z1789 u36 36),Z5432,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2538 113),(R Z6008 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3524,(R (R Z6745 u68 68) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3767,(R Z7004 u70 70),(R u65 Z238 65)⟩,⟨(R u24 Z1184 24),Z4894,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2108,(R Z5573 u90 90),Z2108,Z2108⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6188,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u76 Z498 76),Z4184,(R Z7350 u116 116),(R u76 Z498 76)⟩,⟨Z1394,Z5178,Z1394,Z1394⟩,⟨Z2240,Z5736,Z2240,Z2240⟩,⟨Z3191,Z6432,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z750 79),Z4628,(R Z7752 u118 118),(R u79 Z750 79)⟩,⟨Z1546,(R Z5313 u90 90),Z1546,Z1546⟩,⟨Z2390,Z5845,Z2390,Z2390⟩,⟨Z3319,(R Z6620 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z985,Z4809,Z985,Z985⟩,⟨(R u102 Z1899 102),Z5460,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2610 49),(R Z6042 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3587,(R (R Z6777 u68 68) u118 118),Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3596,(R Z6819 u68 68),(R u1 Z7 1)⟩,⟨Z990,(R Z4814 u90 90),Z990,Z990⟩,⟨(R u102 Z1951 102),(R (R Z5467 u36 36) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2636 113),(R Z6060 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3794,Z7047,(R Z271 u38 38)⟩,⟨(R u24 Z1189 24),Z4899,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2116,Z5587,Z2116,Z2116⟩,⟨(R u122 Z2992 122),Z6198,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4200 u90 90),Z7372,(R u15 Z529 15)⟩,⟨Z1401,Z5191,Z1401,Z1401⟩,⟨Z2248,Z5741,Z2248,Z2248⟩,⟨(R Z3203 u58 58),(R Z6443 u118 118),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z755 79),Z4660,(R Z7789 u118 118),(R u79 Z755 79)⟩,⟨(R Z1552 u90 90),Z5320,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2397,Z5851,Z2397,Z2397⟩,⟨Z3325,Z6632,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R (R Z6876 u68 68) u118 118),(R u65 Z30 65)⟩,⟨Z1069,Z4835,Z1069,Z1069⟩,⟨Z2002,Z5497,Z2002,Z2002⟩,⟨(R u113 Z2739 113),(R Z6087 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3861,Z7122,(R u79 Z343 79)⟩,⟨(R u24 Z1207 24),(R Z5088 u90 90),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2143,Z5633,Z2143,Z2143⟩,⟨(R u63 Z3037 63),Z6234,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4328,Z7590,(R (R u76 Z614 76) u80 80)⟩,⟨(R u76 Z1440 76),Z5209,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2301,(R (R Z5766 u36 36) u100 100),Z2301,Z2301⟩,⟨(R u63 Z3244 63),Z6512,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z864,Z4724,Z864,Z864⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5375 u36 36) u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2479,Z5918,Z2479,Z2479⟩,⟨Z3397,(R Z6664 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3694,(R Z6921 u70 70),(R u65 Z71 65)⟩,⟨(R u24 Z1088 24),Z4857,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2038,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2038,Z2038⟩,⟨(R u127 Z2840 127),Z6124,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u70 70) u80 80) u88 88),Z3885,(R Z7200 u118 118),(R (R (R (R Z405 u68 68) u70 70) u80 80) u88 88)⟩,⟨Z1291,Z5127,Z1291,Z1291⟩,⟨(R u122 Z2172 122),(R (R Z5670 u36 36) u100 100),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R Z3095 u58 58),Z6279,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4432 u36 36) u100 100),Z7662,(R u79 Z659 79)⟩,⟨Z1497,Z5255,Z1497,Z1497⟩,⟨Z2349,(R (R Z5782 u36 36) u100 100),Z2349,Z2349⟩,⟨(R u127 Z3261 127),(R Z6558 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z943,(R Z4770 u90 90),Z943,Z943⟩,⟨(R (R Z1735 u36 36) u38 38),Z5412,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2527 113),(R Z5988 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3489,(R (R Z6713 u68 68) u70 70),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3746,(R Z6982 u70 70),(R Z164 u36 36)⟩,⟨(R u24 Z1130 24),Z4883,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2084,(R (R (R Z5549 u36 36) u90 90) u100 100),Z2084,Z2084⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6156,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z465,Z4048,Z7260,Z465⟩,⟨Z1363,(R (R Z5155 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2203,(R (R Z5714 u36 36) u100 100),Z2203,Z2203⟩,⟨(R u63 Z3140 63),(R Z6340 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4552,Z7699,(R (R Z721 u70 70) u80 80)⟩,⟨Z1518,Z5293,Z1518,Z1518⟩,⟨(R u102 Z2379 102),Z5828,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3293 127),(R Z6594 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z974,Z4795,Z974,Z974⟩,⟨(R Z1813 u100 100),Z5440,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2545 49),(R (R Z6020 u68 68) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3547,(R (R Z6761 u68 68) u116 116),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R Z6834 u68 68),(R u1 Z12 1)⟩,⟨(R (R Z1020 u68 68) u116 116),(R Z4819 u90 90),(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨(R (R u102 Z1971 102) u118 118),(R (R Z5471 u36 36) u100 100),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z2665,(R Z6066 u70 70),Z2665,Z2665⟩⟩,⟨⟨(R u15 Z308 15),Z3810,Z7098,(R u15 Z308 15)⟩,⟨(R u24 Z1193 24),Z4903,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2125,Z5601,Z2125,Z2125⟩,⟨(R u122 Z3003 122),Z6207,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4260 u90 90),(R Z7390 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1409,Z5196,Z1409,Z1409⟩,⟨(R (R Z2266 u12 12) u36 36),Z5745,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u122 Z3215 122),Z6460,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u15 Z762 15),Z4678,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5326,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5857,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3351,Z6640,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R Z6889 u70 70),(R u1 Z36 1)⟩,⟨Z1074,(R (R Z4839 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2009,Z5502,Z2009,Z2009⟩,⟨(R Z2774 u38 38),(R (R Z6092 u70 70) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z353,Z3868,Z7137,Z353⟩,⟨Z1242,Z5095,Z1242,Z1242⟩,⟨Z2151,Z5639,Z2151,Z2151⟩,⟨(R u127 Z3051 127),Z6246,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z618,Z4356,Z7634,Z618⟩,⟨Z1466,(R Z5222 u90 90),Z1466,Z1466⟩,⟨Z2317,(R (R Z5770 u36 36) u100 100),Z2317,Z2317⟩,⟨(R u127 Z3249 127),(R Z6527 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z902,(R Z4754 u90 90),Z902,Z902⟩,⟨Z1659,(R (R Z5379 u36 36) u100 100),Z1659,Z1659⟩,⟨(R Z2503 u80 80),(R Z5958 u68 68),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3418,Z6676,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,(R Z6937 u70 70),(R u1 Z90 1)⟩,⟨(R u24 Z1092 24),(R (R Z4862 u36 36) u100 100),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5532 u36 36) u90 90) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2849 127),Z6132,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3980,Z7229,(R u1 Z426 1)⟩,⟨Z1299,Z5137,Z1299,Z1299⟩,⟨(R u122 Z2176 122),Z5689,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 Z3101 122),(R Z6286 u118 118),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z688,Z4472,(R Z7671 u118 118),Z688⟩,⟨Z1503,Z5265,Z1503,Z1503⟩,⟨Z2355,(R (R Z5786 u36 36) u100 100),Z2355,Z2355⟩,⟨(R u63 Z3265 63),(R Z6563 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z951,Z4779,Z951,Z951⟩,⟨(R Z1762 u100 100),(R (R (R Z5421 u36 36) u90 90) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2531 113),(R Z5994 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,(R (R Z6720 u68 68) u70 70),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z194,Z3759,(R (R Z6989 u70 70) u116 116),Z194⟩,⟨Z1168,Z4887,Z1168,Z1168⟩,⟨Z2090,(R Z5561 u90 90),Z2090,Z2090⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6163 u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R Z481 u12 12),Z4140,(R Z7284 u116 116),(R Z481 u12 12)⟩,⟨Z1369,Z5167,Z1369,Z1369⟩,⟨Z2217,Z5726,Z2217,Z2217⟩,⟨(R u127 Z3162 127),Z6404,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4572 u36 36) u100 100),(R Z7721 u118 118),(R u15 Z731 15)⟩,⟨Z1530,Z5300,Z1530,Z1530⟩,⟨(R u102 Z2383 102),Z5834,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3297 127),Z6604,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z978,(R Z4799 u90 90),Z978,Z978⟩,⟨Z1871,Z5447,Z1871,Z1871⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6031 u70 70),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3570,(R Z6769 u68 68),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R Z6843 u68 68),(R u65 Z21 65)⟩,⟨Z1046,(R Z4823 u90 90),Z1046,Z1046⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z5486,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R Z2671 u36 36),(R Z6071 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u15 Z318 15),Z3817,Z7110,(R u15 Z318 15)⟩,⟨(R u24 Z1197 24),(R (R Z5063 u36 36) u100 100),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2133,Z5606,Z2133,Z2133⟩,⟨(R u122 (R Z3013 u90 90) 122),Z6219,(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R u79 Z555 79),Z4298,Z7428,(R u79 Z555 79)⟩,⟨(R u76 Z1426 76),Z5201,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2275 76),Z5749,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3227 u118 118),Z6479,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4688,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5342 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5867,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3359,(R Z6646 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R Z6905 u70 70),(R u1 Z40 1)⟩,⟨(R u24 Z1078 24),Z4846,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2019,Z5506,Z2019,Z2019⟩,⟨(R Z2778 u38 38),Z6102,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u24 Z369 24),Z3876,(R Z7167 u116 116),(R u24 Z369 24)⟩,⟨Z1280,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1280,Z1280⟩,⟨Z2163,Z5656,Z2163,Z2163⟩,⟨(R u127 Z3062 127),Z6254,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4380 u90 90),Z7643,(R u15 Z634 15)⟩,⟨Z1471,(R Z5232 u90 90),Z1471,Z1471⟩,⟨Z2328,(R (R Z5774 u36 36) u100 100),Z2328,Z2328⟩,⟨(R u127 Z3253 127),Z6539,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z913,Z4761,Z913,Z913⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5399,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2510 49),(R Z5964 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3456,(R Z6690 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3725,(R Z6971 u70 70),(R u65 Z126 65)⟩,⟨Z1096,(R (R Z4866 u36 36) u100 100),Z1096,Z1096⟩,⟨(R u102 Z2060 102),(R Z5538 u90 90),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2859,Z6140,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z441 65),Z4000,(R Z7236 u118 118),(R u65 Z441 65)⟩,⟨Z1309,Z5144,Z1309,Z1309⟩,⟨(R u122 Z2181 122),Z5698,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R Z3122 u116 116),Z6310,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z694,(R (R Z4513 u36 36) u100 100),(R Z7679 u116 116),Z694⟩,⟨Z1510,(R (R Z5270 u36 36) u100 100),Z1510,Z1510⟩,⟨Z2364,Z5818,Z2364,Z2364⟩,⟨(R u63 Z3269 63),Z6575,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z965,(R Z4785 u90 90),Z965,Z965⟩,⟨(R Z1786 u36 36),(R Z5427 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2535 113),(R Z6002 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3506,(R Z6731 u68 68),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3763,(R Z6995 u70 70),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),Z4891,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2104,(R Z5567 u90 90),Z2104,Z2104⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6174,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u76 Z489 76),Z4168,Z7328,(R u76 Z489 76)⟩,⟨Z1390,Z5174,Z1390,Z1390⟩,⟨Z2236,Z5733,Z2236,Z2236⟩,⟨Z3175,Z6416,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4584 u36 36) u100 100),Z7734,(R u79 Z747 79)⟩,⟨Z1540,Z5308,Z1540,Z1540⟩,⟨Z2387,Z5842,Z2387,Z2387⟩,⟨Z3316,Z6616,Z3316,Z3316⟩⟩,⟨⟨(R u24 Z982 24),(R (R Z4803 u36 36) u100 100),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z1893 u38 38),Z5453,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2596 49),(R Z6038 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3578,(R Z6774 u68 68),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R (R Z6866 u68 68) u116 116),(R u65 Z25 65)⟩,⟨Z1053,Z4831,Z1053,Z1053⟩,⟨Z1981,Z5491,Z1981,Z1981⟩,⟨(R u49 Z2706 49),(R Z6079 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3854,(R Z7115 u116 116),(R u79 Z334 79)⟩,⟨(R u24 Z1201 24),Z5070,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2137,(R (R Z5614 u36 36) u100 100),Z2137,Z2137⟩,⟨(R u122 (R Z3017 u90 90) 122),(R Z6224 u116 116),(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩⟩,⟨⟨(R u76 Z601 76),Z4312,Z7567,(R u76 Z601 76)⟩,⟨(R u76 Z1430 76),Z5205,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2287 76),(R (R Z5762 u36 36) u100 100),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3238 63),(R Z6488 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4708,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u24 Z1620 24),Z5366,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2475,Z5883,Z2475,Z2475⟩,⟨Z3376,Z6656,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R Z6912 u70 70),(R u1 Z44 1)⟩,⟨Z1082,Z4853,Z1082,Z1082⟩,⟨Z2027,(R Z5514 u90 90),Z2027,Z2027⟩,⟨(R u63 Z2815 63),Z6107,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R (R (R Z400 u68 68) u70 70) u80 80) u88 88),Z3880,(R Z7185 u116 116),(R (R (R (R Z400 u68 68) u70 70) u80 80) u88 88)⟩,⟨(R Z1286 u90 90),Z5116,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u122 Z2168 122),Z5661,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3091,Z6264,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z648 79),(R Z4420 u90 90),Z7648,(R u79 Z648 79)⟩,⟨Z1482,Z5243,Z1482,Z1482⟩,⟨Z2344,(R (R Z5778 u36 36) u100 100),Z2344,Z2344⟩,⟨(R u127 Z3257 127),Z6548,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z922,Z4766,Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5404,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2521 49),(R Z5972 u68 68),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3463,(R Z6696 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R Z6976 u70 70),(R u65 Z130 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z4878,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨(R u102 Z2071 102),(R (R (R Z5544 u36 36) u90 90) u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u24 Z2875 24),Z6148,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z450 65),Z4034,Z7248,(R u65 Z450 65)⟩,⟨Z1341,(R (R Z5151 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2191,(R (R Z5710 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u63 Z3127 63),Z6324,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z707,Z4532,Z7690,Z707⟩,⟨Z1514,(R (R Z5275 u36 36) u100 100),Z1514,Z1514⟩,⟨(R Z2372 u38 38),Z5823,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3273 63),Z6587,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z970,(R (R Z4789 u36 36) u100 100),Z970,Z970⟩,⟨Z1791,(R (R Z5433 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2540 113),(R Z6012 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3525,(R Z6748 u68 68),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3769,(R Z7011 u70 70),(R u65 Z239 65)⟩,⟨(R u24 Z1185 24),Z4895,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2109,(R Z5577 u90 90),Z2109,Z2109⟩,⟨(R u113 Z2952 113),Z6192,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4188,(R Z7351 u118 118),(R u76 Z500 76)⟩,⟨Z1395,Z5179,Z1395,Z1395⟩,⟨Z2241,Z5737,Z2241,Z2241⟩,⟨Z3197,Z6436,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z751 79),Z4636,(R Z7760 u116 116),(R u79 Z751 79)⟩,⟨(R Z1547 u90 90),Z5314,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u102 Z2391 102),Z5846,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3320,(R Z6622 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z986,Z4810,Z986,Z986⟩,⟨(R u102 Z1905 102),Z5461,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2632 113),(R Z6044 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3589,(R Z6788 u68 68),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28498 ok28498)
