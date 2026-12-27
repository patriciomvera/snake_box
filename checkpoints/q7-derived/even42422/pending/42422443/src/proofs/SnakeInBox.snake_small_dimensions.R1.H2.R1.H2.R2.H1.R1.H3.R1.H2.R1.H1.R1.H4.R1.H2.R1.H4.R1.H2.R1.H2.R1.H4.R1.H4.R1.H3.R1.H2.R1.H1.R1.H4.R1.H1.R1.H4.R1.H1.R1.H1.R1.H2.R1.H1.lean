import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s29574 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178857) (lf 155653) (lf 155653)) (node (lf 1008894837687255184) (lf 1116978477548437532) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 6241787979) (lf 1004400584444756004) (lf 6241787979) (lf 6241787979)) (node (lf 140753663541480) (lf 1098979474081218616) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1138699) (lf 11544059948) (lf 1138699) (lf 1138699)) (node (lf 95119165653132) (lf 14630469716) (lf 95119165653132) (lf 95119165653132)) (node (lf 64327672045637) (lf 945863680263340100) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130793) (lf 909817290051633188) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161207443) (lf 1080987068958376032) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 8043744286519220420662) (lf 1499191) (lf 1499191)) (node (lf 123160135155868) (lf 891794099207192584) (lf 123160135155868) (lf 123160135155868)) (node (lf 1153058960071049438) (lf 9002902921859335503928) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 14698127515) (lf 9150666003643397701648) (lf 14698127515) (lf 14698127515)) (node (lf 35738221977645) (lf 9298239996915272777818) (lf 35738221977645) (lf 35738221977645)) (node (lf 6912794663) (lf 828739302619283468) (lf 6912794663) (lf 6912794663)) (node (lf 3522871) (lf 990902974870585418) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 9298275991627431346204) (lf 125906229502117) (lf 125906229502117)) (node (lf 6241689613) (lf 1099000915631702052) (lf 6241689613) (lf 6241689613)) (node (lf 9224480056519836713138) (lf 1098987170662613062) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 80999653353768227677749252) (lf 16644333688) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 167133283975184) (lf 138555109113976) (lf 167133283975184) (lf 167133283975184)) (node (lf 1761433) (lf 1098987168514957382) (lf 1761433) (lf 1761433)) (node (lf 16980599027) (lf 882796793678037030) (lf 16980599027) (lf 16980599027))) (node (node (lf 810733704834072708) (lf 702640711002193936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1107986675685277862) (lf 117653516222528) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12986944728738600452128) (lf 7231952413996934955016) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249018081) (lf 990899676335603772) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572230797) (lf 6715425574329711493144) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543137) (lf 1004413776705437704) (lf 4362543137) (lf 4362543137)) (node (lf 136905372803303) (lf 909804095912099852) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260741) (lf 1098999263142838352) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532266470469812234) (lf 12080283700) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092016033906830) (lf 1004411580500721714) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641205941) (lf 1098999265290518620) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731956875) (lf 1080971125167358006) (lf 9731956875) (lf 9731956875)) (node (lf 8929061901273753084066) (lf 8855446056262632734764) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003407855819) (lf 7248535632) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 9002839868166017318962) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1253401) (lf 8264916043329066860560) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 8043744299713359953998) (lf 101717107974297) (lf 101717107974297)) (node (lf 1876131) (lf 945830694042075144) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 1099005860212703292) (lf 3424537) (lf 3424537))) (node (node (lf 516123) (lf 8043744270026546003992) (lf 516123) (lf 516123)) (node (lf 1630279) (lf 909804096918732812) (lf 1630279) (lf 1630279)) (node (lf 1126030764498567338) (lf 90169886081060) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3178833))) (node (node (node (lf 13355901063) (lf 878301993096364056) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964941) (lf 12482936890) (lf 59926403964941) (lf 59926403964941)) (node (lf 63228026216531) (lf 122608700391484) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 828752498637864996) (lf 16577880247) (lf 16577880247))) (node (node (lf 5435957257) (lf 1135020368882270286) (lf 5435957257) (lf 5435957257)) (node (lf 101716973740197) (lf 8265069185507607035956) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725718605853) (lf 1099005860212703327) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 9003001997752602951730) (lf 1056863) (lf 1056863))) (node (node (lf 10805780629) (lf 927820693310537744) (lf 10805780629) (lf 10805780629)) (node (lf 138001260109995) (lf 1135026961187029076) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693637) (lf 738667308729532428) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 1098986069003206724) (lf 3326245) (lf 3326245))) (node (node (lf 2214830105) (lf 131951865233436) (lf 2214830105) (lf 2214830105)) (node (lf 1613961) (lf 122607895740472) (lf 1613961) (lf 1613961)) (node (lf 16040911055) (lf 93468421357610) (lf 16040911055) (lf 16040911055)) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 981870486714220572) (lf 417827) (lf 417827)) (node (lf 7315480645) (lf 1004410480049553444) (lf 7315480645) (lf 7315480645)) (node (lf 7852679219) (lf 127553281785916) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476770955) (lf 13087719478) (lf 11476770955) (lf 11476770955)) (node (lf 16040419471) (lf 16912449620) (lf 16040419471) (lf 16040419471)) (node (lf 12618104422856248672278) (lf 1044942872669577284) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956283577) (lf 945846087204864036) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7748434236364146507923) (lf 1135039060579942512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 1008908577555349562) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138553499295900) (lf 81372988145672) (lf 138553499295900) (lf 138553499295900)) (node (lf 8658067553) (lf 945857082321141816) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111115) (lf 8264843990133075312664) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311917) (lf 81372988039176) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638257831) (lf 909804095509331980) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 8117513259410799607882) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284114751620) (lf 11543248940) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124504285802479628) (lf 1004410480183771174) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 68727597867093) (lf 1044946174157324362) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86321394720901) (lf 878301994438541356) (lf 86321394720901) (lf 86321394720901)) (node (lf 92487031301390908245950482) (lf 9297969755648862617644) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16711950489) (lf 945866978798223434) (lf 16711950489) (lf 16711950489)) (node (lf 16846315739) (lf 1044926379995037734) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 100065222246416) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 1080981565829988416) (lf 1515577) (lf 1515577)) (node (lf 17248821469) (lf 882780298319200264) (lf 17248821469) (lf 17248821469)) (node (lf 3187075) (lf 1044943972181000252) (lf 3187075) (lf 3187075))) (node (node (lf 121506572181645) (lf 9150395792063801491480) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 74774039224328) (lf 614467) (lf 614467)) (node (lf 16712016101) (lf 909804097791148044) (lf 16712016101) (lf 16712016101)) (node (lf 3211591) (lf 990907373990936658) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 774708755769425936) (lf 1105927) (lf 1105927)) (node (lf 102815948431499) (lf 136351522422836) (lf 102815948431499) (lf 102815948431499)) (node (lf 62128917192783) (lf 122607895019576) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135043461982863540) (lf 765702100633337892) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1171595) (lf 963877535123947578) (lf 1171595) (lf 1171595)) (node (lf 1482805) (lf 9298276000423524368428) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029609626) (lf 1044950569250971730) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 1098976173398392882) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1261025489527685128) (lf 7600869285471334072336) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 101717040857240) (lf 9298122896727891165262) (lf 101717040857240) (lf 101717040857240)) (node (lf 1892515) (lf 1098953083654373384) (lf 1892515) (lf 1892515)) (node (lf 3440925) (lf 891820485607211076) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572614215221262) (lf 8855446045267516456984) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504384708614) (lf 1004418175020449804) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194605) (lf 990882087907852324) (lf 7584194605) (lf 7584194605)) (lf 3195219))) (node (node (node (lf 9739988966106397196292) (lf 963877532842246168) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4094009357) (lf 138550948364346) (lf 4094009357) (lf 4094009357)) (node (lf 102158438020456222074355730) (lf 122609640030268) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9150697582724241866934) (lf 90165322678308) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 720655664502898824) (lf 123158389325908) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702322573477) (lf 1080962874132299828) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389402717) (lf 666609719791681544) (lf 8389402717) (lf 8389402717)) (node (lf 974943) (lf 909828284765143096) (lf 974943) (lf 974943))) (node (node (lf 10805780617) (lf 927820693713305616) (lf 10805780617) (lf 10805780617)) (node (lf 137451504287898) (lf 8265123247394833252438) (lf 137451504287898) (lf 137451504287898)) (node (lf 6778560549) (lf 738667311950757900) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 9003002007648207601732) (lf 3309863) (lf 3309863))) (node (node (lf 2214797329) (lf 8855211860285916020764) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 122608835264582) (lf 1663051) (lf 1663051)) (node (lf 62129856946281) (lf 909824991196430386) (lf 62129856946281) (lf 62129856946281)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 8265105201110486532124) (lf 1466531) (lf 1466531)) (node (lf 7315480589) (lf 90166329475108) (lf 7315480589) (lf 7315480589)) (node (lf 16846332147) (lf 107762072289348) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 13826023502) (lf 11476885643) (lf 11476885643)) (node (lf 15973302414) (lf 131956025983066) (lf 15973302414) (lf 15973302414)) (node (lf 14430134423) (lf 1098986069003329604) (lf 14430134423) (lf 14430134423)) (node (lf 17249018089) (lf 1098968476817162276) (lf 17249018089) (lf 17249018089))) (node (node (lf 86321931657349) (lf 684626312492679184) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957911) (lf 8043744288718243676218) (lf 101717107957911) (lf 101717107957911)) (node (lf 778327) (lf 738665112927502344) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 1098979471933440056) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478020867438799962124) (lf 10201071640) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 68723570745373) (lf 1004393985495842824) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781927) (lf 7453367388276404027404) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 9003002010946742485066) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (node (lf 1324114368157466630) (lf 119858310889516) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 100949364644900102929465358) (lf 122606687453222) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676557187077582389300) (lf 120956211920976) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 6346382602072256233604) (lf 1080971125033140276) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 133602945179827) (lf 8265069181109560524844) (lf 133602945179827) (lf 133602945179827)) (node (lf 104575551798932480008470554) (lf 1044957722653294666) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846119099) (lf 93463857561642) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282175639) (lf 9664364560) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558553) (lf 1080987063388209216) (lf 35737953558553) (lf 35737953558553)) (node (lf 942181) (lf 74774038937608) (lf 942181) (lf 942181)) (node (lf 3383707) (lf 1044946171204288572) (lf 3383707) (lf 3383707))) (node (node (lf 990878240020267148) (lf 963853888912883736) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663171) (lf 122605479755788) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 1044912086343876620) (lf 7315742795) (lf 7315742795)) (node (lf 3375437) (lf 1099005860212736104) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4765048839) (lf 107212048072720) (lf 4765048839) (lf 4765048839)) (node (lf 8633913990596238000266) (lf 113261912113206) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6510223377) (lf 101161445752888) (lf 6510223377) (lf 6510223377)) (node (lf 2023543) (lf 801730897652367396) (lf 2023543) (lf 2023543))) (node (node (lf 1695887) (lf 131952334995520) (lf 1695887) (lf 1695887)) (node (lf 33538661834789) (lf 837768491032854580) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510321755) (lf 1044956066809110620) (lf 6510321755) (lf 6510321755)) (node (lf 1153060609606975708) (lf 9002902918560800620594) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1261038684137005064) (lf 819734301314039824) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 136351858475160) (lf 9298167932724164952142) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990819) (lf 882786900220870668) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 8117477227315245695044) (lf 3440927) (lf 3440927))) (node (node (lf 1826977) (lf 98966515908636) (lf 1826977) (lf 1826977)) (node (lf 15503909063) (lf 1044957718492545036) (lf 15503909063) (lf 15503909063)) (node (lf 7584211023) (lf 882796796362391590) (lf 7584211023) (lf 7584211023)) (lf 3391829))) (node (node (node (lf 1188963496839159812) (lf 13087506460) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 59927477723173) (lf 14630469696) (lf 59927477723173) (lf 59927477723173)) (node (lf 1089990970954113218) (lf 134155384815676) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710259515496) (lf 7453367401470543560740) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 87970662170760) (lf 1008923975214694486) (lf 87970662170760) (lf 87970662170760)) (node (lf 134702591025301) (lf 8265123228703135580212) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820701) (lf 7305541231908302716936) (lf 6241820701) (lf 6241820701)) (node (lf 2105583) (lf 1044936275599523896) (lf 2105583) (lf 2105583))) (node (node (lf 1269787) (lf 1008885487811330064) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 8855446079352376918102) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443547845) (lf 765688907835981836) (lf 16443547845) (lf 16443547845)) (node (lf 3162419) (lf 909835981749305414) (lf 3162419) (lf 3162419))) (node (node (lf 6509830161) (lf 9297969746852769595420) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 14966489168) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194641) (lf 1098976175546335282) (lf 7584194641) (lf 7584194641)) (lf 3473761)))) (node (node (node (node (lf 1204363) (lf 3309941) (lf 1204363) (lf 1204363)) (node (lf 10773348923200854310916) (lf 8265123215508996046876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7315628113) (lf 90167201751076) (lf 7315628113) (lf 7315628113)) (node (lf 16577880243) (lf 107762072518724) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140957195) (lf 15033720928) (lf 1140957195) (lf 1140957195)) (node (lf 7583834157) (lf 136354475212896) (lf 7583834157) (lf 7583834157)) (node (lf 1843415) (lf 122608834707526) (lf 1843415) (lf 1843415)) (node (lf 2056315) (lf 828753598149492774) (lf 2056315) (lf 2056315))) (node (node (lf 6641530511650192507012) (lf 9150269686876188377104) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 100617327796375) (lf 9298276008120105762874) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827031) (lf 801715505831755784) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 9003056044246666379320) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164998020038606860) (lf 131951596797976) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516155) (lf 882780300131205128) (lf 516155) (lf 516155)) (node (lf 66528037642343) (lf 882782500026875916) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522881) (lf 115455969345616) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 15503515783) (lf 138550008840236) (lf 15503515783) (lf 15503515783)) (node (lf 131405532717199) (lf 1004403883919212594) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905641320629) (lf 990907376675291218) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 774704907278172292) (lf 107214598209590) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 102816619585683) (lf 1116987273641623596) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139091) (lf 122609640030288) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558077) (lf 990885382684540970) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12282159239) (lf 136349106503696) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023605) (lf 1135039055815114816) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892581) (lf 8117450172732132589576) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 7248412732) (lf 3326217) (lf 3326217))) (node (node (lf 270351) (lf 8265069170114444247064) (lf 270351) (lf 270351)) (node (lf 5704818693) (lf 122604942229516) (lf 5704818693) (lf 5704818693)) (node (lf 16040943787) (lf 1044912086612508684) (lf 16040943787) (lf 16040943787)) (lf 3408207))) (node (node (node (lf 13355786375) (lf 1008913528579162128) (lf 13355786375) (lf 13355786375)) (node (lf 3020251149) (lf 131953610063926) (lf 3020251149) (lf 3020251149)) (node (lf 1728595) (lf 101162318291000) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 7231952429390097743908) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140957193) (lf 963883583041880142) (lf 1140957193) (lf 1140957193)) (node (lf 64325524332597) (lf 1008905279020466228) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718605909) (lf 1099000919389798492) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105000128732) (lf 990889780731052082) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10268893321) (lf 837748701165731856) (lf 10268893321) (lf 10268893321)) (node (lf 94902964506261946789871642) (lf 1080981565829988436) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7852597349) (lf 81373256581132) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 945863679390908484) (lf 3195173) (lf 3195173))) (node (node (lf 1237135) (lf 113260167282716) (lf 1237135) (lf 1237135)) (node (lf 13356277897) (lf 1099000914021089292) (lf 13356277897) (lf 13356277897)) (node (lf 16175194319) (lf 882798995385647146) (lf 16175194319) (lf 16175194319)) (lf 3424599))) (node (node (node (lf 84122371432581) (lf 107212853379100) (lf 84122371432581) (lf 84122371432581)) (node (lf 95119165653132) (lf 16912449600) (lf 95119165653132) (lf 95119165653132)) (node (lf 8929206034056095482002) (lf 1004413780731969604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710125199416) (lf 882795694166409252) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10403094675) (lf 1008926176385433690) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 837769590544482358) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709890977949) (lf 738671711876317192) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056415) (lf 882806687403638840) (lf 2056415) (lf 2056415))) (node (node (lf 6107389979) (lf 8265123208911926280208) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860085) (lf 9298276023513268551766) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 9002812825677532119052) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 1044943972181082182) (lf 3424565) (lf 3424565))) (node (node (lf 15100813469) (lf 9150422815860589019164) (lf 15100813469) (lf 15100813469)) (node (lf 1053955576127045770) (lf 9932996703) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140753663541480) (lf 101165002522680) (lf 140753663541480) (lf 140753663541480)) (lf 3162467))))) (node (node (node (node (node (lf 155655) (lf 3211625) (lf 155655) (lf 155655)) (node (lf 303139) (lf 1134992876326354972) (lf 303139) (lf 303139)) (node (lf 7315529803) (lf 1004403882979688484) (lf 7315529803) (lf 7315529803)) (node (lf 17181843688) (lf 107762072191036) (lf 17181843688) (lf 17181843688))) (node (node (lf 5033517067) (lf 11543273516) (lf 5033517067) (lf 5033517067)) (node (lf 11611177100) (lf 15033172052) (lf 11611177100) (lf 11611177100)) (node (lf 1531287651155091538) (lf 1004418178778546244) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16712130745) (lf 8117477209723059650596) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013756563) (lf 1117015865977405536) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 8265105215404137693238) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135030266232520860) (lf 81372987916296) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105473) (lf 909828285167910968) (lf 2105473) (lf 2105473))) (node (node (lf 12550627475) (lf 85772107743256) (lf 12550627475) (lf 12550627475)) (node (lf 35738221977629) (lf 9298240000213807661152) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040927463) (lf 828739304498331660) (lf 16040927463) (lf 16040927463)) (node (lf 3277113) (lf 1044946171204337738) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 98967589650476) (lf 125906229436549) (lf 125906229436549)) (node (lf 7315431437) (lf 1004400584578973734) (lf 7315431437) (lf 7315431437)) (node (lf 2007157) (lf 111060607172682) (lf 2007157) (lf 2007157))) (node (node (lf 86321394720907) (lf 16644595832) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 810742495222071340) (lf 1466419) (lf 1466419)) (node (lf 16711868569) (lf 1099000917913403462) (lf 16711868569) (lf 16711868569)) (node (lf 16980599019) (lf 909818389563260966) (lf 16980599019) (lf 16980599019))) (node (node (lf 810733705035423876) (lf 9297861653864642740240) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1107986675685277846) (lf 131948912214080) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12987084341976450695200) (lf 828737103596027912) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248952545) (lf 1044942872669356092) (lf 17248952545) (lf 17248952545))) (node (node (lf 88521223348365) (lf 810731500105793560) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 74773166686216) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175145191) (lf 7748542315054057996300) (lf 16175145191) (lf 16175145191)) (node (lf 3293509) (lf 127550597431376) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 12550774955) (lf 117659824472116) (lf 12550774955) (lf 12550774955)) (node (lf 6510223439) (lf 97862910869554) (lf 6510223439) (lf 6510223439)) (node (lf 139104664461493) (lf 127553281818728) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956871) (lf 1116999922186387510) (lf 9731956871) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 9298167914032467279916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956933029675210) (lf 14966161488) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 882803388063383602) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 31337759301641) (lf 8855211853688846254096) (lf 31337759301641) (lf 31337759301641)) (node (lf 136901614297269) (lf 8265105228598277226574) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925351) (lf 990866690986868744) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 134148204101692) (lf 3490073) (lf 3490073))) (node (node (lf 778267) (lf 8265105198911463276568) (lf 778267) (lf 778267)) (node (lf 12027736550504854511682) (lf 76971183169548) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584194667) (lf 882795696850763812) (lf 7584194667) (lf 7584194667)) (lf 3211601))) (node (node (node (lf 13356032135) (lf 107212584779800) (lf 13356032135) (lf 13356032135)) (node (lf 4094009381) (lf 123157785346106) (lf 4094009381) (lf 4094009381)) (node (lf 63227757748243) (lf 122608834625596) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577781975) (lf 9002839860469435924516) (lf 16577781975) (lf 16577781975))) (node (node (lf 82209907356971112272592904) (lf 117658683621460) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 101716973740181) (lf 8855364995867386429492) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510321749) (lf 1099005867393450088) (lf 6510321749) (lf 6510321749)) (node (lf 1007735) (lf 9003056040948131495986) (lf 1007735) (lf 1007735))) (node (node (lf 101715094446217) (lf 1080943082922835984) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001260044443) (lf 1080987063388209236) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693605) (lf 7305649320498383061004) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 945863681135755332) (lf 3162407) (lf 3162407))) (node (node (lf 2214830097) (lf 136349911810076) (lf 2214830097) (lf 2214830097)) (node (lf 15637979273) (lf 14966489148) (lf 15637979273) (lf 15637979273)) (node (lf 1958119) (lf 828760197903614002) (lf 1958119) (lf 1958119)) (lf 3440987)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 1008892084881096732) (lf 1351843) (lf 1351843)) (node (lf 5033730061) (lf 891802892548751396) (lf 5033730061) (lf 5033730061)) (node (lf 7986896947) (lf 9932996668) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624254603) (lf 13087752250) (lf 13624254603) (lf 13624254603)) (node (lf 16040386703) (lf 119861129461846) (lf 16040386703) (lf 16040386703)) (node (lf 12618104422856248573974) (lf 1044957722250641476) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114409) (lf 990882084149657636) (lf 16712114409) (lf 16712114409))) (node (node (lf 86321931657363) (lf 5756068777307456864272) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 1080966172667019322) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 1098959682066612232) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 990893079265935416) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 94568200896536) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311901) (lf 122605479723016) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 76971183144972) (lf 16040911047) (lf 16040911047)) (node (lf 3522875) (lf 9002956974950468698186) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682161262724) (lf 113261241024556) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535523139655) (lf 1004411579695415334) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867061) (lf 111060607402058) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 95117487743109) (lf 1008900885470511148) (lf 95117487743109) (lf 95117487743109)) (node (lf 92487031319405306755432466) (lf 8855274919476792344620) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2039961) (lf 990902975072010314) (lf 2039961) (lf 2039961)) (node (lf 16846315707) (lf 91266713518118) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838921751) (lf 102264245534736) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558581) (lf 1117010363385823296) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304993) (lf 74772159889416) (lf 15101304993) (lf 15101304993)) (node (lf 3219847) (lf 108858899480636) (lf 3219847) (lf 3219847))) (node (node (lf 720662262378037388) (lf 819738699360550936) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 680003) (lf 122604674187272) (lf 680003) (lf 680003)) (node (lf 16712081641) (lf 9002920912068589207564) (lf 16712081641) (lf 16712081641)) (node (lf 3227975) (lf 1098993765584830546) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543577607) (lf 89619861864464) (lf 1543577607) (lf 1543577607)) (node (lf 129205167038635) (lf 138550545711156) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750412305) (lf 1004410481391730744) (lf 53331750412305) (lf 53331750412305)) (node (lf 1117027414004498612) (lf 765702101975515172) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 13892706443) (lf 1008913531397734458) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286643) (lf 819754092523339828) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956382669815962) (lf 1044957723190165586) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792886373586534460) (lf 882803388868755506) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1261038684137005078) (lf 810727103401459728) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 136351858475188) (lf 8265123242996786741326) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990891) (lf 1044909887589253128) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 9002902928456405270596) (lf 3490077) (lf 3490077))) (node (node (lf 1319067) (lf 9150593950447406153752) (lf 1319067) (lf 1319067)) (node (lf 14430101703) (lf 990868890211549196) (lf 14430101703) (lf 14430101703)) (node (lf 8389500973) (lf 1044925283436396580) (lf 8389500973) (lf 8389500973)) (lf 3277139))) (node (node (node (lf 9739988966106397196292) (lf 1080971123154092056) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7315365933) (lf 13825065024) (lf 7315365933) (lf 7315365933)) (node (lf 133605361377491) (lf 122610311200828) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 1044925280483246116) (lf 2039929) (lf 2039929))) (node (node (lf 720655664502898824) (lf 131954482479188) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702322573461) (lf 8043744285419708792884) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321693) (lf 6051162634893771505672) (lf 6510321693) (lf 6510321693)) (node (lf 115457138689183988937637950) (lf 101160438956088) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12416458905) (lf 7896134284241535614992) (lf 12416458905) (lf 12416458905)) (node (lf 137451504222362) (lf 8855419057754612645974) (lf 137451504222362) (lf 137451504222362)) (node (lf 16443580645) (lf 747674507984289804) (lf 16443580645) (lf 16443580645)) (node (lf 3162411) (lf 1044942872938086468) (lf 3162411) (lf 3162411))) (node (node (lf 4362346521) (lf 6862999529118679597084) (lf 4362346521) (lf 4362346521)) (node (lf 6107553867) (lf 111060607295562) (lf 6107553867) (lf 6107553867)) (node (lf 7584211049) (lf 97866467639346) (lf 7584211049) (lf 7584211049)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 8855401011470265925660) (lf 1351717) (lf 1351717)) (node (lf 6241787973) (lf 122606553006116) (lf 6241787973) (lf 6241787973)) (node (lf 16443662547) (lf 945863683820109892) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624369291) (lf 1597524) (lf 13624369291) (lf 13624369291)) (node (lf 15973269646) (lf 136354072559706) (lf 15973269646) (lf 15973269646)) (node (lf 16577650887) (lf 1099000917779185732) (lf 16577650887) (lf 16577650887)) (node (lf 17249018041) (lf 990882085223497764) (lf 17249018041) (lf 17249018041))) (node (node (lf 99516339658901) (lf 7600743184681767469072) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669491) (lf 8265105217603160948794) (lf 135802102669491) (lf 135802102669491)) (node (lf 778319) (lf 765686708812726280) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 990893080339775544) (lf 8657969249) (lf 8657969249))) (node (node (lf 10478164982626875817996) (lf 113259898847256) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 95509714830349899919687724) (lf 1004400582565707784) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15503777959) (lf 882782498147827724) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 1098989367538319434) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 123156845821996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100949364644900102929432590) (lf 1099000915765919782) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434528969722038816768052) (lf 127553281785936) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 702640716170477700) (lf 878304194132918326) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816485367955) (lf 8855364991469339918380) (lf 102816485367955) (lf 102816485367955)) (node (lf 104576584825608357357961242) (lf 111057922941002) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 1044928579018129450) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429659287) (lf 117657408552976) (lf 14429659287) (lf 14429659287)) (node (lf 66524816023607) (lf 1117015860944044096) (lf 66524816023607) (lf 66524816023607)) (node (lf 876647) (lf 1098953083654209544) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 111057922768956) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489035404) (lf 1008889885857677336) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1728707) (lf 1004392886252634124) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 76973062357004) (lf 7315742763) (lf 7315742763)) (lf 3391821))) (node (node (node (lf 9597689991) (lf 963877532305375248) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 12214501430) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 122607895183416) (lf 7583965201) (lf 7583965201)) (node (lf 8121147479) (lf 801730898994544676) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 131954482479168) (lf 1187857) (lf 1187857)) (node (lf 64325524299827) (lf 8855274923874838855732) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725987057755) (lf 1044957723861254236) (lf 68725987057755) (lf 68725987057755)) (node (lf 140754468946164) (lf 909824986633027634) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 84122774184073) (lf 7896026197850478526480) (lf 84122774184073) (lf 84122774184073)) (node (lf 136351858458776) (lf 9150666037728258162766) (lf 136351858458776) (lf 136351858458776)) (node (lf 8929278100447367282850) (lf 81373256351756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 8560199085085080240196) (lf 3490079) (lf 3490079))) (node (node (lf 1269911) (lf 100066027552796) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 76973062479884) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960527) (lf 91269397872678) (lf 7449960527) (lf 7449960527)) (lf 3424597))) (node (node (node (lf 84122371432583) (lf 878301993364799516) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403915789) (lf 15033172032) (lf 59926403915789) (lf 59926403915789)) (node (lf 981902380672499858) (lf 891820484734795844) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710259515448) (lf 882795692287361060) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1204243) (lf 1008923977362178134) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 8855419039062914973748) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725718556701) (lf 630578719991365640) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105567) (lf 101162318004280) (lf 2105567) (lf 2105567))) (node (node (lf 3959660571) (lf 8043744265628499492880) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 9150593984532266614870) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443547813) (lf 765688909715030028) (lf 16443547813) (lf 16443547813)) (node (lf 3227955) (lf 7748542346939895201862) (lf 3227955) (lf 3227955))) (node (node (lf 6510092321) (lf 837755296893321244) (lf 6510092321) (lf 6510092321)) (node (lf 120410416439435) (lf 120956211945564) (lf 120410416439435) (lf 120410416439435)) (node (lf 8657969257) (lf 101165002358840) (lf 8657969257) (lf 8657969257)) (lf 3490145)))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 10773348927598900822020) (lf 9298140883638609985564) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6241787917) (lf 90167202013220) (lf 6241787917) (lf 6241787917)) (node (lf 16846315731) (lf 1098986071150985284) (lf 16846315731) (lf 16846315731))) (node (node (lf 1946296333) (lf 15033983072) (lf 1946296333) (lf 1946296333)) (node (lf 7583670289) (lf 138553498501216) (lf 7583670289) (lf 7583670289)) (node (lf 16711950551) (lf 1004418178912763974) (lf 16711950551) (lf 16711950551)) (node (lf 8389615707) (lf 91266713354278) (lf 8389615707) (lf 8389615707))) (node (node (lf 702645114753925252) (lf 85771570872336) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135801968418967) (lf 963883575726948416) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827023) (lf 801715507710803976) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 1098979471933669432) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478164998020239958028) (lf 136349643374616) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516151) (lf 1004410478170505224) (lf 516151) (lf 516151)) (node (lf 1621357445551800420) (lf 9002893890470824935436) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3547567) (lf 1098993765584617552) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298439) (lf 100067638165556) (lf 127005875298439) (lf 127005875298439)) (node (lf 1071978770998051014) (lf 122607492366386) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104664576181) (lf 1044950572203835474) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 774704907479523460) (lf 963877534855512118) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 133603213631667) (lf 1135001672419541036) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439131) (lf 120952655151184) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 93465736773674) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642887) (lf 138548129792016) (lf 14429642887) (lf 14429642887)) (node (lf 66524279119897) (lf 1135043453861691456) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925349) (lf 882780301003620360) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 134148203872316) (lf 3293453) (lf 3293453))) (node (node (lf 778273) (lf 8855364980474223640600) (lf 778273) (lf 778273)) (node (lf 11953940565910645915652) (lf 882782499154460684) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250187) (lf 1098955282677858316) (lf 16846250187) (lf 16846250187)) (lf 3440975))) (node (node (node (lf 11208351879) (lf 1080953530431176720) (lf 11208351879) (lf 11208351879)) (node (lf 7315234859) (lf 136351656640566) (lf 7315234859) (lf 7315234859)) (node (lf 50033618231379) (lf 122607895412792) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 7453313358275015016484) (lf 16712130791) (lf 16712130791))) (node (node (lf 44531361882121) (lf 981897981551394894) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864357) (lf 1080962874132135988) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398294557) (lf 127550597431359) (lf 51133398294557) (lf 51133398294557)) (node (lf 140754468896988) (lf 1044932977064804402) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 12416393367) (lf 8264979093723850162192) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665754) (lf 1117010363385823316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258181) (lf 1098959682335047692) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 990899676335702084) (lf 3227941) (lf 3227941))) (node (node (lf 1826967) (lf 10469670940) (lf 1826967) (lf 1826967)) (node (lf 1908935) (lf 122606553563172) (lf 1908935) (lf 1908935)) (node (lf 1974511) (lf 909820593149919274) (lf 1974511) (lf 1974511)) (lf 3473751))) (node (node (node (lf 9731907717) (lf 963877533110681628) (lf 9731907717) (lf 9731907717)) (node (lf 11611226276) (lf 123159127523406) (lf 11611226276) (lf 11611226276)) (node (lf 51132995625029) (lf 107757508788287) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554793) (lf 9002893903664964468772) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013707411) (lf 1080983770423492698) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 1080963973643763766) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053766813) (lf 828743704423890952) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 8117450199120411656248) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 8855446040869469945872) (lf 10537361555) (lf 10537361555)) (node (lf 33539064438813) (lf 8855446081551400173658) (lf 33539064438813) (lf 33539064438813)) (node (lf 7986815079) (lf 828739301277106188) (lf 7986815079) (lf 7986815079)) (node (lf 3359031) (lf 108858899562566) (lf 3359031) (lf 3359031))) (node (node (lf 10805780625) (lf 9297996768450533867548) (lf 10805780625) (lf 10805780625)) (node (lf 1053962173196812426) (lf 14966489196) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753663541480) (lf 945857086750343224) (lf 140753663541480) (lf 140753663541480)) (lf 3195235))))) (node (node (node (node (node (lf 286727) (lf 3228009) (lf 286727) (lf 286727)) (node (lf 319523) (lf 7896134290838605381660) (lf 319523) (lf 319523)) (node (lf 5436432397) (lf 122606552842276) (lf 5436432397) (lf 5436432397)) (node (lf 1990771) (lf 111060607123516) (lf 1990771) (lf 1990771))) (node (node (lf 9597722763) (lf 13087637548) (lf 9597722763) (lf 9597722763)) (node (lf 11476983951) (lf 16107044948) (lf 11476983951) (lf 11476983951)) (node (lf 1761367) (lf 990899676537126980) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 8560199067492894195748) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161240211) (lf 1135030264486920288) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796951) (lf 8265123229802647207990) (lf 31339772796951) (lf 31339772796951)) (node (lf 1135030266232520860) (lf 945837294735736840) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067577) (lf 8117477220718175928376) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111123) (lf 702645109048705048) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311925) (lf 9298276037806919712880) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577798375) (lf 9002839847275296391180) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 111057922818122) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 810742502000967812) (lf 100067101294636) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7315628045) (lf 1004403883113906214) (lf 7315628045) (lf 7315628045)) (node (lf 66528306159701) (lf 945866982354993226) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 95117487743115) (lf 16913031292) (lf 95117487743115) (lf 95117487743115)) (node (lf 32439284441139) (lf 810742496564248620) (lf 32439284441139) (lf 32439284441139)) (node (lf 2040033) (lf 111057050402890) (lf 2040033) (lf 2040033)) (node (lf 16980599003) (lf 909818391442309158) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 94567664025616) (lf 1237015) (lf 1237015)) (node (lf 1107986675685179542) (lf 981902372551442496) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 106390194929471084095471648) (lf 828737105475076104) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1157563659344281824) (lf 107759387836476) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 121506840682645) (lf 8264952076524132401176) (lf 121506840682645) (lf 121506840682645)) (node (lf 565315) (lf 122604673957896) (lf 565315) (lf 565315)) (node (lf 16712016103) (lf 8117477196528920117260) (lf 16712016103) (lf 16712016103)) (node (lf 3342661) (lf 1099005860212703312) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 878287698908119056) (lf 13221798021) (lf 13221798021)) (node (lf 11611234443) (lf 123157382692916) (lf 11611234443) (lf 11611234443)) (node (lf 7583965263) (lf 97863783407666) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982863588) (lf 1099005862360285288) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187983) (lf 1135014320695902262) (lf 1187983) (lf 1187983)) (node (lf 8929061900174174208146) (lf 9150666019036560490540) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8191345281055680184474) (lf 134148203995216) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419772) (lf 97861904072754) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31338296188937) (lf 6715425569931664982032) (lf 31338296188937) (lf 31338296188937)) (node (lf 136901614297241) (lf 8855401038958056620110) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990887) (lf 1044909887320621064) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 891820483728162884) (lf 3375389) (lf 3375389))) (node (node (lf 188431) (lf 9298122867041077215256) (lf 188431) (lf 188431)) (node (lf 12027664488512300269574) (lf 76972189941772) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8389533805) (lf 90169886244900) (lf 8389533805) (lf 8389533805)) (lf 3244369))) (node (node (node (lf 7305658333200028598407) (lf 927848735823216664) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3020201997) (lf 131953878499386) (lf 3020201997) (lf 3020201997)) (node (lf 102158438020456222141603906) (lf 122609103093820) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 882795691481989156) (lf 16577781943) (lf 16577781943))) (node (node (lf 79724190736521) (lf 117660831105108) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025331) (lf 981883680853753908) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725987057749) (lf 134148204101727) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007727) (lf 1098976173398786098) (lf 1007727) (lf 1007727))) (node (node (lf 10268876937) (lf 1116971880478670864) (lf 10268876937) (lf 10268876937)) (node (lf 102816283967642) (lf 1117015860944044116) (lf 102816283967642) (lf 102816283967642)) (node (lf 7852564549) (lf 738667310071709708) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 9002956971651933814852) (lf 3211559) (lf 3211559))) (node (node (lf 4362346525) (lf 138548935098396) (lf 4362346525) (lf 4362346525)) (node (lf 1908873) (lf 107762072412228) (lf 1908873) (lf 1908873)) (node (lf 1958095) (lf 97866467475506) (lf 1958095) (lf 1958095)) (lf 3473755)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 1134992876326518812) (lf 1368227) (lf 1368227)) (node (lf 7315628107) (lf 1004411579561197604) (lf 7315628107) (lf 7315628107)) (node (lf 7718199347) (lf 134150351650876) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 1335360) (lf 11476787339) (lf 11476787339)) (node (lf 11409866894) (lf 123159664394326) (lf 11409866894) (lf 11409866894)) (node (lf 14430134471) (lf 107759388057668) (lf 14430134471) (lf 14430134471)) (node (lf 136905641238713) (lf 1044925280483409956) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 99516071190675) (lf 83572547584016) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407757334) (lf 1116994970222854202) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794719) (lf 6789140484234552836104) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 1044936275599687736) (lf 8658034801) (lf 8658034801))) (node (node (lf 8043618171440365453450) (lf 98966247473176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810925) (lf 738665112055087112) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911015) (lf 1044912086343712780) (lf 16040911015) (lf 16040911015)) (node (lf 3277117) (lf 8560280153176907939914) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 11543412780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 61028331806791) (lf 1004413778718703654) (lf 61028331806791) (lf 61028331806791)) (node (lf 66528305913909) (lf 1098989369685868618) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 95118293082253) (lf 1008913530458210348) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816619602099) (lf 1080958476085624876) (lf 102816619602099) (lf 102816619602099)) (node (lf 136354475983000) (lf 1004423676739420234) (lf 136354475983000) (lf 136354475983000)) (node (lf 16846250203) (lf 828755793951522858) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893331) (lf 9664200720) (lf 10268893331) (lf 10268893331)) (node (lf 31339772813337) (lf 1135024762163740736) (lf 31339772813337) (lf 31339772813337)) (node (lf 1153045214564941984) (lf 990866690986704904) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3285391) (lf 111056043720764) (lf 3285391) (lf 3285391))) (node (node (lf 990879889489084564) (lf 8855256894083166552088) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1614019) (lf 1098953083654496264) (lf 1614019) (lf 1614019)) (node (lf 1117024664621465828) (lf 945832893065330700) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293511) (lf 1044956067077619804) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617319431) (lf 107212047908880) (lf 2617319431) (lf 2617319431)) (node (lf 12550758539) (lf 102266795671606) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434513) (lf 1004411580903374904) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135041812513980596) (lf 765702103854563364) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1171591) (lf 1080971125435793466) (lf 1171591) (lf 1171591)) (node (lf 31339638579237) (lf 8855256909476329340980) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810525) (lf 115455969452114) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 9002893911361545863218) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1261038683667218440) (lf 8264952072126085890064) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1116994424628740248) (lf 8855446074954330406990) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1925315) (lf 738671712144752652) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 909834882237677636) (lf 3522845) (lf 3522845))) (node (node (lf 1319063) (lf 9150666008041444212760) (lf 1319063) (lf 1319063)) (node (lf 15503843527) (lf 1004423672578670604) (lf 15503843527) (lf 15503843527)) (node (lf 110016824881924623630630956) (lf 90169886474276) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3293523))) (node (node (node (lf 1188959098322862084) (lf 1116999920173121560) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7315234829) (lf 688192) (lf 7315234829) (lf 7315234829)) (node (lf 120410953375891) (lf 7248535612) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440393785) (lf 90167201726500) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 79724123619464) (lf 138551552344148) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973625493) (lf 8265105214304626065460) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057693) (lf 6789032397843495747592) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 945857082320977976) (lf 2105595) (lf 2105595))) (node (node (lf 12416393353) (lf 9150512881256066826256) (lf 12416393353) (lf 12416393353)) (node (lf 1126002723126591642) (lf 9150566962934502342742) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15638241477) (lf 747674509326467084) (lf 15638241477) (lf 15638241477)) (node (lf 3326251) (lf 9003056050843736145988) (lf 3326251) (lf 3326251))) (node (node (lf 6509830169) (lf 810733699129049116) (lf 6509830169) (lf 6509830169)) (node (lf 7181295691) (lf 122609103700042) (lf 7181295691) (lf 7181295691)) (node (lf 62129722695761) (lf 1044932980017791026) (lf 62129722695761) (lf 62129722695761)) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 1138823) (lf 1138823)) (node (lf 10773132750418740527108) (lf 9150548916650155622428) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7315529797) (lf 1004418176631062564) (lf 7315529797) (lf 7315529797)) (node (lf 16443662515) (lf 990899680093896772) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 14362894422) (lf 13624500363) (lf 13624500363)) (node (lf 130853293572238) (lf 138553095848026) (lf 130853293572238) (lf 130853293572238)) (node (lf 14430036119) (lf 1004413780866187334) (lf 14430036119) (lf 14430036119)) (node (lf 16712016057) (lf 1044925280752042020) (lf 16712016057) (lf 16712016057))) (node (node (lf 99516071190661) (lf 8264825971336519286800) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107859607) (lf 9298167921729048674362) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 6789203534629336137736) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 9003002001051137835064) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478164998020239958042) (lf 10201235480) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 95509714830349899516968988) (lf 1004403881100640264) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9076870068535266164902) (lf 7748515293456293724172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473729) (lf 990907372917112912) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 12282290311) (lf 131952938975276) (lf 12282290311) (lf 12282290311)) (node (lf 131405532717255) (lf 1004411579963850794) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434676543674628493180980) (lf 9932996688) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 774698310208405636) (lf 107214598045750) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133603213615283) (lf 1008900880974118956) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825608357357895706) (lf 122609103372362) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 93465736609834) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 123154966773776) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 1135030259721961536) (lf 66524279136281) (lf 66524279136281)) (node (lf 942115) (lf 7453367386077380771848) (lf 942115) (lf 942115)) (node (lf 3211529) (lf 120952453726268) (lf 3211529) (lf 3211529))) (node (node (lf 270363) (lf 1080947480969347096) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 1004393985764278284) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 1098955282677628940) (lf 7181262891) (lf 7181262891)) (lf 3457357))) (node (node (node (lf 10134560903) (lf 981891930814890000) (lf 10134560903) (lf 10134560903)) (node (lf 3020251173) (lf 117659958689846) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192721) (lf 1004418177973239864) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147447) (lf 9002812838871671652388) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973581) (lf 136352529055808) (lf 1140973581) (lf 1140973581)) (node (lf 64324987412517) (lf 9297996781644673400884) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555816989) (lf 120953527591004) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975708) (lf 9002920932959310135346) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 101715094462613) (lf 9150404794865009737744) (lf 101715094462613) (lf 101715094462613)) (node (lf 33539064487979) (lf 981902372551442516) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 945837295004172300) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 909834884116725828) (lf 3522847) (lf 3522847))) (node (node (lf 1269903) (lf 102265050841116) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 122604942622732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 945847191145693222) (lf 16175194347) (lf 16175194347)) (lf 3359063))) (node (node (node (lf 9731907719) (lf 878304192388087836) (lf 9731907719) (lf 9731907719)) (node (lf 59927477723149) (lf 16107044928) (lf 59927477723149) (lf 59927477723149)) (node (lf 1089988771729391762) (lf 1004411581708681284) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13872496543863466164280) (lf 8117450188125295378468) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5570453523) (lf 1080981571400237142) (lf 5570453523) (lf 5570453523)) (node (lf 828761849185206420) (lf 8855446060660679245876) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8389369885) (lf 8559919828922833928200) (lf 8389369885) (lf 8389369885)) (node (lf 2056439) (lf 1098979471933276216) (lf 2056439) (lf 2056439))) (node (node (lf 6107144219) (lf 8265105194513416765456) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 9298167937122211463254) (lf 68723839311931) (lf 68723839311931)) (node (lf 15369543845) (lf 6789203536828359393292) (lf 15369543845) (lf 15369543845)) (node (lf 3277107) (lf 945864778902536262) (lf 3277107) (lf 3277107))) (node (node (lf 10805813401) (lf 8264979100320919928860) (lf 10805813401) (lf 10805813401)) (node (lf 1053962173398212802) (lf 122610311659612) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584161873) (lf 882806691967041592) (lf 7584161873) (lf 7584161873)) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 9298167905236374257692) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7315529741) (lf 122606553235492) (lf 7315529741) (lf 7315529741)) (node (lf 16846315699) (lf 108861583917126) (lf 16846315699) (lf 16846315699))) (node (node (lf 3020038157) (lf 16107462768) (lf 3020038157) (lf 3020038157)) (node (lf 7583834129) (lf 136355548954736) (lf 7583834129) (lf 7583834129)) (node (lf 15101255833) (lf 108858899685446) (lf 15101255833) (lf 15101255833)) (node (lf 8389615675) (lf 7453367402570055188518) (lf 8389615675) (lf 8389615675))) (node (node (lf 810733705035423890) (lf 6641530507245635469328) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 135801968320663) (lf 1008919572671742016) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 9002812823478508863496) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 909834881834975292) (lf 17249050849) (lf 17249050849))) (node (node (lf 86322065875085) (lf 138548666662936) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575929) (lf 891787499385962504) (lf 4362575929) (lf 4362575929)) (node (lf 1621361843598311524) (lf 891789697402585100) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3178821) (lf 1044956066809086032) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 102266661453876) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998050958) (lf 882803389875388466) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028069) (lf 1098993767732379730) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171471) (lf 981891933365026870) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 8855401020266358947884) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139083) (lf 122610311200848) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366077) (lf 828760191998033970) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429905047) (lf 6641602564839673528336) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023577) (lf 963883575726997582) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 909801896888844296) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 120953527566396) (lf 3457297) (lf 3457297))) (node (node (lf 221207) (lf 963853888913047576) (lf 221207) (lf 221207)) (node (lf 15369543813) (lf 1004410478438940684) (lf 15369543813) (lf 15369543813)) (node (lf 16846250155) (lf 801730903557947428) (lf 16846250155) (lf 16846250155)) (lf 3457359))) (node (node (node (lf 13355835527) (lf 1080971122617221136) (lf 13355835527) (lf 13355835527)) (node (lf 33538124898317) (lf 138550679928886) (lf 33538124898317) (lf 33538124898317)) (node (lf 63227757764691) (lf 1099000916973879352) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130743) (lf 828752496758816804) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 1008919579315667022) (lf 5435957261) (lf 5435957261)) (node (lf 64325524299813) (lf 1116991671687970868) (lf 64325524299813) (lf 64325524299813)) (node (lf 8389369947) (lf 127550597431391) (lf 8389369947) (lf 8389369947)) (node (lf 1056887) (lf 97863783284786) (lf 1056887) (lf 1056887))) (node (node (lf 88520954912905) (lf 9150422809263519252496) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550600218) (lf 1135024762163740756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258149) (lf 6272631652368769122316) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 1044942872669454404) (lf 3260709) (lf 3260709))) (node (node (lf 1826959) (lf 119857237147676) (lf 1826959) (lf 1826959)) (node (lf 1630345) (lf 122606687780902) (lf 1630345) (lf 1630345)) (node (lf 16040943823) (lf 93468421128234) (lf 16040943823) (lf 16040943823)) (lf 3490135))) (node (node (node (lf 10268844169) (lf 1080971123422527516) (lf 10268844169) (lf 10268844169)) (node (lf 95119165653132) (lf 131955220676686) (lf 95119165653132) (lf 95119165653132)) (node (lf 64327672045651) (lf 107758515519556) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130805) (lf 891802891542118436) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161191059) (lf 1135026965952036954) (lf 14161191059) (lf 14161191059)) (node (lf 1098977826827436180) (lf 1116992771199598646) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 139103322218653) (lf 81372987752456) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023647) (lf 882806689282687032) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 9150593946049359642640) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860077) (lf 9150593986731289870426) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274567) (lf 7231952416195958210572) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 1098987168514834502) (lf 3424567) (lf 3424567))) (node (node (lf 15100813465) (lf 1008892084880932892) (lf 15100813465) (lf 15100813465)) (node (lf 8634058124478159274122) (lf 134155385077876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175186152) (lf 1044936278552674360) (lf 16175186152) (lf 16175186152)) (lf 3309923))))) (node (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 352291) (lf 8265069172313467502620) (lf 352291) (lf 352291)) (node (lf 6241738821) (lf 882795693293994020) (lf 6241738821) (lf 6241738821)) (node (lf 7852679251) (lf 9932767292) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403029131) (lf 13087703092) (lf 10403029131) (lf 10403029131)) (node (lf 16040419495) (lf 16643981396) (lf 16040419495) (lf 16040419495)) (node (lf 12617996332616565440534) (lf 1004423676336767044) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249018101) (lf 909817291930681380) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161436819) (lf 1117024662070427760) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508531) (lf 963872580610555962) (lf 65424767508531) (lf 65424767508531)) (node (lf 138553297944732) (lf 1044916486538067976) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067569) (lf 909828287046959160) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 7895909108658213191704) (lf 12550627467) (lf 12550627467)) (node (lf 35738221912093) (lf 1004379691844468744) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638257863) (lf 882782497342455820) (lf 15638257863) (lf 15638257863)) (node (lf 3391803) (lf 1098989367538090058) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 1026919682631049378) (lf 102266124582956) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12249052440094292082700) (lf 122606687060006) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 68727329415253) (lf 990902978628780106) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 95118293049483) (lf 878300894926897196) (lf 95118293049483) (lf 95118293049483)) (node (lf 92487031319406406334308386) (lf 8855247897879028072492) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1843353) (lf 122609103142986) (lf 1843353) (lf 1843353)) (node (lf 16980598971) (lf 990883183661285414) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691192343) (lf 98965710602256) (lf 3691192343) (lf 3691192343)) (node (lf 1107986125593821334) (lf 1008923970718318656) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12987084341976450596896) (lf 9002839845076273135624) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3162371) (lf 108857020432444) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682637) (lf 8855247886883911794712) (lf 121506840682637) (lf 121506840682637)) (node (lf 581699) (lf 1044909887320743944) (lf 581699) (lf 581699)) (node (lf 16175145189) (lf 8560199054298754662412) (lf 16175145189) (lf 16175145189)) (node (lf 3162439) (lf 134148204101712) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7231862348606289805445) (lf 13087408144) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772000427) (lf 131953475846196) (lf 15772000427) (lf 15772000427)) (node (lf 5436465169) (lf 1099000916571226162) (lf 5436465169) (lf 5436465169)) (node (lf 9298276040563618513076) (lf 134150351650924) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13892722831) (lf 927848738104918074) (lf 13892722831) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 9298239971626505338924) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675162) (lf 134155384815696) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 945853783786094642) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330428900450345598984) (lf 810727102059282448) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136901614280857) (lf 9150548944137946316878) (lf 136901614280857) (lf 136901614280857)) (node (lf 1892547) (lf 74774039101448) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 8117459212916736180292) (lf 3391773) (lf 3391773))) (node (node (lf 778263) (lf 8265123213309972791320) (lf 778263) (lf 778263)) (node (lf 12027736546106338197510) (lf 122604942393356) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930605) (lf 945846091634065444) (lf 68727060930605) (lf 68727060930605)) (lf 3162451))) (node (node (node (lf 1122313) (lf 963859940656201752) (lf 1122313) (lf 1122313)) (node (lf 7315234853) (lf 136351925076026) (lf 7315234853) (lf 7315234853)) (node (lf 102157552558725185994768402) (lf 6375997500) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577650871) (lf 909817289648865316) (lf 16577650871) (lf 16577650871))) (node (node (lf 88520417976457) (lf 123156241842260) (lf 88520417976457) (lf 88520417976457)) (node (lf 99517816152213) (lf 1008905279020630068) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332555767837) (lf 134155384815724) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007711) (lf 882806686598266936) (lf 1007711) (lf 1007711))) (node (node (lf 12416393365) (lf 1134986279256588304) (lf 12416393365) (lf 12416393365)) (node (lf 137451504287914) (lf 1135030259721961556) (lf 137451504287914) (lf 137451504287914)) (node (lf 7852564517) (lf 8560027917512914272268) (lf 7852564517) (lf 7852564517)) (node (lf 3260711) (lf 990899677409542212) (lf 3260711) (lf 3260711))) (node (node (lf 6509830173) (lf 6641602571436743295004) (lf 6509830173) (lf 6509830173)) (node (lf 127556637982856) (lf 122608701046852) (lf 127556637982856) (lf 127556637982856)) (node (lf 1974385) (lf 882803393432158258) (lf 1974385) (lf 1974385)) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 8043744272225569259548) (lf 1400995) (lf 1400995)) (node (lf 6241738765) (lf 1004413778584485924) (lf 6241738765) (lf 6241738765)) (node (lf 16577896691) (lf 909834886801080388) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 1597504) (lf 13624270987) (lf 13624270987)) (node (lf 15973302438) (lf 131955757547606) (lf 15973302438) (lf 15973302438)) (node (lf 16577650899) (lf 122608700719172) (lf 16577650899) (lf 16577650899)) (node (lf 16712114361) (lf 90167201890340) (lf 16712114361) (lf 16712114361))) (node (node (lf 99516339626131) (lf 6641512492847125954576) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957927) (lf 1135009369000771642) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 738665111048454152) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 101162318168120) (lf 8658034785) (lf 8658034785))) (node (node (lf 1286173) (lf 100065759117336) (lf 1286173) (lf 1286173)) (node (lf 68723570810909) (lf 1004392885984198664) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781959) (lf 76973062193164) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 990902975944425546) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 117659287601196) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 1004418176765280294) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727329169461) (lf 115458653700176) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95118293049477) (lf 981883680853491747) (lf 95118293049477) (lf 95118293049477)) (node (lf 100617462112403) (lf 1135001672419377196) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398278219) (lf 1044946171204460618) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 828755797172748330) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893319) (lf 113259361976336) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136309) (lf 1080983764853276736) (lf 66524279136309) (lf 66524279136309)) (node (lf 843877) (lf 1044909887320457224) (lf 843877) (lf 843877)) (node (lf 3449251) (lf 990902974870536252) (lf 3449251) (lf 3449251))) (node (node (lf 990879889489084556) (lf 9150404799263056248856) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630403) (lf 81373256474636) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 990868890010124300) (lf 1925227) (lf 1925227)) (node (lf 3342663) (lf 1098999263142969436) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764803079) (lf 927848735286345744) (lf 4764803079) (lf 4764803079)) (node (lf 15772115115) (lf 12214337590) (lf 15772115115) (lf 15772115115)) (node (lf 7584096337) (lf 1004413779926663224) (lf 7584096337) (lf 7584096337)) (node (lf 1135043461982748852) (lf 6789203550022498926628) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 13892706439) (lf 1135014320964337722) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864371) (lf 9150404814656219037748) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555817045) (lf 122609640243282) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719069) (lf 891810588123512882) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330428900450345598984) (lf 8855247882485865283600) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1116994424628740248) (lf 9150593980134220103758) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1990851) (lf 81373256187916) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 7748542345840383574084) (lf 3359007) (lf 3359007))) (node (node (lf 1319055) (lf 94568469331996) (lf 1319055) (lf 1319055)) (node (lf 13893165191) (lf 1044912086343999500) (lf 13893165191) (lf 13893165191)) (node (lf 1957999) (lf 1098968478964940836) (lf 1957999) (lf 1957999)) (lf 3342675))) (node (node (node (lf 1188963496369373188) (lf 1135014318682636312) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 33538124849165) (lf 14362001472) (lf 33538124849165) (lf 33538124849165)) (node (lf 133605092909203) (lf 14966161468) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077753) (lf 1098968476816998436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 87970662170764) (lf 981902379597906006) (lf 87970662170764) (lf 87970662170764)) (node (lf 134702591025317) (lf 8855401024664405458996) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389369941) (lf 630578718649188360) (lf 8389369941) (lf 8389369941)) (node (lf 2105591) (lf 990893079265771576) (lf 2105591) (lf 2105591))) (node (node (lf 6789122479188201341064) (lf 963849490866536464) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738222026805) (lf 9298140915524447191126) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638241445) (lf 747674511205515276) (lf 15638241445) (lf 15638241445)) (node (lf 3244337) (lf 1098986069003436100) (lf 3244337) (lf 3244337))) (node (node (lf 4362346513) (lf 8855247889082935050268) (lf 4362346513) (lf 4362346513)) (node (lf 58829979639883) (lf 9932890192) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194665) (lf 97866467868722) (lf 7584194665) (lf 7584194665)) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 10773348927599370608674) (lf 9298122869240100470812) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5436383245) (lf 1004423674189283364) (lf 5436383245) (lf 5436383245)) (node (lf 16577880275) (lf 1044942875622441028) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 14631329882) (lf 1155085) (lf 1155085)) (node (lf 4362444817) (lf 131956428636256) (lf 4362444817) (lf 4362444817)) (node (lf 9076798001593970114710) (lf 108858027147334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 1098968476817391652) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 99516339626117) (lf 8855121781696298680336) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 9298239979323086733370) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 801715504489578504) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 1044936275868319800) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736280076) (lf 123155503644696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 532543) (lf 74773166522376) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 8117450174931155845132) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 1044950569250865232) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 15503646887) (lf 136350985551916) (lf 15503646887) (lf 15503646887)) (node (lf 113813078204559) (lf 1004423674591936554) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028083) (lf 134150351650896) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 774704907479523466) (lf 927848737836482614) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 133602810945683) (lf 1080958476085788716) (lf 133602810945683) (lf 133602810945683)) (node (lf 121510733439179) (lf 115455096930384) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084797) (lf 7453367404769078444074) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14429642899) (lf 131951059927056) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542169) (lf 1117024657037197376) (lf 35737953542169) (lf 35737953542169)) (node (lf 106994141370981130044981282) (lf 882780299124572168) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 127550328799292) (lf 3293449) (lf 3293449))) (node (node (lf 270359) (lf 1116976278525181976) (lf 270359) (lf 270359)) (node (lf 6778691653) (lf 1004403881369075724) (lf 6778691653) (lf 6778691653)) (node (lf 16040943819) (lf 990868891083964428) (lf 16040943819) (lf 16040943819)) (lf 3359055))) (node (node (node (lf 11208302727) (lf 1008895936393117712) (lf 11208302727) (lf 11208302727)) (node (lf 4094009387) (lf 123157516910646) (lf 4094009387) (lf 4094009387)) (node (lf 12396716473473078771728) (lf 1004423675531460664) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986667575) (lf 828752495416639524) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973577) (lf 113262784577614) (lf 1140973577) (lf 1140973577)) (node (lf 33538930286629) (lf 98961684168756) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241869909) (lf 122610311331932) (lf 6241869909) (lf 6241869909)) (node (lf 140754468946140) (lf 945853783786258482) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 10268893333) (lf 837748699823554576) (lf 10268893333) (lf 10268893333)) (node (lf 32439015923739) (lf 1008923970718318676) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315726437) (lf 990873291277959180) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 9002920942854914785348) (lf 3178789) (lf 3178789))) (node (node (lf 1826971) (lf 10469507100) (lf 1826971) (lf 1826971)) (node (lf 1630405) (lf 1098955282677751820) (lf 1630405) (lf 1630405)) (node (lf 16175194343) (lf 1098969578476568614) (lf 16175194343) (lf 16175194343)) (lf 3408215))) (node (node (node (lf 10268778631) (lf 927848736091652124) (lf 10268778631) (lf 10268778631)) (node (lf 95119232770189) (lf 16643981376) (lf 95119232770189) (lf 95119232770189)) (node (lf 1089990970752647314) (lf 909834883244310596) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259417144) (lf 8560172045895129923620) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10134659219) (lf 1135024766928781398) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319140) (lf 9298239976024551850036) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103322218715) (lf 630578721870413832) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056431) (lf 7453367412465659838520) (lf 2056431) (lf 2056431))) (node (node (lf 3959644179) (lf 8855401004873196158992) (lf 3959644179) (lf 3959644179)) (node (lf 33539064504349) (lf 9298239994716249522262) (lf 33539064504349) (lf 33539064504349)) (node (lf 1099005867796758692) (lf 801717704855011340) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3326259) (lf 990900775847329862) (lf 3326259) (lf 3326259))) (node (node (lf 10805813393) (lf 8855274910680699322396) (lf 10805813393) (lf 10805813393)) (node (lf 981897982089117834) (lf 127553281785951) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111225898279995991999184976) (lf 891813891221798968) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3539297)))) (node (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 9298239962830412316700) (lf 99517413499013) (lf 99517413499013)) (node (lf 7315628101) (lf 1098968476817285156) (lf 7315628101) (lf 7315628101)) (node (lf 16309182643) (lf 108861584146502) (lf 16309182643) (lf 16309182643))) (node (node (lf 3020136461) (lf 16107724912) (lf 3020136461) (lf 3020136461)) (node (lf 167130062749712) (lf 138554572243056) (lf 167130062749712) (lf 167130062749712)) (node (lf 2040023) (lf 122608834936902) (lf 2040023) (lf 2040023)) (node (lf 8255135803) (lf 882796791798988838) (lf 8255135803) (lf 8255135803))) (node (node (lf 810731505810817156) (lf 6862891436130552741904) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 828762948696850582) (lf 1080977167783411776) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12987084341976450695248) (lf 828737102253850632) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249018097) (lf 107757508788284) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572230805) (lf 8855211858086892765208) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362575905) (lf 1004411577682149384) (lf 4362575905) (lf 4362575905)) (node (lf 1621361844068098148) (lf 8560181039900245147660) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3195205) (lf 120953527566416) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 12080119860) (lf 1400875) (lf 1400875)) (node (lf 1071978770998018190) (lf 1004410480989077554) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104933028021) (lf 120956212052060) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5301739535) (lf 1008913531129298998) (lf 5301739535) (lf 5301739535)) (node (lf 6863008549520194945170) (lf 8265123224305089069100) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510733373595) (lf 127550328922192) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329235005) (lf 828760193340211250) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7896026202252887867526) (lf 7600833256674315042832) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11511308765289750364184) (lf 1008919572671791182) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1876163) (lf 909801898767892488) (lf 1876163) (lf 1876163)) (node (lf 3375385) (lf 127550597431356) (lf 3375385) (lf 3375385))) (node (node (lf 221199) (lf 1008889885857841176) (lf 221199) (lf 221199)) (node (lf 125357547602052) (lf 1004411577950584844) (lf 125357547602052) (lf 125357547602052)) (node (lf 15772246187) (lf 828752501322219556) (lf 15772246187) (lf 15772246187)) (lf 3539279))) (node (node (node (lf 11208417415) (lf 13087473688) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723179) (lf 12482773050) (lf 59927477723179) (lf 59927477723179)) (node (lf 63228026200147) (lf 107758515421244) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880279) (lf 8560118002699601379364) (lf 16577880279) (lf 16577880279))) (node (node (lf 2214731785) (lf 1080977173353726030) (lf 2214731785) (lf 2214731785)) (node (lf 11363716799950966136882) (lf 1135006070465888308) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6241869853) (lf 127558314983528) (lf 6241869853) (lf 6241869853)) (node (lf 1056879) (lf 1098976173398556722) (lf 1056879) (lf 1056879))) (node (node (lf 101715631349909) (lf 9297996761853464100880) (lf 101715631349909) (lf 101715631349909)) (node (lf 102816351084699) (lf 1008926169741606996) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852630117) (lf 6789140486433576091660) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 107759387934788) (lf 3309861) (lf 3309861))) (node (node (lf 999887088542466190) (lf 123155772080156) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1908933) (lf 122607493087282) (lf 1908933) (lf 1908933)) (node (lf 1958123) (lf 990885386442735658) (lf 1958123) (lf 1958123)) (lf 3359067))) (node (node (node (lf 684626317392527492) (lf 1135014318951071772) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611226252) (lf 136353267253326) (lf 11611226252) (lf 11611226252)) (node (lf 64327135158341) (lf 122608700489796) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554745) (lf 891802893421166628) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013723795) (lf 1080987066810892384) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296204436) (lf 1008906378532257846) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 138553499295962) (lf 882786899952435208) (lf 138553499295962) (lf 138553499295962)) (node (lf 1958111) (lf 891813886658396216) (lf 1958111) (lf 1958111))) (node (node (lf 12550643867) (lf 9298167898639304491024) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 9298167939321234718810) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 7453313345080875483148) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 945866977925791818) (lf 3506487) (lf 3506487))) (node (node (lf 15100813457) (lf 1080949679992602652) (lf 15100813457) (lf 15100813457)) (node (lf 5436432453) (lf 1004393987374891044) (lf 5436432453) (lf 5436432453)) (node (lf 17181843694) (lf 101165002752056) (lf 17181843694) (lf 17181843694)) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p29574 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x432e0218eb6a193052c863c7ef0e8320843a050c5847a163414850c3851a0334062807e8fbb1fd43ee477d90421df2860c5db0bf542fe12183649baf07ec078481982fe06aa319c6330f470eec3d188189ba337446eb50bd8b22162434b50bb8e020a2c0ef50b980c6164c1ea50b784221a9c35082c6a16b03340648022a167409484643bb874a0eea858c0130a7e02ea857c65d215b04c419150ab8a1a1c5c2914dd58e2e139c8469025214911d61d984749ba3375423f8dd0a15303147f450a7841600dc8368539017542960f2837302e60652851c70f0a22427c22d87df0fc220e441787eb0fae148c0db8488a143079c3fb81950e9b1e6c3a6509f82f21a7c22d84b2a13b01f484dc1fb02dd42663538366a0bf417c6e145278a1a149a84bc5d70baa154a84ac131063d424e0f384e70a1a1c3c29190918ce2423e3f7881f9042207a846c50d03ce139c291508ba1162644199898ea1170cf419a8a4ea113217c19e888e965f2c8c594845b165d421e2c485aca09715d482544758c3e11d252dca5b133542160be80a70355420e38d86d288eb041c23a5081876216fc2a9507f8396074c0b7507d806e015c03f476d8f1e1db252dca770662296a83dc1d103b605ba83cc045077d41de07e8476a0eb41a48365073802e01fa838c5190a2a12b2837c2c7004609340c3836aa0db015c11e506b8a2e146423850698b221634380506784860d9a154c209055141960fa816ea0c70ecc07e8474a0c31a9c1b4505f9b8e11ec6e4500d8e36403282ec3b308e9201e40387378fd21cda7a5cf4b1eae10ac7b0505b8d4e0daa82cc5bf012a094282bc7050c561b1a82ac1f7015a03ba56ec55b0b392b3e1478acb8bc6177c2a949a993522b2c6cb84091b6d2b2e4d48acb080e3662565c40d135336a46d2841f1b21268e20d8417080a3d424d0c9ab1342268c565833d159d268e198833515b926864d589a913420ccc4d1505380820462828c40f08163d9a041c207010609023d1c7e90f45413e2ba80450455413601e8224a097011405d50498a8615143594fcb8b263f2a823c0c501dd411638583a2a087143438984550a491b6e05680a70db6016c011503b84160bcc81d5041a0461c64380503f875e146c28c83d4845307fc1144771904e1dc281ec20b05da40ee020822a9cf7031c07547bb8f76159c2b18f6e8f7739e42af8e7a8e631cc47af85651f4d1cc62af85611ec11cbe28687d50fb21cc439787eb0f7614940dc8432a073041c23c430b87360c2a81bc7350f3d40d62b780baa0670ebc02e80d107a940c60118fcf057a0c8a817c56f205b09dc815c03d017540a604583f6a04f14647e8802302f6077a812c7ed0e8f20bc3a350238d461a842a94229818a03c205dc20b045102de05b800d0175408604583f89f9708347e5501ba0423d7c80d8f4ca043408420584091b6540867c284231b41006e2dd83f907ea006c35485529a7b34dc6a384091a79407e35284fb0dad40760ba84b4a03710442048d92887b146c068843ca033022c1fd501789f61b6280ad0151ebe10846d95015883e10946c950139b5e3e7c2118f5a81db031407650118f2e1fce3fa87f2a01f00ec7ee8022a01b1754380500b8c3e041c16141b38c1e154c32d864a836306c40e581b2a013157410d50078432401603690038eb21cd64148734a003176c2ff4fff828201ba7fec6a70e0102c6058819d0346077a406c81b10193fee16e86bd0c691cb639688170c693fe6333813d06453fde0ae815303bd3fd62a7853d077d3fce33d86850e013fc60948653029e19dc7f7c7430fea208a7f6c5d90bfd3fae0e781cd05261bec1924fe98bb60a4a7f3c6a5098d048e2b78226823b048c007811c9fcb02240584fe38d021a443804fe187623f82301c589062a017c11e45fd8bfa1bc43014fe18b7e02541fc4fdf8d5e0d9a299c5330b353f7607c80f703bd3f6610582ed04491d8e7ec8762887b179421e4fb78a36179422046db833a068c05381df01ee3eda36cc6d90dda1b6a7dbc20d0166008c0ce81a31f6d3f1610882eb1f893f6e28d843c8f5b04b40ef47a78fd21eb2394c7290f4d3f6641388008f6b204c3da4eb7875a3f623b5c8270ed5200e2d985b11d6d1f2e39687ca8e571cac40147758e5a1dd23d4c72b0f511d9641487649fb315c41df4fd7904e1d8a116c20b04593f5607e81209fa71fc439ec8130e793f4609b813b00453f3e09c8135004504b6097812d00453f363528181098d3f2e031823c95fb1e1441c882a936f0b8c07d82c28c9f091414846498c9e14f432449af935e0ce41958a5a935f29dc1978a4e935726bc4db833b065e26aa4dbc9af15fa0cb44db49af86720cac19b89ae9ae7099c13282551ae53f262fa85f11e2d3f1e20f8d429f8b03ec30a82c29f8707340e981ae9f8305f40c083fa9cdf39bc78384231ded39be208840b1df9395e72b8e6f1d7e0b4c7884e6f85b20b2c76f4e579d8a3bac1678f3a9ca3073c0ea81ae8433080c10c4e4f9c9e395c7288e6f059a3b22727ce4f05b20b2c16b8e549f7f1bb47dec17f06d1394616782db1ca1395e72b8e4f9f7a0b4c16e8e4e9f7b398c1688ec09caf395c75e82d51de93eee2f885f51e7d3ee6379805b1f6f017c0ef4fb5807e0efa6a6c03b024133a6674802700523532674ccf9005a33a27d9c1f30745) (ReplayFast.packedGroup 6 0x35406c874f0e82051a8d4c7490e8a1d0439380d7028d46562f29194a34f07840ca51a58d361b2288cd119033546268c48194a34713940f6919ea33704ac8cd51a181f60afa8cfd0d1233b4354363519b8a220e6432b82a5061620ee3c0883aa1af1c2486b5199a16a0a4a8cbc3b3076213128cac0d10525464e0bf81aca323195c18547bf802e04623a8c7510f7d463e0c281dea31b1bb437884c903aa3f6a8c5c74d032d46263a58788a22f05cc34e9117032d461e0b3811ca1b7034486d514583f245128c2c1670959460e0b180352303422403f517f83aa03c2863c1e7218e42328bec18109f206ba8bdc0c101dd45e60c58368a2ef14ec2a5864aa2eb1c8c8005173893211c28b8c7e10fd945be3a58796a2db15cc3255135a26a0eea8b5c71b200145a6020822aa2cf1bdc88d51658faa1fac293505b8486416a813c0a9204d451e0b99146a2c705ec0be8022a28f0dfc8a347b98fc21ee28b0c17f20b5431e8638150a2bf1bbc37a86d6a2bb197c380515b8d560da430cc6190e0145662ce91578e561d628a4c17f22911abe357836aa2ab1a9427b86d6a2a71d5c10e51518486446c0ea905aa29f05cc1b98196a2470dfc891514d89da1c24292514b84861bb4378836b03aa446a8a4c24322361bdc1b551478d3a0d728a2c7230a59450e0f987170a4d4506364913f902e1e4289ec1110216008a885c71d221544ee05e81bf21f944e629390c7029d44de14682930bbe094289ac7610f4944ce0ec816ea2631a7c1f584b4a25f091c2e0512d874643940a7512b9f9e0c92894c6b10995449e05580a50045449628484c8a24705cc27681e70fda1d1c04d8196a1df17448775121807602ca88fc0c301e14476062911b84860a4288cc7490e82052a88bc6c90e9b1d3441a511583fe031c0785113818a4152888c1310649443e03e8dd6a21b0f342a950d7a1ae1492885c1f909fa14b2884c1810991441e0df91058ba210c2881c1d501d5440634d84b4a1ff0f2c7db50fd86ba08fc14850fb8f2e1fcc29350f9818a0a4287bc037045543d68128196a1e7031486e50f1a0221492877c0bf086143b604580b8a1d7065c8128524a1d307fc29650e7806e428a872c7430f2d438e0ab81dea1c305d434d90df88b612ca86ec5db0521436e2f282908f971f2c3d050d98d3612ca86bc6c921ab205c3f6476d8eda1d52862c041214715bc115509f8ff61faa844c05300aa077a83ac1c90ffd41be2ec843ea0a3005403f46338aca18ca822c5d90bf1407601b8224a02b1c2427690d0a027178c2d6500d8bb60a3a3c5c78b0fed4026083861f05893fee005801702413ece04b80ec94b7084483746db80761b6a058c03b0161210e10690c49083194c851483f841a41d241ec029200d20e610690b48a471c3c291482f8ace3fea416d015202520a6287909e904f104482848218d46403240dd08911450efe1d883be9027422c52d47f5872e41123f4c50f20391f9e101900880370ec400d421584060852120c20704811496286852487870e9c1e143c9874e0f22186c39b061908ce102823284630814118430987360c2210dc2030435085e1018216843b080c10e42ab84120aaa153c209054d1e6e1cb8fb287470e5c1d143c5874e0f121e3c3a7078d11961d5846488d30eac23444678756119a258c50f096112d628784b48863144c21847518f361d423ccc79b0f311e2e3cd878a8f031e6c3c041c98fea07223a5c7f50e951e3e3fa87e68e871fd43a147618f1e1d8239cc78f0e711dde3c787768e771fa439d47cd8fd21f32408c81310211ef640987bc8fa720843e9477990421de23ecc8210fb1205e417882c8fc320bc3f047d1905e1f423d9c82f0f651e1e41787868ff720e43fd472790721c9a3efc8390fbd1f5641c87d48f6f20e43db478590721e123bdc8390ef5203e40788168f1b203c3c64783901e1e0a3e2c81b0f891dbe40d876e8f8720a43e147f9904e1fe2004c82700111f1e41387c68dd720fc375483b90861baa41bc83b0dd51ffe42086ea8ffb20f437547fb906e1baa29bc7fb0a6d1fe63fc85368eab1ffc29b47538ffa14da0e4c75303911d463aa81c88e9f1d440e447278e9e0722004c7270011434e02190cc86b30e641ac435b87320d6a1aec39906b912ce28784b28913144424444878a22121a245c511091510ce2898432a1a31434291451f8a1a147a290c50d0a4142ae0f990aa9fcf145c7f3506d841a41b27dac3ad1f6941e61d69078a103083c8405077876641da826c20b2099410e0f89042810716d40415029876240a281cc61f207140661d890188247082c0915021876240827fac03f1fe93f3627d8fcc9fb301047ec422b841608aa112c20b0449089e10582268883146c22050cf87623ed2261c517098543361d683be87fb0ec41fe43f787620fda1fac3b107e926de10889b68877146c21d443f8a3610fa238c3b308e108f6106823c84a3083c12842bf84220afa161c211058511e61d9847888e70ecc23944978a32125a163c211058d0b0610882c0858b084416243d5875e0f521fcc3b107f10fee1d883fa88ef0ecc23b44cb8a2e132a263c517098d131628b84c48993145c2644fc187623f02296c5150a5942e61d790b8a15f0d14857506b876641aa82cc20f20b140ee2b9903aa09f082c827500b8422402a301c20d0c05)) (q (ReplayFast.packedGroup 6 0x2e1666b8cd918ae17bc3378b84895f32d42578cce97eb2fd45fd840f1762145c28d9029081a2fb2207c40f25334a8437f81dd0521481600c8120990f146428d857f0afa30c239dc01902310286026883c8103103c04092990142335c2108c8e8143108c2128c8681031e8495e875b101a1d7c39d8265005a157428a85170a360fdc28084ff07ea02040c786b50b5e028406e92051985103e20792a7258232d437c86f325461b4c94492b8a5831e842ae92bd0eb21cac2f78411185a166a95fc0fb02314af6016855d04ca086283cc57520f14a9e9538cb5080a330a155c0f505554a9e9538411181e010495d842318f14aee2ba90cca56715fc95952b98816323a95ac55d043130c664f90b918614abe2bf857d17ff2ffc85c8c0ca54f4a9c2074bdd8a32146c2bf857d17ba42e45f4440fa55e103c95a52b782ce41c295ac41b194d30b628c851b0afe15f461690b919291d463a88430a56701341184ca385ce0bb461c4c298a32146c2bf857d185242e463a4c338a32146c61990b9194511e628c851708f14ac607d82c4a55f32b42088cd6a55b185407d82eb05894aae1878fc4a4c315a493052a98a2e146c8145289a40e14540e881d70a2e432c94443c780a216041e347a38aca1e8a94ec47320d6005c2a2903ea42b0bb41a94cdf83da1c3c868908f0ced32c607d8041023d322e86490d08f434a746588cdf0f4210246454cd38a760942665c059207d1e8637c86f30a2a145c3d08cd31995338e37c86f30a2a145c669c6d309fd332e90a8ccb0f42338c66f929d19621be4379851719a61b4423e84af0d762d8290ac5170a3211cc8358bd18a7a48523d0d29d1962337c208920717a11cb639687a0a54f025c952c51503a2075c28b9288a53b145c28d929d20522f42951c5150a2e13fa950c5170a3602542df83fca53f1854162529d99be108c94c8c8aa537481c36952998a2e146c1fb83f5001a14ec8665297889e26ea36fc6df0a492efe28c8517177d4a56021811ea52703ec08f52918c2a1932947c04124694a3637c86f321961b4a038d21100e111e607e8478a517146428b9286a0a703ec829528983561402943c0fd08e52efe1d99038976b2efc85c8bb4a50b28342698a08a5071ac40c5836aa4ff143427286290a46423c3394ffd8e363ff2881c1cb2205341e02882309a0300e40218d0b008a00e40218cf90ace00941eb83df1a02340c6838cfd05ba09bc93f821ca5031a94261527f8eb21cac920527d8a8a08f293dc5bf07f549e62ab924322ae086293bc16b02b6077a93ac4ff03021422939c4ff0a1249c60c084ca8b87170c2cd526f8afa013c1e3526d861e08f2935c57d0b3949a618782c2a4cf1bd437792658c861b4a931c093012a0daa8e2c66723894986018821c849309240c38364a4a703d416882ab24a608728d5c2eb2355497e01d8121003202e292ec4b720ed496e38892598746495e4128672a4ab006405a52538ee21d5a003c007055549463478648904b1e64412475585561ddc3aa524f8f4618d2926c53b0a961912925cfd70461492600a80b4a48f003c00c80b2a3c301348f05245873a29d2921c57d0bda166a920c57d247f17d42cd523d8afa166a91dc61320b948e606980b2a46f00c489a82188edb00c491247538f4e1d4a041c5b50eda020a91ac57305e608b23edc7bd0fb548ce07d82c6a46304a48e0922f9fde052a916c4b708e147ce8f98a3a95bb00c456e821aa457013c03752298c26418a913c00b002e047a56ec7590e562b72912d1350435488e2e187f8a437486c3f3522184f602d290fc72b0b3548761338218a43715f43ac872b243317bc2cd5217a2ae166a90ac00f2199484e3ab821aa2b315748ac87e6a423400c10c47cd8f9a1d7a907c015016548362b690d2878715f41e1520b896e4062904c5ef14e9481e2b88fb48eff1dfc3a1814aa40b17bc2e652038c261912900c1070c3e0b1a8ffc56d1f69353640685cc95ab0dcc56a49f18ad6192a4f6c1a91a9927ae4f689eb06ea27c28fec57d009e0f2256ec57d15b947ee2469062a3f303f408f51f7807243328fac61320ed47ce4c68331147d47c601b91ef8ae608aa8f6c3850fe947ae1cc869d0ff547a6107820d051d11be2378496a3cf116c1f584d71f11186630e86188d931a74364464f804642d432751e58e4643a2886c3f12219478e37786fb0bf5122e32981290915478603790030435477e0c586b1098d467e384919ea3bb0304061802280f301e40398022a3b705cc34e835aa3b3199419351d789a20fac2218f809f731bc47dc8292a3ab13b40cb51d38252194c244511789ea445a8e8c7610ea9473e2b483baa22f0dfc88b47818a4e471c3c087f6a39b3f3c01182af0645472e1598368a01f0224107900ea393022405c50f5a1ea43428e3c335024e195418651c5827a125a8e1c69b21ad47063298672a37f05ec0d551bd9352209c7a884231f1d0416082810103bd46ee27484eb09a2286a8dcc4e909d6138c506513983da44e28dbc1eb070a1c2c19b83a292fb46dc4be844312d946de2288447169d46d60bf81dea36713e429651b182fe0daa8d7c5e501a210fa8c8c12b2321468616491a11c9d1e1e3c38790a35b05fc8304955865625528d5c6150c9546a60bf905a8e9f090c1b54147819a08d414940d582e60e640f191a90322) (ReplayFast.packedGroup 6 0x136c71c4c2b8b7e025427d83fa985317742a94c238da6190c31d8acb0e0217042a985910529307630a8644982f024c25f83fa981b02241284bff8a2e463a5fac1ff01dd2f76156836903a60c7a5e8c17103aa43f20cbc175032d2ed641491710a41065e0f38196972707948a74b9197a211ca577c609055126de38781ed22ca474a002c005136e2bbc6474b858c2a191a577c005136e31fc00289b70a2e146c2cb840f177a100c8148c78936f165c5fa48afa50a282a2d7c40f176500162cb81af0b5e0014040855b0b2e103c5d98bb917aa00c416b921a8b5f00142cb85af0f3f103c5db45af8b2e0f22297c7d51039001604080050ab6165c0d784af2516333c60a803118d2486a002c0810b2e001461384af19b2307462d852f05ae31ba297c55b0a2a14642cb84af183a00c410d8add0ebe19ac39b84ad028205949158baa88bf15cc297445d807a08aa002c597000a0f2666c84ae800b165c0d780810b2e0014257855b08ba1db422f841f0791117e2ad85af0775117622f841f08b916be3cf872b2486304a22fc55b00620eec3d2876124390016040859708f612bc1e4800508ba315c164803b03520fbc651445d859200ec6018c170352301409082cb01f630021e4c5150a2e00ac0188b8f182e059457b81a90a0618fc08e400588f6156c1d3833f0a2e16bc4db872908ba1fe4002820304120f24600845b05d622ba22ec55b067e146428b845d08be18341e48aeb009e0bac5c98c0115ee19ac56e49b78a2a145c3ab821b185a305a2d7c55b0b5e16c45c2921b181d16d6227844514f5167e3d3875e88c31bcc28a85190dfa41ec67340818b2e02040d784608a5f0bbc11544798a32145c94e44618a32146c5ff408181022e4419f84610052157490c826710121d8495a44618a32146c61843ef81f60482040c3dd19320f7423c86ff0de6165c30085f518c602046068bc9248a3092040c08105920f7463185f5067e15741319217042d02061ee8c630bea1bcc2cb86ff0c0230ac23c852f0a860cfc8f88c0d0aba02041318bb5170a325425783a90406146428b851b25161e0c2cf8ae315de2bcc10b83ef08c247422cfc2d105ae167c9558c248103165c04044798a5e151c61985b507ba11e22dac5190a2e181c30487832072167a23ccc27181a080c61580571866156429785490a8e15142a1833f0b2e308c20784af176a00d423c89b7170a1e0c64a83ab0ff216d461a8089004603ec5ee859e98471d5c61585590a5e15142cb84af136e086c0188c22936f0b5416d859f184a0c3c4db4c278b2e06ba611c3e118e92f7610492a1192a0ea46318263042e1d5c3fc85b1193d14be665852e97930bbc8f84b9f8aba2f248ab821a8a5f1bfc0ee829119324a8464f840319290cfe19f857d0afe165c2978c33035e31ac16e8c2718c5167e28c851b173d14be2978cd917b914be2be857f067e076c28c86fd0a36165c612852f186606bc2578c6b059a167c85c83251f8a308a2cfc33f0afa165c0d78c6b05ae318a297c33f0b2e0b6c617433f8afa15fc28a85190b2e0cfc2978c2907c22e4420781af095e2ed46358167005212b4643866b0b3d31061a184ac8a5f15f42bf833f0a5e165c0d784af18d64a2c66c80310f0630cc23f9224985f06bc6354c2d835214025cfcc412172308a3c1c5190a3630bc85c8c9a867f484c2bf857d184a40fc5c88b9f0a5e1be43798597081e06bc2578bb518d630b407d8fc505d600ec01481410602048410d81a90eba1e0c19f866b0dae1922909c57f0afa309481f8b910b2e30cc337840f035e2ed463580290b3e321a81fd03f17b943de2b982e921ed40fe0b28c2c973f2f740ed86fd064615fc2be852f0af2165c5c18c6b185a05040b28b910052086c3af8737173e30ac037804904792e7e81f804900dd2e4628c851b173e42e45c84c2d8afe15f42cb8b8318d6103c5da90710cd6321c2cf8031005230a41eb83e1173d167e2be852f04361d64395859f0bda30b461483d7193130b628b851b081240a46164ce78d2e12b2613c5190a3642e46134c258a32146c62690b918491d5610187550ff200049094bb58a32146c5da423184621cce7eb873298d7146428d92ae98af315c16b8c6a98d34a2c66c8c5505ae31a266cc68f256d328e65182cd05ae30ea651cc4905a230e2630c7390f5d30de1318c6097eb432c257c4af17f52fb618782c09793157491f44af881e2ec428b851b095e100c5f84b858a2e146c04583fc895f40a45f641af970612bc0d78bfb240e2f9c28b851b205210245f641af99c606ba5c1c1af095e2e060d485150a2e1402257c1af081e2ec467184af0ae640f257bc16520e112be5db8bd50f421bfc37985fb0bde4a2c5e485190a2e2cbc1ce8bb8835f1be437986d717ea12bc57b82f30c924a3c17984ab0dfe07740e881d7023a0a4413b81ae95ef2bdc6738cd90d8231c257bcaf70d761afc6374af799ae1af463544af97ea103c3d086ff0df21bcc0eb85fb170a2e042578bcd19ae09dc2f78c6b186e0dac59c8b17073a0dbc1aa8ca315ed2e0637f81dd0a2e2e042f78bd504ee0a42257cb830bde2f54954928b095d2e0e28a8b82a54f0cdc91ac14b21cb43941d14b858dfe1bcc2fd80410f421bf491a8fd90d2e2e142f78ce718b619bc564829916752e165c285150a2e2e045c1c4d11705))) (q (q (ReplayFast.packedGroup 6 0x3aca7eccfd91d293ace2f78e8c9d0b0cc45144e6583d61ae272dc33d145139660ec812d19b702241464c9fa192149a60cc1f30d712f7607d82c295733f7408c4aaf83b203a2552d0ab100f40443cd46b98e2e43ec3cd46b7900e01b2336c69f213d17ce5528abb0c562ae2126c1e12231088e111824d0cda17cc35b8c1904d6327a35bc25b04d609b4378853b0dee1bec2b9856f0d2e3bc46c68eb3181a0a1c35b8a75209a4b641998bdd14b11ade13586b88be7088c1268cdb146a1bc4336853b0dee17cc35b856b0ada1b4c2e28aaf073a39642f284230812357c8108e5a8d6f17cc33686b71cbd17ce37886f71cd615ac36985f299b71bc437b85730da617cc51a466d8cda15ac2b98e6b04d6336c55685730ad639ac2b88e770dee1bc48c78ac70dae190c5538e65259e0e0c4f48c2b1d09463e37b86b5070a0e2c9218aa713d205fc172836899b7336c3364f31818a03a2742c4091d09336e2b9856b1e6119b637b86f10da6336c3364e838caa19da73ace831cea10347384e838812107c7414f318be23a3266dc26b146a09ac2f9466d8cda336c7354f178316132a74cc29714e9336e2b6883a993f17c473446eb924a0a74514466d8dee1bc4369866c8d7317c479b466d8ade15d429d866d04da09ac12d8d8d1e463acc8268c0d05c2327c2048f308cdb15bc2ba853b255e3c8c2048f310bca40842118d8c8be7171451c424d8446093495c85f30cda39841ce86f10dee1b4c29f853b0d72095c6b08e4d181a1794144918f14e91ae673086b7873a28a2336c56f1e2e0e7437d86f10d2e3ec466d8cdd0dee1b4c2e785e514d629e453b8a750d721adc33686eb088a3a6295cc56b0ae63a52947c0c5051917ce37b86f10da6088c126853f0a7617cc12b92c31ac2393460685e505124aac8c7c2571c9a358404486f70dfe0a6414d928f02fe3f844968a6b06d23a1c05481f707d6077c5388fd108ea132a2f9c6f70de21b4c111824d0be6093437b8a2925724b5c51c8369070a288c1718dcc9d3320442fb45f38dee1bc436992ae849b3cfc2b78e6c8447088c2f7824d0ae63062126c223231e1bdc37886d30bde4b1a111c5f3044615cc7368e61073a3f6453a4223a5aa1bc42f985970df61a5c1118e6d1cc23a5c1ce866f14ed088e96d86f70de21b4c95585750b2e1bec37886970dee1b4c29f86ff05320a6c960928f14f224b453b817f236207dc1c680c5050e0da412681df147e03fc11182ad004604b402a908b1d323bf43998d24a5b7165c37d86f10d2e3d0c779866f25b32a7414c8a76a5ab17cc96a8e6d1cc20e747ec8aaca5ab165c37d86f10ae61a5c96a8a29146a0e742fa8f0ea5af28a451c8375144d4b567a18ef30cde28da6c4cd890812361a969c0b501724b4606281f701e14b3e37b91b113d20e0c55652cd8816363a964c089016939965538e6515553f662fa8e8e959318bc3168ac88be73f642f985ef183139961b78aac98331bdc37892c9146a1b4c13585711077399420a8e688be73f6437b86f11cda20ec2fa8a3504ae17cc72686d30ae239e42f283ff1fc23a1a41dcfd91d1d1cce015804d25661ccc03645f39fb2358429d8e6d04ae393460685f325561bdc14c928f02fe29e41b4838d05ca28fa2f9cfd91cda095c726853b1ac202241448c0d1836306419485970a7e1bdc37f85cf0aee3a5c01f80b9016a05fc0fb92ab06d246d414c85f305460c447e88a79149e29bc35b865710764642965c03301694af60fb81aa9fb31bdc37885730da64af42fa8fd925934b1c51a4fd9a57a17d437b86f10ae61b4c7ec92c314693f667ec8e0aa58b15fc90f52bd8dee1bc42b986d3257a4b1413592aea58b4b1495e52c78b962a7a962c5751e3e1024211853b1b163cb42f29020a57b1bdc37885730da64af479c92c3a5864aac37b8299251e05fc53c8369071a0b8451f52c3a5822a7c1be8a64a5830a6453c837d14bd4af637b86f10ae61b4c79c92af8dee28e49578a2725720da41708a23070a28a295cca39255e289c0bf927ea55f0dd451452ab953e0e2453a529d9fae4aca6b0cd6104d609a46b44d619ac209b4736528f85324a1653c839113ad49fe51c89cf071628a2929cd8b04da3ce264fc6f724c60da40c585e5193d491637b828706cd490e5638aab06ea2ab291fc53d0a720c3c9368017058d1b6e10686da80d300a403452258c1a494a041c3a90105193e8f4864ea063153c8184bb5899e2ed290cc70524fd47562ab9218a387134c8e14add8ab62b728d1c1e723a921a638491a289ab079c434419789aa065a7dcc0cd1f7144c60bc9130a1c3136c87045238a1a148a671c0292569197e9038ce288df197c23751db86fe476a8d9c1f9236545f60fc917ca29b079c8a6479b8e2e1e6a90ec0372069486e063906e9f9b145c7e65217839607540775213807e43b28c7c5ef1469459625b83faa29f3f7409050fd899e42aa83dc5830b0a1c0281fc61505ca192a185c655061540e6121928299cf13e48a24ccf811202141484ccb8302131a64fc5b707f9326e02e81de990f38dc16a8dea98df37b416a8e4480d348440344c6b8c320b12634c51b018e077a631c1eb0295315e10683af0b26408a434c4d521a1219e43388690aa5242e0f281ef03d6242a61acc35083e10247974c359e42103478e4c318a1a14445b94c2f88b6) (ReplayFast.packedGroup 6 0x18541438326a48b262c5148e5b03d62894518c127193d12ce37d813d238a116430f846b064e28c492284cf144e1a7c0bc84b28dbb083c106928e8cf3184c32546758cf21b7433a530b9102221456552ff8ca619da725d2ff1c954c1e3849306a6130dd434e86290d8d120e3178482a60f13a428f530583da138c29053038996074c24b52ff84ce4bfa3a6c6c70e9a0652980c62f14914bfe75d82551d1d4bf60fb80b8a5f7049c52746c5903e205c3624e65867a3992362c62b0d8935ce1c28aa48d97169c2fe4391813e0e4436542599ae6096297cc4fb22114bde91786728d97172c27a81990e9a1b2a97ac70f0a4d1f4e3f787d309051486864852082a3176c0a852f3855a3fe2978c13d064d396603e8e58825704ac24452ef8ec644da850d0a10a492956093812914a94bae0f681e912694ae681290d0990f321c6e24c61809e47f4630806c8d8b1b143718672a4ff116c244526583ee31a292fc4ed07162a92925c3eb1efd3a0e1998e82a3230ab48304c63855a41840e98326886711240f982990de2173c37d8dd707ce262c1e090e50fde1fac3a087b7086607148c88a370d2e0ca463151919cb6318a8c5cdd701e2262c0e581f71cb639944e7837306d6289a85cc499217143c638b90f10f351e0638781ed0f014396389852698df31bc6e54fef870630627e9c7f5227e469278ac6b7247939be7ee813e82a315040a84abb89d22aea72cc0c71bad01c601480709aff1c5c89c414d83d60e0c872814c9a0f040c0ef4c239cde360c6be84091afd1b0636086bd1e29296e1c18aa49107062c0c18476902300a4671804f2009201e0a78fef0ce51ece09e83248f2b00c410d477da4961d5a3aac6f70de21b5a2fbcd4d0eb5088e7e980e2836f1604683415182a2088c97581b7146915ee0f2838b0fe906de37580c502a206dc5fa8a32836f06dc4c5842983f601f479841b7818a03bc51481f30bca28ac2228715039a07dc4e784eb0a4a1fac3fb87850f32273c51481f30e2615ec1d18429036d15ee51486fb06523a1419b8a2514460c8c18482a3055a28e48ed8a2688530e0c1848a22836b05d48c591a482a3054411181b504aa099c1318eb501120c3605c803b1c1508c614c92da836b1bac0a880c50446095413382630a7e07dc05180a9061a02a40fb80c501a614fc29e853b0dee1bfc75a8287181a3a6c8da817f06d203fc52d804900c201547958d310b0200a411841978de214b20a8c6eb146a05440cb81b52216273c51486f70de20c243698a230c7a0e0c92f8a37067237ca0daca3502a228e42f28a2b0b8a111479c8a29073a3c3a0cbc5e5145628a438a8097146607cc2248197036a273c2bd85f70fda1d1c514830914460e0c0cc41b5818a14fc0fb80a301520c34512853f0a721bdc37f86f106121b4c36b8a230c7a06841958a3703be4ae49638e591315065e2f28a2b1466112404b86f70b9e28e40da89cf24fe45343f587ed0f6e1d1c0cb91a3146206fc0b8843107d244920dac5e51456112451481f3018a1c5404b853f0a7a14ec37b86ff03ee028c05490210b8a13a429287ed0f6610a41f58a310302132c0ef81011fa241720ccc199036a066a305c4a706a517de22485250af7139c516415182a20b2451a8a290e2a0ca404b86eb0a7e1bdc378857b139e07941c183a30f2e1d2c2fb8a390dae13340cd45f789ea066a2bdc0c503ee028c054830d069212ac1a541519446054451986eb146a0c2451c8a290e2a0ca42bd89cf24fe07941d187951022182c2fb8fbb07ca08a22fbca290e2a173c2e285f68c1717bc2fa8f388af71bac0ff80c50a7e028c054830d094a129c1a8430d8dfe3f3c8da81df226e05ec11a802282a328d451183091472179451586eb018a28a438a83290a7e1bdc37f81f3089206dc0fb80a30152054411784e9226e14948da817f0fde3f3c7e883690efa289451782a323210c2637b86f124c906de4e78a29147249fc403914c82a328d42f28a2b0892288c37580c514520ca4111853f0a761bdc37f86f103ee028c054902102a204b48da8c0d18464b5c60c4151944617945158a290652025c29f853b0dee1bfc378898b02a20d4484f8fcf236a303461192d682a317945158449145207cc51187150652220c2aa86f70de2173c32083430da6289451c81270b8a13a429287ef0fda1fc43fb877d0f6620443cc830d061210a42fb87f50af6182c1f683750ea905360a881b702994bb60de8194a5d7098c13382651b1d4ba637b86ff0de21bec66d90ba8dd73a643758a34a5cf42e4819828c92a325441978946a5cb29d41998a58a25b1c4489652e3926e24bc970c44912694b7e4da833b166d4b767e48f0f0bde3c3296dca6b089229ca96aca7d08862a5a967c999067a29d2963c05f047935764cc8a750662296212ccd5d04b144b60f5912ca587022c05a4e999d320a6414d892c9d272cc42218b1e9ceb39d47438e79080e3a4a7ecc68f06a5336e02f8fd884b3393412c8d688ec7032466d459b8afe4acc3b1859a9abb09b412d8d5c9c973a3c12d8e4aa583195490c52b983da049c3878c9e8d731ae453a4e999d3224da957c5ef1ebd490e08e918fa486463a118c23100d9490e2fa85f11c85463e71a85ef1c654466382862b0ce543ee02b8055064d427e2218e64a0230cdc5144fd9862a08f2759cfd90be2)) (q (ReplayFast.packedGroup 6 0x4d260e5852c92c71c443868962a68f1d2c0cc5211a42201ba4a9c65312a54d1604480b2a41f002c90742ab8c120aaa981c10f0355235637b86fb26052186431833310c1230e46a833111854d0e1568248a67f1bfc07f8d06a6771bdc37892569f5b1c541d14b358be23eb2584c711074527f64fe8b0906fe2cd299ccedf05a23a42762ce691d8a0b5479d5337903e3a0a998c0fd02354c9e2e28faea64b162c1ea53199e7217bc79b51c38b8a470a989c5c521ad352e6a585f50bde351a6a5cd450be2352a974c0c71f6d27be4f78adb16160ddc4ff4b318e1e1c4459852df85aa37ba96dc57d23a94b3e027883c842b00a48028214a45f07cc0f381ed130947ae0fb80ad01d1470696f8ada955f073455751a3818604e4032517f967227fc1bf8b0aa1d7388c71a84091c21427e31d908293f70dbc1c1838513f53fc60e693269fcb26cc0f089fc9d2704a47f8419b87064ce48b7819a95a74b6c749419183ca0e0c99c916f032127be7f289ef06e62b4a7f2c38306de27da7dec5b707f13c5e043808503bd3abe2288443125d08c699d874304612cde1f384a107a92cbe096933700452ca67da80ec9647072c8bf4b1f855a41840e983229463126453749b78032046a4b0c1cd2649234619e93308cdb143433684d4909b13ac875437d89da4ae48d142318bb608c41be89988b8f0e1c27892ec8463176c99d85c7046207fc062837d0bc6053c114910b01de4b64967807b0172021c3b1808925d226da3eec015019a44da126c4f10499171e2ed814f25b2053c1be85db04624cec2e3833d093208a49558a8f00ce28c22e3c5db0bbe179437b85cf166e2ce43828b1f0a2607fc0628b23093203bc96786291652408432991c1104620743ee91eb23a62c2c22c8f17165d0e4609486530676462a118c37d0462176c54b437d82a24cec1be839103fe0314114910b00f64c2c7574391829e0a641188a72871b48bc33b437d829e0a6453c86f107220df40a78231053229cc2ef85e50b8e07dc06280ef236629ac8108a71088a0fac7c2437d8dee053c14c829b0722259c0a885db11a221345658961071a0df44a38ef112ad25860a782990536259c2e385e512c2111479c43918bb6053c96c814f053229e40a782990e1a275c536862907213abe2ed9013231d3ab6314932e946304a48964381807a3f92118c5db046226642ed814f07024b624dbc9b704d6095c75749b79d5a096c77946b98c2603f417e43818462176c9678381267e17944db85db029e1bdc3789319255607b435c49b7888629f21c0c2310bb617940a792cf14fa291c53a8381213d08c60a782310bb64b62118c14f04620a644c84231829e14742f28231136e053c14c8a309de30ad47de4a3183da1c4c527908b146126de0a7829913221c4c0a78299267e147428685e50dee173c37d81ed1de20ac411892f50fd64c4c194832114563fe414381d314de0db432989b714be47ac22c8a79268318ec310531383da14740a785e504624bd43f688170fde207c14c86f70de229b49898a79263318ec3694ef1829e0a642ed815120260d4c1138a3f06763bc40a7826b04c63982778cef10bde3bca45ac4e72631218e4318335116923469a0885b052e23429a0c2990536212a426c84d11a60a5c42e484d85320a6c426533f8bb6053c0a8933b0dba2b2c44f933d8532223a99dc5db0dd522b625686fb027a22b48e283af159608341088326915b177c2f186fb076622b4565820d064d322e3848c8aa67307941c183a2a66f04340b74433868210ca6b9c4e51ae5296e19c8a5aa66b07941c587f5104a4c3292bc4fd0dad415e0f5871123da13bc1c292570f221b8c40b9056a6670e0c97653158a2644c434f9314a5db078497683a2a66307ac1c584f30fea4bb63c987970e821d2c976532f824e195497b532d866e2922995d1ab064545e615a9178a65340ac05d803701d94c9e0ec80f0a64b07640775257867a46dc31592568e9b13cc3a6532382e60ddc0ca4c8b83da1394645411980760462990c17f263f0ab41b4531d841a0844190531ba11e19d298cc1e121a21fbc3f687410e8e4bb6976814aa62f20ac36353158fc220da8edd1db06fe05cc8c453138e2618a4272930d0cea1b8c2f786c2a62300a48028ce298531784614530f856a0da2563c9e907162b1a986c7050c5219ca966cf33259a3c92985c6ff248b3f7408d5235866e3fc60f58ff0a31718b497b50c985de1b4a808c32b1fdd3fc61c192349d0b00ec08d4e5b8dee1bc436948ad84220ecc30f8552915722ac456855294570ac4191414f829e176c3758743818a443a39fc4ab146d10ce15890ac829f176c51a85db0dd610cc0ff80c502a2262c2528499045203bc51b8fb500ce396c38681510dee1bec514930b145a28bc0f581290ca63fc40a785f50e7e1d0c3ea88230912470422c847f0c4618b43108ef91c220b8c51144b383da432484644338bb61bac06285e502a228d44c58a29146628ac9858715089210cc74284b314493a162ed8a350bca28ac2248a2903d61c547428a30896728a40f586f10df6127c51781290966288c31c834305621a5c19183e5039a03c2259d011193d10ce51985db146a28a438a8a2d13161794515844903d6439451b92450bc605442d687eb0fbe4c2c37580c50dee1bec256813d09660f5c1ee84332316) (ReplayFast.packedGroup 6 0xb028c4c1732312451a9d7ce3f1c32101c71553a9819a08f2980c62926014e867f0939b07f1185e30d86170e014e6e0648290a727032412853818b1208f257ec69d228e2bf436353758c22183c38053618d3613643615355821e045c85a533b96ea0dd4589519d8e121394317869d233a147a985c65b0cb2154a97cc5a525f108960208224a5f316a48115179879646ba0a6c337029945362c7870082fb044408590b503be05f489e50c9a3d2008c85a8057052542ee53b8939053a2a7284fc13102dd414e3098470a08f1854163501b839e075405692bd2606045c8ee4f558dee1bb42fd4f158b46169c8114ef1a216113c4bc4e958dee1bb42ff4ae982620d4a002c0050f412b5e38f860092972ba456b829d129536a602785ef0aae3c526c8c37513a9287e4eb8a7906fe297a4fec375143d27d64fa89fc96731c4c3848b389083133c4204d7d8ad23a52631c1a926e9308e0f4935496631c345984b9f85ce414a515c6a1213d27663308a2a92cb1ac48bc47e780521f9a219c6610865234e3558ef08f671a9497c446f8cce1eca09bc13708dd1d4628987509187406c6d48415083a100c6c8424d849a22b64568415083a35f2456cd8108463be2126cf0f1dfa105c6c1412592ca230c5cf807d0df60494456881306424e4c1268230915b25941f088c3115a308c1d89380915b230c4b2807b173e0494118824d00fa09dc861458d88063bda126c6f10dee1b5c092896507ca17f41ee83e111862e7c03d807500fa09ec141808901ca039c056930b05ea4cfc1d983b126c24ba488c849909ee2762092c96507ca17f44618b9f00fa1bdc37f86f10df6083441f858d163e177c72d86430c7622b42a981ff267643a400e80211036411c27b8097031a4b7485d88eb10d6234c466887d024a0dcc1264b9f87ca4532461c5db11852aae1f285fc918717944b2807d0eaa4ea486486f70de21bec1f083e51eaa1b4c31f835111864e6c9d08c63039a076409e933b09ee2aac4ecd3ad05924e044ec8b9f1c0e4ebc4384b9f882a100c2f893b11e9d276671a89d9173d4ec647a88fb08b623aa4ecc9d9275f223c1b9888a973f3a6c7368f251e7e15fc0188b9ea75b16dc1fa4f55a75a12941184da99b52101420b8f549b5336641ff8da8915b18fc37b86ff0de222b441f53ad8dee1bc49d6863f0da54eb637b86f112ca01f41a888ad0da544968928aca8a4307b4290530b806a4c2a9d5c4df09d62d7a96ac1ff208d371e6e7847f1b8d16d62da92d4915b190c31d88aca7531bdc37882f10da54e6e37b86f10df64e6c36953a783fe39ea4ecc9e1088a27629cdd39b06a14e8617293a0a74b16e413f53a3855a42629d0c35125e212b29cfd37114e94e762ae804f20094e6e1728326a73328a451b833314494e5e514898b067a28da9cac56f20254e4e37b86f105d21b4a864c6f70de243229c8ca29183228ca9c7c37115594e2e1aa922492cb03b42ed8964a68316ac2fe496586124d044b2902d251d259637886f71cb618fc11886d7015a0c2431d8964a683396c31f823101560c248669013118640b49a04965a7160ecc1d88964a26b49842b4803122694e169c28350a71b37d4700847f1bf54e2e13d820f15954e2617f91bd05ed4e1e17f9385861e0bf2319c47f0c654e0e2ae8fb0a7031b745105341a6820f9a69fcd3d07fe105469f4e958ac2156c74a537f8aba158c2b48f6a9d4b0ffc752537d9d1e1024740537b8afe45629bcc02b0c654d062f2858d041a1bdc37d83af25ce3f2c565848d05624d02682ccff1a0a11fc6855377892e12b29bac03b26614dce3038634a6e329941b989e0a6df4b9454e536d94e6277c1b98a62a6d7177480c92e8a6d30134802c029200a086a99fc211267d4d9e30386309233187c48c53658ac6086a9b1c5610f7525961148b2312c938e632185769313262471c532f8dee1bc436983090c7630a2917c1e11fcb0cd49974e39a45e3f9212ecdb31e72097475d4aab8dfe27a6082847286e32aac4f4837113ed21b6430886c90c738e423f8e1490c3218419e8862a6c34d84256414983d605229b0c8d50a0146f607d811aa29b1bc437d8b158c7e1a5a555c38706e62aaa4c4d22f03d607944c449f5962a0dd41c589f4962b2c541b98a1ca24b090c15a9098a233090c13d4b1981fa1882510c6f70de21b4c184863b15951e2e8a6878b228d27e612191b09353061489248c3850e09ea436c8c310d9259e4b38375071627e24b3ca2106e62c624abcd2701b23612490c92123d92136274852486b7247c4b3430b861606f41ad482783e22132412c62909ca467a210c9a9237a209c21284211ea918ae3158825236d213604d884c904b209433a4921904a4462119d009238901460288232923f247c490837f12ad4d7e2e286c8a6bb0f2c24b4a0386ee0de45014ee99dce3bcc2048ee8a6b700cc0595359811209ea5b0c4f509be13c45b0535789ae4c5248fc3750716247a9aac1eb03c224829a9c81d22314bd60f892f4a6a3205c361533fa67e008a4b2c4cb0a01088e111852492ab1bdc84f8309212d254607d8118928f491c08c4919820e11da368c4f70da1243e487891912ca0cec4884919866e0ce448c490f9492251c19e890e928b25144a88964928b255419c8333128925564aa8a48a69f044c832534d82260bfa9a5d16f1611)))) (q (q (q (ReplayFast.packedGroup 6 0xe3637481bb038e1b841c64457818e10fa1f4c3e9175a115c55f8ad78a2614442868b43094a13dc59e8b470c522d2255fcbad0006115c25b91af140f0f5c1ee83db174e3224664802b0f9715943e5445787d2000c5d685130a1e142c288850d16822da45cb852b094a129c5b686290c5a2dbc575910b08ae2dac2298973018e049421f83dd07b64e9c5fb8fdd1d09115e1f485110a1e144c5a085d90a1a2da429485fe87d32eb41f4845707ea0fec047850f0a1a126424f83cb20de2d7c28084ff16fa10fc5bd862d08a63bc40928af0936f1bec21a84968e930cd47fc8b0488af12645d68749096e115c23f84151999115e0018749082a33743a48415096e33343a48bad082e10545e989b708ae14224dbcce50f8e20542b284b70d6a3f349b982c90aca1f2c25083e5005604745c4497d882e2f4a3d5c00d136d1d261f4917900b20fe400683bf20422eec20e8c8c87d30fa425b83f10e921264289850d167d1d263d5841d099a126424f8bad0a26070c0dd81c70a1a2d3c3148b511f9a281c25089b903261d243a0814b0f870cf458e47ab80062eb466e8ccd07be32342b287cb00560f945d443e987d2000c66e83df191a1264280841717a6115e0d48bf887d3000c02c83e908ae3ed41ef841d179d115e24c850f0a1a13fc2808415083a17242298ef1177602b455f43e98b76143c286849916f6420c27f4003975a142c2cb83e90bda10543d58bcb1816100c20e8c771776022c0348c810006115c24987c30b7616dc38085290796144c285850d169a127c4108b3f12fa18a45a847c3892a022c2859021203210dc25f81df034e02dc0598ca104a600f45cc93c5180d115e63b84572042406421a85110a1a1f0c5ab8b7115ae17e4314871b16e91f0e29584f921c62f9222bc5130a2214342a185b708ae0fc41ea8b4309f2483a22bc50f0a2214345b493d516d501a624684b722ca152c2384003882a17b464880d30ab2144c28680030f921f0c22b40038c0e034c04583af0a1e1444234800301e603d45f289ed187a00ec10882e721da046c03c8c0704a605040348b9898170f5c3d54bcb8f560f5c1f48415190a10641f447ab87d210543d593d307d21eac02c87c588321074866803f17951eae1f4841500b21eac639841d18151eae1f485ed0806105402c85130a1a0f0c3d587c508ae10740698c0b18ee2eec04593ce9817434c7da8bae973b00fc04580b2972f143c2888b54971b106c5e943e987d2016483c8fb523ee306c6058bd301b62ea21f4cc8d082e32345d6855907d211fc3e58ce500561f245d487a907860f7464e43e987d20ffc65943e988260fa46668cd5277a12dc2a5907717f11f062ed870080b301642ba8555175a307c3e0923895af144c288850d168630c42ec8ad68f8317b4289850d07c22e5c5c680e10f82115a5cbc5ed04ce4f145ce821705ba2e5a5cec7570e520f0c1eb8b9ca78b144c28680e1278e338a91cc5750a26143460d85f507c22ea407093c70fce0b746364c61802e046a605c51107c20f5c5d48c9d005231823e0c7c10e520f0c1eb8c0a983f01642b68c1f179e15b420e8cdc983f01642b68cdd183e106466881a917ed307e02c803f0ada337429d8bad0a26143c288850d0be2307c05980d308ae1f043e38bf70832100c6688caf241640846648e590c0e11a4079811a983f022c2018cae80b314ec5d685130a1a01649e28c8d083a100c5dd8c770116482c8109019190212fc60f87cf0f921d843e19239191215bc60393d70be2115a91ccbad00b24f14646841d177614ec2018c77241632040459021203212fc60f8c910f921f0c289850d0b2e17b42bb8457007a48e29e7cc91279e02ca9ebc0d30aaa022c64880b3016e00941298218a7ab14a42fc53d3883232129e7c03b17c94f1602c8c850b3f106464643c58b3e0f0a02cc05907894efe20a8cd4878b10542098cd480b3105c1e28bad0a8214fc29d85550a164efc9e2847f0f963394012802b0f921ea41e1841507fe2fe464e8ba9196606a402c808b2042008c07b8ca0a78b133429d841507fe4ef29dfc41517a5438e01d850b0166491c042808721c6046a670c4b707fe32ba1e2cce1175901662898511009201641e247cb88fe1f2a1e2c3c519393386670848108fe105420b83ff277d33862aa8417082610541ff8ce1277e1f2e1dd87cb19c94efe29d93bd99aa2f4c659920b1999339628785110c0e1192670c03119c215bc60d4ce1882a3372650c033203210dc04584bf03be039c0594c9183522f9260fc6070a8214fc287851108d203cc5f2803b0352008c059811b025e05846344bd78116008a5d6cbad278a32425d6c3df07c22eb467083d7279e32843d78c1f009e1ce4866803f17ae036c9df4c1f8aaa15d460f93bd19c94f46042808b1fb50f0e289851107854f3e28883e107ae2eb48fe8ca0a79b1ca48fe53cb809e0f129e4c76119c54f1e22b87c50eb54f1620a8ce4a787183415453c18ad208629dfc02700d9401e01480b90166094c0699006a7771d5c9dd53bd8f5e1ca43b093bb9002338c2e4923ca7731c4c29253b78d7a157c2e650f183e643c29dac6370c7a30a293dc65d0e01495604a927a927b1c8c2ec852d039e10fa48ec00f24a9027e6e182d51bcd027604e893d013e247204ec09b013a279a9c9c5db1fd24e4c14753b38c32) (ReplayFast.packedGroup 6 0x10e429681cb03fa1d348cb84c70c26417400f88f118511d36374850f0376071c37085110eee4bdc4e040398072061450a91790e9a261c27b89b1894e1dda4c3c1850a5a073c4bec43f07ae167a3bbc50f0a222c9419e89c08e9b00e40c2874d22aa00e400185730ad615c471c8185142a45e4374850f0376071c370851115d6129c8c589c08e9b000c0c2850b087214b40e78fdb087e0f349ba908121b510e601c818522f2143c28884f7151500e6288803922f2061450a80030c461ba40dd81c70dc2129c4e292f7067a2cb201cc003142a19ac21c86450c1e184c3088605183a1924164818522f2188c37486e70a1e1b84288803923661d34277897d0bb2284c2e286c3199a311441880f5094e207c23489870ce61f3c19a8777278525f6285870092e74c244b2c3331062207c98647ad86664cd23a6c185007210e40018a150cd6191432491790c461b9c0e181bb0dc2144425387ad11a21d341bf8965160d1eb60018623136100e60018a150cd610e4322854b030a45e428785110f5a4334006803f00720f5c1fd93a7087625cc2ec845316d51eb68bc8003142a19ac21c86450c1e18442a5850b0f5a176438047ad8a1e14445b585c5191a105c1ff8bd3203232ca21cc18522f2000c28785110a7615c42b59045087246cc5b78b6b0b8a281c646901912f910e6001856b208a45e42888439142e284c2e285f519b910e60c284a7030a1eb421c80030ad641142b88a1522f2142c2888a1116ee281c5a583f317d62eec5d7852b018e4912508c0030cd6192431186e7038606ec3708511140e12fc25e89b111a21d345d7837f05d60da458349b18dce070c0dd86e10a22301c4d847ad942a06148bc850f0a222dbc59288d1094e270221cc8f10005061650a866b22f2000c28785110a1a2da40c284390f5a284446a89758c8a23c62b8859e91ab18443098cca8f5b14442868b750a1613cc3d685d926ea2fdc32247ad8a2214345ba8b0516e110e68bc85110a1a06145ba88f111e6143c5b48a150cd6000c28584390ae215ac8228b710a1249d450384530b8a0fcc4ba8bbb018e1eb221cc003030a285433586450c261844266850f0a1a14448bc8b690a16142493a92710872433c866803910ae25d42298b710bb24dd221cc50f0a1a14448bc8b690006184c308927107e6183c0c28b7511e223cc50a866b0a162eb42ec843916e2114c2e2897517761eb60fb87ad09590616287850d0a2245e45b480030a161a9460584fb15da281c0c28fdb0876031c46a937520ba003c92390cd11850616288850d0a1e2da450380030d4a23c44798c29265e184c2658185175e27b486588c295db144428691790a1e2da40018c0b09f62bb42b885730ad638e45d7811d208a2dc42298e5912e92bb6287850d0a2245e45b48003142a19ac60584bf09f628443528baf219646ac1b48b13174e2bb41bb8c5f082a31b25d3c50f0a1a14445b483f10d4a23c447980030c764cbc2a9850f0a1a14445b4850b175241ec2c785f9087e2dc40638ba6975f000c5fc841d082a2ebc9038be49817143c286851116d21a9436b4b8d971a33525f9c50923bd2a360c586b106d1285650a917915192de62859374951b14442868a8c965713bc3634a15a2f22854001419b866e066a50ac50f0a2212945b691b3142a13c459584f70a5a2fcc0e592291fcd2cae2888a150c461b9c0e181bb0dc22de43a6838b1655301e1c5874c97ef15ac2fc4beb97763234059897c8983076428587010796125c260843a979f07340d54b478a821544322459f8b3e2d1a5e5c93508a62a5a5e0c3f307623f44011846d136d2ea6285859f17512eee646841717f200ec5e9459f8826167a5d6c50b17531c0425e8b468bc315ac32243d38bc20f4c21f4b4b882a17b46444a07800615c45038cb307fe3232503c403082a31da47fc185004523560ea84370995215e0fb8e7a88d745041d14405a2de0e8a1f4c3cd0bc210fa001c5130a1e14341f48405000610f45a5438d88763edc37d805983b2125a001c3e900062eb41c68059140e10ec7db86f703aa132a02cc38d07d2235421d83e9071a235497483b3080a016428685d9175211ac61488ff08a6215a5d4c5110a1a2ea45b848d591aa000c5d683db07ae32242408ce119a12ea6288850d25d22e9e229897497331a942654b89831644a21c6c40500061434289851116861284288850d0a262d0c4dc849f169e1f0c1c648d5880a0fa402c8b890a26143c2868b3f11ce2d7c47483cb169a23542358c28971310145bdc5110a1a2d5a202c4a508092b5e3b09364880b1264001850f0a22129c2028b6d13820e3419e8b24880b0fa456b840516f631dc2098caa96f70ffc2008c84880b0fa4001805908092b5e253849907d2000c02c8bad15ae2dec5c484059f6a0f7c5e78405195d2e261f48c770806323256bcbad15ae0fa42888b9907ae2e225ccc43b25d217644b7845316b12e260018bad07b6281c6708c8896f7104c23f841707fe32ac5e08beb18c632a25a6c43b1fb612341e981d50d52132a58ec8d508751aa635486ad0aa50fa61f48003169a334458e8b4d000601645bd90cf179d2dee1f48003169a106c6684b4d969a104c20c83df19192d462b3847d0d7e0b749b94b4d87be0fa45a3d3bf19092c762098c88960b171466a4abf8a22143428984a51685)) (q (ReplayFast.packedGroup 6 0x2d563768620969f458c0fb81df01de028c7e74b4d946628a44e7925f147127f6320857693ef45fc4fe89f707162c5a4fec37313f92d2e5a58e7907fe3a1a5a5c415080639c24dad1951f7a26d2225ca7d08962a5a56dc4091e0526d67f0828e935b26b44da8331065a2b6a5a4c3371ae52d0e4868991053a26625a0d37f1afa39e42ab8e76965b18dc31e855296572bd4228894e964f2c9c2fa92ae964f3d742f88f6a936b269c19589b4964b46547f04b21853a29b2587c38f161d2bee7dd9318959b1bdc14749ad959a26b419b8afa963b0bc408e4b1b84a602d2589c41508063d4a4d4c9a90a090eae2a583aa9623333c05a4b07983a0bd2582c44714f52c0e38d86009603333c05c4aff814e1eaa576c92d066624a2120d3590505001e1aa800704812bae66790c88edb15a43b64abf818a0a4a545c5ab2181285e38d90c08fb7194c094844d0ba202fc21887db0911285609892c688c7199c97843ab848e2b3a004c04f07561ca4004846323f9170e2e18423083a3b2a370c5730175009e01386e0942716ec25e83fa9423495486d83f6941f08f402d82908b87283c1d3841d0822109476c8deb1da6434c865920d0aaa14f42ba8edf1db64974729857d1dae080c139860707c2346467193bb0eb21fe439585c2941f10741eb8ece940f12dc23b4a0585aa0b746f249f39c1a0b446f849eb8d624c7a270c2ad215d06d627081b4846708cc7fc49c98a76152c32649c792760a7453c49c593d627ec50189f2938712dc8fa49c1854a3af21acc78706b126fe28c915c8fcb1c8c2ff47bd8c320b1a184c309224906e61f5869f02f244c425a87e503721ef421849bd86a63fe24dcc44f238526de4db89c9088a26e24dbc443252d26c60e983688fa31f443f6498789a20fac25a497d8cc20c9419382b106a512d62929171096925e6355930e904f114441349758e0e4d7a4b7c5390a8a1932185c379061523c64788dbb1b3610546da493d9232471248ac41b0832366247fc55d042d23c6478841708463e9a478cf6f083a3d82473c6f506d1238e73781de8e9b10543a6409f813e386a41ac5610ab615947d848078a8614ec2d647c18e461f023e2c1351a0e1f0e32e83228efb0abc18f477b8dee0da23bbd0970bf51d361da882d082e104c6db47499fba00d48a7811f033e3fda0f7c1eb03de2452374c04120691b9e65e86e725522f3420e8cd68dcf32b466b840319791b8606c8da88d8b113c558459f8e160ce43fa87930d8a1e42285c55d19c6455c935432f8efa0862185c32f054a195434e93530ef61e1418544c1899e43f48b8882887a706040fc84f90359070e26c882880b3178c380403983ce43d2001c513000600e428780590a2212645a041bba0364152001c4c10a16016401c80030376442c8d9818111aa1bb426486450a7640848be41bb8982016400181bb0e3a1a9429681cb098e167c3098571219a003c24c905c8377016401c80030c461b9c28981c303761b8428883d28a17016401c849b157d130602c80390006188c3738513038606ec370851109f213dc1e9c4991692281459e8c071635071e27b8fe680b300e402c80028313062447f418580662f5a02cc5110a1a144c5a186230dd206ec0e386e1093e12845a789b90f864bda01cc00300721a1c0c280590e3619142b585fc80b3000c01c868707a601643678724826704cc25640598b3e00e402c918d000615c486787c517190f4e0c2803900061c8438e852912e9016602c84c107a612644d8405980720f4c260850f0a1a14445b483290de21bbc1e584a100b2271c48c874889830f4c01c86f10006188c374850f0376071c37085110a1a13045b483cb094210fc4e380c7100e03844bc44c187a6144401c87230a1e12645b585f10e3a19ac0018623098219241728c5887a700e41e9850f0a2214345b4872116d90f4e24c80390006143c286868716f9061601c86f10dde000c31186150c2606141e987210e3a04cc260c6ef0dd2143c0dd86e10a222dbc5928b6d09824964288850f164a0ca43bb8333215a2c02260c50f0a220e2c1ba8a0f1f7e2c4221cc6c7227e2c221e9c50d030a143c01c86ef0de2000c309851102662da20c2c0390dda1bc40018613030a131c0ea897c830b00e400186cf0dce06ec37085110a1a06141e9850908721a1c392443996ea2d5c311871f16e6192459388d326762cac41a879916120cf419989c308662c0a1e9c5290071061601c80030c261bc437781338796016602c843e8073000c21c83d30c2600e41e5838c8073000c1e986130872061401c862303761b842868b79086a26dc8e2813315fe26fc24f8fe516c90f4e21c818500721434285874d11ce238c6148b4d07e2154c33184c107a5238e28681850072000c473850b087215c42b5904516c6281c2298971018e0f2c1f3843f00ea01ec5e0474d87660ec41d78b1c8a17061401c850f0a1a2d7a21cc18500722dea0c2c499030a133401c80030c461ba4373850f0dc214445aa84f716ba10e45ac85c50d8620c425384a5103e26f45ad8673067a2c8221cc0030bb2144401c84990a1e2d540c284f70a164dd42ec8bf7094a19120c2c49900722e5c8748039030a14444b741858a5a072c8cb8039039e000c285851108a6238c5ac85d9127a2fdc9ba910d1fb500e68bc8a15030a000c31180390dee) (ReplayFast.packedGroup 6 0x191428389070352328470646c78e0a20ac36341c389de1a741d683b10766116c0e18f651f161f7c204882b0d851b1e984888e8cdb223c26ac69d03e62dea205c03911490df62668bd1179906e626a837f0d3a00e40c787ff0a0e20dc2a7853f0c8a228c00e8013081606e43da89070166219c8f2874b11d620cc4ba41b989aa0dfc451870502e623a40f3837d012e06e2205c705075a0ec43148f911ed21b1c20593471065135601c818f0ffe141c41b83991146231447e8845120a1c3c26a866d0fd6173c3ef913111c232a4414484591da23f40c7802100260ecc253811b185e206e24c88f68fff206c34e888f108a1ffc01c8837114617ac253886e906f13d427888ec9037211440d83b107661bb429484c2903721141d883b31036465c26586f710ca13343ff8ca91146241c04b9175106e1c14433874b10661b1c4ba862911d520de01c83991146231447089090a261c342e888370e8e219e5c9888e90cb063c603481b908a219426687ff1146129c4838097111e07945c9881b269521960e5852d108b063c01c85091afa465c37a8845105121461d683b1109f30d47998f25080e3cf2422c3af03a60ecc24b884f095920a600e8013031e02cc0dcc039031e14245e04039908a06e460d84cd173205c462c88a31052025c447871106e600e444d4829905206e490b8b98909f07548874829905221161d981b910833f34438482983722e640ea8c59075e0ec44148fb70fd31fa442c8443109d20a645188290372306c2668b9902e2316444781e506e6428444d47ff86e6223a216c3b11c4d06e644b81b90e3a007400983af0762442c216852d21d2073c0fe80b31f6e1ffc43c8877108a135c1f584471f011ffe26f87ff10a2235c04d84471b5d1ffe447837309be228c2a7853f0a9a151c42085eb10ce335c43245eb8e220cf4976442d8bd613340dc910b112e1a7c287839911460ebc1d883b317d6223c388886d10fa237c42083eb226223d49d8878f0ca63dcc7bf842d0ffd21b68ba81b89083223c1b981e511461c440bc83af0766471424e886d07461e5c3a5819490531c4444745eb899a225c45183af07621c3441485eb1082173c2e8843b11ad17ae45183af076617aa420c399262a2fac46b482991461c3426681b92216225c34f850f07320ebc1d883b31082307445c87ff262a1e3c43b8829071a21ea45cc3af0762173c2e8843b10ed2106420888e90ab364c66e8dac9083210414e884690830ebc1d892e906e6079426688971146210404b8b930e8a1d1c3ef8791226220a458483331979210696a81b88dcb02cc13f41b9a2d606e2095c45b025517ae3298655117106e642081b917d617aa0dcc88f12061b940dc88fb053a2152477c3af0766194c32a88ee9083223c63985eb12061b9444b81b99082134422181b890830e644518c4526ae23a2372c6e50ba2240447d81f3088605e44c345eb92060e6445188d711ba237c46d850d1082113c267869f197a147c32a87ef0fe61ffc40f888f0bd63a0a6cdc3e501e135f61d883b3099649d42614d079c6e11fc7084ce19b4606a47124cdd88fe36d266bc3b10766479a66acfa91ece11fc7d74c9f83da327a654c3af076232a226ac70f09a933460fb80ad1e6123161d783b30ca623123cdc38506721e6a666c2ad05e9332e90b92bc99930b1c1af83610e9d31161d783b30ca619546224cbd875e0ecc45b91c511b1231632a88c499670ebc1d98895238a222260ec3af0766194c32a8c1c995f42ac44748ef91de471445e4cada6a21fb2655c7170e162412654c0c7088132861ba888e8f2b15a43ca4c9d8cba0c82648c17f06c9323614e888e88d31444287846895ab080c2b185b123a208724fdcad513f53206640889e9913049487c4c85873a223a4d8c2ad06420c7c37a89b09903171445240518b02014263bc6f50da5038e04b80e2918b23148e288f698e70ebc1d892e897330ec41d98b9898db13b40f3870921c245c48684c5f875e0ec45e94c5989ee306a502c53f0026447488c8125045527ce50289f2862f0c5c11e4c45917e47144794907875a0ec44614903988a240c3898906988b1c343878900987b0ec447088fd23ae2412618cf9f1eb6307e2048f80983b21cc8e2887a98370ec41d992808fd3114422388dc8f7344143dc87e898171c7c86047b5875a0ec404b88c28f6311fc7bf46df8f621ed43db87f10dbe10c2603c01d075a004c1d880b311852fe627c8bd097ef13e47cf4beb8bca0ebc1d8843a97cb074c0e681ac97af16ac1f34bd38bb210ea5e8c181232d2f3627784d711f92f061d683b108412eee0688fb691cb07d408981ac8f870ab43e148b99172471447247778d4e1b5a2d0c5390a8a16843bb4baf8d36438438286290fbe4c5a5d6c17b021e06b25d4c653067a474c2978672974f4e5c5a64b979f9646525c6c3750d3a2f425bec1f523692b561c589c493f727144fd8ad496f70dd44124b799e223a4416b8f3a8f0f451c3c3857a96ef0a745394b7596ea0b744f94b759b9e0b4c6de49d393aa279418589d28d930dd43644b7389a213ac2718a0896e313b40f390d696df13a42718a8896db0cdc1968a4e96d7497c48d4b69867628fa5b2c569246d24be2298445125d2d8e3758231157d249e5238a3f053a249a5aeca7714ce0dd45504b5b848609e25acc2f106a5))) (q (q (ReplayFast.packedGroup 6 0x228c1d8850704e212c420b84fd076e36aa27ec3b1076611fc67044b1875a0ec41d98f4f1eae18a447e845b103509c61dc8893071a06e42a7853f0c8a317c45183ad07fe100c28f86291edd007600e83ad00260ec44d1827123ca45141ff80b31b2d10b644983b906fa153c29f8645071a06e462f803911460eb41d883b3085a2e2427f8c3d04e218a41ff8f6887730e340dc8c5f00720ec41d9871b077213f42168b890a021fa40fb90c1018a366a216c8cb0886231a1dcc3b903720e3400e83ad00260ec44d1842d221647940598da507fe365a216c1b9075a0ee421683ff08063d9a216cc1b071a06e462f84b10886236c01c88c70772224c010853f00260ec41d98f89085a09c422d91ab0a8e2362258c38d18be306c1dc88930072008429f8013119623e446e84b119ae10b413888f32356151e25091ad02350ee644984cd09c6135c27e8c1b11f10ede0d48e2c84e30eb41d883b31ea23e2423f8f90837306e444980390a9e14fc1d683b107663d347bf8547076e0ee47c38e230c9646ac1798ed31d023cb47c282712449151e1d683b107661ec47a6451f91fa0fac47041b9837213f68ba838c8373224c0dc84cd0a9a306c1be41b980720ec41d984fd1712232c0dc83b307622e247e686a50a2e0e34449803910ea420c311871b1146176c86087010b2e194484941b9914600e41d983b109fa2e24465870f1126153c29f83ad0c8a35f446786990c5206e47b044fd871a317c1c680391146153c29f84b10e1e147c3f7881f09fa231c46d85470a0213fc44786a70cee188c3259321116e19ce32a83330ce519de35390828a8f228c38788930a9e14fc1d685470c8a2384314869b03723da22a3c039118e0e3438d877689fb0fac44b44b191f20fac46e438d912600e445183b10766151c4668b8909fa240425893b1075e0ec41d9838d11be110c33b44b18a8e13f448083b3076200e44668b8911f60ebc25888f5071a237c221924a8cef0ebc1d991c5118212844358127066a4c12258c3b307620eb42588f4f1eb2100c7b144b19146224c2a38039119a0ecc1d88b8911f6135c25884fd12021b0c0bf854f0a7e19dc325864520c2464481f91ab1182223c1998dfa8d87194c1d983b1171223ec314862d121222c43539321118204ac3ea87eb195d19de1d883b31f160ffc7cd44fd89620ecc1d880390a8e23345c488931146153c29f83ad09fa4ec48858645121218a47d58f9b082a3d9227ec54709fa1b1c46f44fd8a8e0ecc1d88039119a2e2447d83eb0d8612c4449854707660ec401c88cd171223ec26b88a30a9e14fc1d68f891e9e13f47bf8645121210543148f928963224c2a383b3076200e44668b8911f6135c451887d02ea19dc48086c911be0fac24c93b111ea12c43f187d9094e474c43546c98a8e0ecc1d88039119a2e24639887d003a0eb400983b1076602cc42e809b0d8e4ec46ca8da307fe36b2363c3af07620ecc1c646c389324ec233bc54707660ec401c88cd1712147428083b307622e2447d8beb23ae237a1bec83709de0df443f45479126228c2a7853f075a0ec42a386770c8a1b2446246779146151c1d983b10072194c32a8677171223bc3718651075e1b0c44d933d0d8e22a445d849703a6416a363c8a30e1a113c44984e30a3e1fac3db83af07664714646885318e6223c65e81f307d6441c4c34677875e0ecc46491c51165151e01c83b10766151c5c4888a8a8f4cf4442874b0cee226c451870d089e224c2a6851f0fde207c2a3888f1126153445186c70ffe3cf4311839d0ce51b1e28091a90d8d172637a86d48a9b138c26b88f88a8f17c42f785c90cee1d2c451870d0072153c29f854d0a8e1ed4311867110461fcc28f88cb1156223c14e8a0510b11ed62f885ef0b9219dc3a588a30e1a224c01c854f0a7e15342a387b50c5a19c441187f30a3e232c45586a722961b4a3dac8a30e1a153c29f854d0a8e1b64280888f0d8e1a9c8d488ab114e147c99087ef266e22a233bc74b11461c34449854f0a7e0ec41d986450f6a2e245e684ff0ff62414227851f0fde207c3ff85ef0cee321442847ff875a0ecc66a47fb8c524c9a3dac54f0a7e1914451870d112600e41d683b11196233c27486290b8a3e4c7b78faf037213fc34c8d7c8e971b0c2a7853f0c8a224c45183ad07622294364c6290b8a3e4c3da8f6e8d871b0c363c03911151b0e38e86a724ae1a9c361801d075a004c1d888c3140a02ca361c71d003a0eb400983b10dae230c27e80b88cdb04942ff440b9e720ffc79940398072224a0e1c6c921aa42aa0dcc4e907fe102465693068073228c20584ef0cda00e444784d5188a1c1426a930912ca22fa01cc8a3007206e4205866d0d8e2fe42a7853f0c8a1b0c0e1888e8d8713bc31487050d3a0eb41d783b10766194c32a88ef117605e43618f4b071a32f20e1c4ef0c521c149848831103e4c341998861117a12740e188ba8d8f13bc3828c1d10e625cc447466d8cda1d2c1d783b3238a102c27788a30e0a1a740dc83990ffe2fe443d85110d8e1fec45c917510f91ffe20588a3111e135444d466d8e96102c45181b9183a2fe43368c448d870ec43ff91010fbe20ac7c384150d851ffe20487b587fe3e9a3a5c40b09de228c314854f0a7e00e432283ad07621d2c7c88f6907fe3e823a5c40b114618a42a7853f0072) (ReplayFast.packedGroup 6 0x231e19486fd03b608bc19288c1118b231461082d91809231616d82d718e123061948fc5194630041658c04917f2edc06d8c52917b2f6c5f082d717c522e645c8c7105a2311a45dc8a3170522e616a82dd187522de3038609182a2efc600489583b60744345907107ca05ba430c1eb112907ce0f9865310c122ce5ed816718050206026804f0101109600592488837181c3048c83177e30fa200c41b080210642068ca6880332d42008cc28837145c28d9029083610642128bc688372f5420d8cc290670c941938341058918ae19d862a90631c6c2ff478f8fc6217200ec8330f1e20c43ec801c91630dd455248aba5be3732454c0332301229e27490f0914b190431c8552914715bc81e489f8c12157c35e85b30c6a20543b58771000d22762b4803108fe493a44dc56b0d1a2e1244bcae9064d225609492a6912715ac326489180c2326a447c5a90b4a154a446c18b13d5222e41b86d6911307d483f81aa819f033c0114887830213ec4724885889e3fba412c1f1104921fe12592670aa521f61b6828503bd21ee38585cb07123f4a43cc0af014e1df243bc44d25c11ade02780e10d6e490243ad0210a76433a2a4c5490b12161c032802290e71a943694871a0422e22437c7070b8a4692436c6fb0de21a5a03cc10b00f121ae02191f890cf1624106856b0d0a3fcc9ba85bd0aa5162e2c5914c90cb116c5d4486186722482009c013169d217e0098b2c8b43004c2d0485d8026466242dc01314410eae00983aa830b004c0c246a980261aa20c4c0130311216600990c890a7004c81348518026458a425c0132035212600992f8908f004c985484580264d520bec01302f92106009912a9073004c9da483780263c52415c013267d20a600989549047004c597481b802630a2327c0130c9d1ffe00991cc8ff7004c89e47e98026403a3f1c01315951f0e00991268f83004c41c47b980262b3a36dc0130db51ed600990408367004c0d947b18026408a3d3c0131f9d04b6009812c8efb004c7e840238026008a2a9c0130aa51dde7f08a11275a4e6a3bac01300f62bac0774769825235fa3b3c211041a0d0c64e455188c60d420ddc419037506e60f381b889fb1c4427e44b18aa212c23b2c03127811d461a187c283df07cc0f7474b8a2a1f02397c1350ef91b5638b8b388007000c5f746c9800631f2363c00317451b0e0018cbe8cb7000c65d46578006310a2e9c00318a116760018c108b03000c5e2454f800633022a6c0031949151e0018cb68a7f000c66245378006325a297c013053242d2111c1f10445149e1da8d3e8a3f4dac22b44fd867a3a4a0cdc1eb0335134e19d905689830cdc99944b58e164c22103c33d2259020e103808289631984818448b89e24eaa244c36f1405121e0bd930288931c4474143eda1b64b9a1e3c0c71fb50e9638e915486130dbc19589c08607000c63342a7881a34e214cc2a7041a083c36e900d10b6212c181829910910c0e105820f04f50a9e446829d113a0834107900c837710342128da081d70fac3dc40c38422083c84c4079802607ec088913d23ba028c0754073802607ec061807300f2449c8bd40c3802603b46eb80c3224d05de0098308828b004c0dd406d8bca3ef2028c6090b02159401583a5009a0814167830300a21da43b387650f4e1cdc3ba8537078e48ac0368aef054e174c1f68447017e05140a181770ea110c62c4906c885f4bfc297848a885b19f43438700877306a41dbc08b22410ece2bf855d0b390ec632d8594875f073c0ea81ac875b136c27984e716fd0e361bf8ade84e3132c26286a50a11070e5428b21126106fe226829d14d5052622984451225004e0e18885111e06fc14e884704e206fc4478715002612ac1c6814918e6217c4498891112a112409491390966019c668887084e3004c252889a838b15941dd41c3a67a06fe0df889e8257195c09541b989ce4c8a0a4c1490956004a0a4c85f0026129413881c502920eb463981b907660c040e1888f112207ac44f8cb31116226c4498449176a375442088968387223c6558149075a06e4640888b113622945b781c2875b004c1d683af17ad05260e28013111e0cc42528c73112232cc44d812902924d0444f41498e2e07ac03384490a4e1fbc3a08148871b127c009437d8e322c52138c88f066222220e2c0130372223c0e2871f108e0a7444f41c5911e004c252849f0766222c44a889311363754260871710e2225c5e88fcd099a22940e18a8b190106e64478331038a004c138888f066207141d983b1171222f45f588b7037206fc46085d103d6112487287eb0f6e0fac2184271894a22fa0e2c88f066e221c44781eb00260ca415687c303a6197458f83b307622e2444b88a50d36071444d84d3217e42c444282f70712188c8cf41c5894a004a0dcc88f066206e444441bfa682004a0dcc88f03d62fac19480130cba06e458f8891114a1c2c9a083af07664714009889507622e2444b865d163e229444f85d10d3607140df8013094a226c44984d3089212d422d842f0e5e121a0dcc88f066e221a01cc65d0649008638490d0803b116c24481bd21b1004e01c88a30a9e008429f83ad00260ebc1d883b311260e340dc8c5f07721914216801d17122fe446788c70c523d2c1ff84a7023638b200ec893071a06e42a7853f077219141be842d003a)) (q (ReplayFast.packedGroup 6 0x14ba448c1fb10fb03140d7486793e63702431c341269d20fe19b8717070622d2410c2990a2e00ec3fd80b28fd314bc14a47e780be016c0d7435f86be06ba370c0370dc11b1622286c48f8b006408f46f3806a1bca3dec7bd0f8a38f42408e128f8b11ec23e8e1a8f7b218c72047b581a241ba3d2c091035d1e861fc83f70b76131a3cfc1af10a21bca3c1c9af147629241998a3e800b001443e4749800a224239cc00523011c0600288a88dff0014433458b800a162a216c00508591bf600293b28de7001455c46e7800a2df2009c00500251b6e00288e28d1b00147f14619800a49da30bc0050f79016600280588c0b00143a445af800a1f1228dc00513d114660028c6a82fb00140be4517800a3c5a28ac0050c2d140e0029374895f001493d4479800a41ea230c0051ff9106e0028618881f00143f44105800a0412202c00523051006002915a867f001484440b1800a02c2116c0051041089e00290688437001441f4215800a1b6a0efc0050f69076e0028fdc83af001438041af800a077a040c1e506e6101485240058102001420a83ff253232d2002c1db0cd600141f287a107ba326404081d715ba06bc60941db800a2bdc5f8408181020f8400241d188aa29ea040cc7f010231e42018c8e810331fc9548c8f083a2ef2037c1a916390016002806f000a2eac1ef8b9b082a2e92037c40f042a2e1a002c1d1000a0ca420086e70a2a145c27f806f07be4a34230406f83a2001404080290652075c10d87950ebe1cdc0ed8227028248ac03742278de6145437e851b20e21a5c2d585b5198d076e0eb800501021e543ae880f0ad2145c28a84010dce13fc35a81d106521bcc37e851b03b6089c0a090710cd61a5c2d586310b6a18148358cb8844f075c3ca875f0e6e15a4014822724561e0c945847917d1086e28b851508021b9c27f86b503a20014040802903ae1464649841b0ace086c3af875d0e6e203c318866b0cde12b43d0814107b648ac63a41db8c0e22720e8c1d111920cfc0ed840f177a2f5420a8bc683b7145c28a84010dce0744280833f000a232419481db0a32146c34584ad269e27c42a581dd87ea230a0e8c4010dce4a244664081810219ac0ee8b8f03ae2f6c281822d0f421a2c1ef8c21181222dc23f9378810307740e887a117b60f7c6048c13082e02020e8c0050652076c28a851903a21a34116c1dd0b2e103c040c33f176500160ee84af000a30241ef80810b5d001604081dd095e2ecc00288b3010207742578bb3000a4adc11644af8102001420086e7095e1bfc95b92a48dff00a40eb866b0d2a225232fc47f0c0e4de2257c081170e00145c5840f02ce1a548384215867e2e2a040c00501020854257833f88022e0437342158d2a4adc5f84081a5521004373865f03ba075c37f8ba118f2303c2b482150f420cfc04087e7200a1d64229921e842b1bfc9548ba103ba303c0eb83db192a013c070821504c6319237fc6ff0de6145428d87390c0216d239cc4010dce197c0ee83db07fe2e6c6048c75009e075c0708c3704291cd63ac872b247918ce29e85ac8a0730549458bda80df075c6198c930ad2089a035c02922b100160ee8c03172a00a428a851917c218cc256814100de312c0358c5d000a0f6c626922b03ae1cd43ac8794844f00a48f0400583ae1e8400282270fcd01be20086e707be197c3cf406b88021b9c9458c550c0e00a40eb85150a2e11fc0e2889d00de1e9435a8c250e72140c02781a9117e01aa319cbe12516315401481d70cd622e434583df18ba312c3038632917300a40eb88958f420cfc8ac468d82de12b20eec68d184e1e840ee903b112907760ee81ae8df3421c193468d8de61be4369840125461b9a1e4c5450c9507760ee86ff052615bc37f86f30d2a17fc843406f8052473c81b806e844f400c03741d78d1a089c1e481d68d1b089c2b581d70d1a22e481f8cd917bd089e11388b9188e2ff407d81d705921004373816713da41c45ec88b38d2a103a113c1d70a2a14641138be311661a548c2406f8052013403748b397c6075c16484010dce103c5dc81a9230d089e45d84010dce0b745ed8227081e2ecc0d488c0844f22ec16e81d7044e145428c88b30d2a12b245dc8bb035d22f613b904c91770b242b781d7045600f445d904f17ce2ec4116c42317f5075e11382c903ae317462482dd119d075e11388b91872076c37e88c5000a08bc1928fc5117a089c45c8c390c2a0b2437e81db118a001411783250586003c1608573045a1be40eb836b254209dc6278c5b08222eda462c8950ad6089c45c88c5187122e616488b905a2089c16988c71196233e60181af218a2f82463cbfd1842231c5c148cb919633641ef88cd97f62f9c20a8bf09197100437385150a2e06bc257840f185a2eca464c40125121b9a45cc2a311711efe00587be918f31744518c209183089c16488b3023922e61138c4917c6230445c88bb180923065f1822719b23122113c1d10652232446082c9118e439c0ed86fd119605bc11383231199089e46488c1118e15bc16486ff03ba089c115800f22364a7a466c68b1355232e464903b11810cae4c7832b1321232646082c9118e232416c90c517c5232646088c7059243145fe48c7835e2302462c68b2355230646288c70652076c37e80050ad61a2c44a932b1181231e46383291179) (q (ReplayFast.packedGroup 6 0x3a422d0c71f0b42478c2fd86970baa2292481c3f507ee14ec00680ba86c704f433381af06c6075a480c98d13220ce44cd435f827a0d7c7fc48fd83f6208c84d48fb8a06106c17e466d8e3619b23bfc1270efe471a47cc1d90c060a4a47bc3e5113923d603a911e91e7298c34e8a9a91df15bc81548ed8aca15a49b18e969047045441148538dea23b2051c0a310a523b62e0842a91d7145c05c413f802a04fa474c5ef0d111eb632a87ac91cf10ac0eb4005855a0012472c28f0522016c46c4257802a095a257c719095d237e46f890c91c70a1419348e1868242b246fc331125123761988a5c91b3089c11e42578016095a467c9bf0cc6154a465c3d10b2921c60f6891090770fb41f3482b90be21b2349c58b20651a267d3866f1f4519fe01e92c88cd3041482e45bb9aa2356c23f8d5488571994330855288171c6414c867f00b2217a1fec5bb03ad093e127855287c719fc34481d6827f006409f437b8d061a4c0eb4369825a224214dc1cf03b222540b7426d85321ec41d9426993fe0dec585423183ea06aa0a8c8470d2d048e0ab8161035d02a6054825320960544826901d024609a20a8c0a904a60a6c81a8041243a15bc118826d02a2412c74c85ab0b4640347f481d907c60ff444e8813085625f4840836887c7094c118829b015209b40a88e99206a01047f481d5039e06ac006904b05de156c13289b506d10a6e12980a9046209b40a88e99201a3fa42ed81d5011a0a6c01b88590176430429d86ed23964e4a14dc253015209b4825826882a30a64062829302a21f8c05d800d006e44dc881897884db02a4129803d205608c40a88293018a0f8a134c23104d220ac334840b04da3cfc14d8f24905734c41368cee8ec73f84461440b9b1a0a6c6c3426b8816362a134c26b04d233dc6dc8d6f05363662399c3b30dea0df2334cd6b04da3a6a118c2310152094c2b780bb008240ac2158d4f04da382a2adc2990e3620dc3694231846217f474c442b84d609a46ac440b81ba036469543178b220c5a1fec3fd04d609a46c143e382a22c42118c0a904a60f8c11843fd9af609b47794369a59a09b46c4427184e21402118c0a904a60da406282310152094c0768bf507ba4ca48d786cb0b6a494a1b4c3fd007a031414c904b2652413429d8151199e43e4606840b214e039c42c87a706d1102e14c8b2307ce018c7e587ff055a239a1fec03d018a4ca429c853b02a2336c66790f9181a0ff40e58b2303061dd21fec0c525fa06ba118c0a904a608c41f1c56f26510ece31f83898e321b4a118c5fd04d209ac06282311b662fd407683dd11b508c606280a90532094c01e8231214e039c994853b02a2333c42c90f90f4e30341b4c183035d08c605482532096094c1f3859306d243e41f6849f04610da69688253015200f48e4430d847a21443d381ae84af005c42c42558dea1bb434b40b189420d42054c257061a095412980a9007e176c66792d2815302c4054838884c7069c0d081ae81530da412b85db0bfe1c6c12a8ccf061a02c4129826b1a223a3c07092d30152098a1b4c2570bb617fc38d80b104ca0e2212dc4ab0cd1095e18682550162094c74c80c506d200fc12b8e6d04b60ecc724425784aa00fc062830d0162094c12b826b1c9a0ece04488dc86d30da40588389907639b21b4c25504d602c412b8e4d01120c3474c80c504a603c40fb80b900760da21c3c3db235d0da60588dcd04d63702186caab04aa00cc14c8253061a1d8c1b48255061a1d8c1c4430d870e09ac12a803301620a6412980571d32031407383dd235e0ecc04480231d1e39fc082830d1d0e10ac53e83e51d650ece1c3826b04ae02c47264387955609540588e6d04b6392404480330532094c1c383b306d30314073807525de0a4c01181830dee0da21d9c0b1119609521c4c03316350e1e12a8033053202c4736825b1c92022402b8023050a39a41298e9901ce04141ee91af061a100c733430d811216fc82c887107f9099e9c2835284cb4a141c3838913c9098e49d8389125909566b080b18532094c131825504ce09946c78eb5076602c4062830d052605441f187e286d320ac1b443e3818a0a4c37b8089226e102c792803f07c62c8c0788dd706d225e40fb92bf1c15102e04489b508150c3618680b184ce098c12a8eb504ca363c12980b11e72156c04483ff136a3cca058c2850161156e4678f24816302dc0588e0a8767099c13182531e7e237c74d88d9018a0a4c118866b0ab63f5c40083b28ab74acc0db8d3107ba3caa14dc55b05361cca46fc8d9061b099c13182551d6a09946c782530619237697e80f0861b2374142808901e207dc18648dd850a015c073840f1c1523662fe88d88163022405881a300be103a46cc26304ce3cfc79c85f504aa3ad41328d8f04a64b2401988d91a61236e8d785b491b3038449b48d792fa0d42467c03f2591232e1298e6d04b6232c724455b8ab6166a466c49f07a9232e01992c8919305640b481ae918f145c05a48c590a206ba460c0fb004522fe45f8d690aae359a45fc55d0ac636e245dc1d503b2042245cc2b30a2e008a45bc6ef0df617fa45ac6f70c421f8a459c5bb07f920861b1825089931aa4264433f85c20a0a0c3c18702bb060c01141538076054c0ae8517104202cc0ce833e915304d4084489d839e44ca44ac10d022a) (ReplayFast.packedGroup 6 0x1da451f4b1195ea110c571490192022c445b4c33d26592c465b48a76895f12bc1a445b98c7a077a1f1c5bd0b720f8a4bec07f00ae015414c835112fa2c4246bc8d7161520862de8820970346bc3b14b7d8df622425bdca8d24a92d664618b590dd646bc7f0827e8037006c0eb4b67972e46ba5acd1af1fc209fc09d90f8969f1d8c13f4207a71e081a5a4ca1303ad2ce618b828703ad2cbe27d81b08e7f1cfc53c4ae9848e2ba2596d0db20b22eea590c65d0ffd2c760d7828500712c2604a827e957b26645848a7494a346bc7f04207955a2b144cf82071579264e56e86df00fe216437d90fa8c6715143194331932629441988a6a94c70dd45314b1b963629b460c8a8296372984536837515112c565368a890716276a588c7e311231b7c56e885890ef00dc448444b95561baa0e8d2e308964b8c43b81d0961f206c21f4b0b8fc60a4a584c33d15392bde0a3864e95df118c2564aeb80ae03144214ae9846e154a56fc7a7063d2b76007907295b7164c1f649879c120b446f6448389e6120a432c71110c920ce0988832913f0b4c44f487b89ba21ea00ec4d9003923ae382898682fb07d40be486f89ba21ba339c7110ce505de061817690bb47a442e485b8532216a1d5c53b07551ee614c87b8853f02a414f42a181520a8203dc04100f51aae35588ea870309dc1c0467f84ee19fa568c1e72029218e098886291370b9444d444d889a43ba567c0a90ec92a8e25b853b07f6006429e847695170a642a94987866a3ab229ac443130d002629a800894d3136c5d74a1f86f246724b0c37f23111ffe98e87fe91fb0a6441448f581524e5a46ec2e30f7922c60d381a10e0118068dc86011415224683e90c290830b7470046df801a4142365c6cb082a2b6a365cf0707fe3c3a214c42911f91ae61a0911080e745d403944278c2a2b3a0fdd0fb13fd01ce9a0807280f329cc5228337132d01ce03c81fb026201cc45b90ad02da224215dc6df084d01e645b85fd0b461b2c5558b231d2a07ec039807911ba02ac052836906a60a6487988b10bb6051c32782770576154a1b4c323263a1e9a19fc2990ff608c215dc6b90c422d644544073a68201ca03dc2e7256214f4115407380f6084403c8073001e0064081836880f701e4108807b03f60aec15787c3015602943d3833f116e08d419242bb83f601ec2fe8079042202ac2d185a70456210415d8553049609ea214c4290826106477e484183f60cfc2fe83db046612b219fc07900f608440fd830f0bfa0cfc1a982af0f860f6c8d1433f83f60c3c1898079014a084405580e701ca23d44ff407b867e08440fd807912c203b445b85fd064a015c8798245108201ec3ff49e7950e29b419e89949083439c141433f80f20cfc1a946dd94e62a6419e899688731c1421c44c9a63a2102214cf0f1df2107c78541fba2d64d0406281fb221e204a0fdc5fd215210c4591807911ba176c4588fcb24364e842c486dd015a07ec36583df0a12132447e91bb085127062048f04933b3bcc77584151dcd23f67898efb082a3c2a475c2b506cd237655580ec916301e412390f2910327044ca4823909e0b5c73a471f9306274419b89d6861729dc5278a5f14f20c2c51f466d8e3e19b213ccfe104f11cfe46e899c8e3f287c1c5837314d119b64f28d9113ad180627884f516cd175e34e846b8e1611aa244c6d910e61402214ca9b13be29cc1c5884e871b0e34568433389122c3a0fdc74326820d420a7c77d091a0192060c709195a149203cc0a9145201e40608aa3146e0ce4511814f026222040a781fb11d610a403e88f5213a145c41140c1815228a403c814f144a0ccc39f407981822a8c0548a3711d622042fe8597029e07ec03e84a7221e23dc47a8a3300f219b44e78a23151628b2060c14f0152129c51980a914722a8c51b88eb145222040a781fb00fa128488788f51fe228bc060889d03e623f43fd89e6829f02a40a780a90bae4e5c2eb80c522ea43cc47580a90bfa165c38f8a29131628e451b8a33169a13a40fb88b119be289c32986008e3f17f4854843122ea02a49688b4c8c030d7c51745d791d602a42d585d701521294514898b1472288c5168b491465175e38f86011102175a467c8cf03ad23ae3a1917511d619b49a0835291d742a49a0820d065202a41a88b4d03ee23d406292d100f6004a0a7c14f1061167e1c2859e81df03bc00988ea91232c8c4484ad58e361b5a567c61302112b2e14c87b09577024c1fb4ab98b4e154a484c9091a7a149c2018d34956b280c55a413b8152053a051c13b01452a8e38f80a90b56053c3004a8b8e1e18b498d908c94fb140c4f84a7b821e045c0114a53822a043401149e795462aa492f89e6947704548664a219452262c1988a24897b12f427f45d78baa175c452886c940b18241d48ad49407138c55d49ff8f4e008c0d78103064d27ae1a882c705e927a64cb8a730662295a4e0ca6d0662294a4dfc1db0235238615688e0935f13ac27189da9357140c32248cb8cc6232a103c129040d268e14c885f0da517e638d85f90dee4a6a4bcc62914d925d62678a1a92e70c9419382e106a525962018da692ab1e9c0968350924314e42a2864492273aac7528ea09213149c69d4907882a100c78e42759d3e1024751426184c209d412f8d7084c3362c1308eb0920b0fe446145fb8c12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c1fd426584ca2d3219dc9a5067627044d9433b86760cdc59949cb85a6378a4d2ca4915b20cf44d249c18672272a4d6ca01135a107c4e04a019dfa3c4c2038f06903b28fc52f837914f119c640e867093ff24b4878893493df4f2440449eb815e029c26449ad9df6103477b49a98a2e02ca4c9cc9d12b5263e28185e09307176c57b497f85ee48cc17f497d821e08524bac70f21224bd24b9c03d2145259e2ed885c92b70cac8f9494d953229cc19c8a44922b3abc58289348bef17dc10c458d8d963bf42c68ef8820b259c082406b8afa01aa486c1a9016d0cbe026832e91f7464451348dd95da24e246bca33124a273c51c8a27116b448c56848b188f2154a454c56d210d224e2f280d1052922464868939067a24b2357c6af0aa50aee1f580bf057521de2c48a0e90cf10ac190485383aa0a52416cb8f058d208e0ed8e84904315bc843477585ba3baa195cb6d06551da6342867b03be140c449474d971e0b12379c453089e2532370c81b08750eb61d684e512e904160828b0d06fe2cea34fd34302ba0d92323c2dd1c6d16f6416874d0b7917ee4bf837512b516f648a8f67083a365a2d7cdc71b85141e29489eb0a0d122e2458a0a8a6b1a7c29a4591889e1114570444b9d02104474743718bf6394a1afc4750f790c56744847f1d2107ee5ba8866820b259c50040e78bca4c92072d255087901d60e98bce80270f940094055889e27d2009c05516b20a6403a810506121f0c0528013094a0394073803303b607ec18a85af16b20c2405680730c8e47cc4d689e916da113c4c8898f2022260a18ac68313fe0d220fdcb5905320c243e180e501ce07ec18a837083f72d64184868f03f60c5613b928e83f72d6414c83090f86039407381fa861304ec55f42078d52131a0fdcb8f05f901565ac803315ba01544c9811a80ab2aac0098b59006601fc02a810503f600e41848207124e2db45a14309802607ec14c8b590066224443685e30bbe22920fdc013093e0f8408281fb16b200cc03f920f0d062d64019807f00aa0d2419384750d1e2aac45887bd038507ee009844b093e0f845ac803300fe483c5558b5903f609dc43b41fb96b21a3c17e88b108ea23740e1410580262d64019805700fe129407280e700e6083403381fb015a1f0c0ed8105171e0f8424f83dd061216bc575906d235e09dc1438fe10a7215142c882f5062a10b432686cd085216d44118768862b0bd412a86971c9e1c6452089a90f790c265ac803300ae01fc07380e5041a1f0c5c781db015a019c347830906922bac13b82fc861304140ed807306860c545ff85010f7a20820fdcb590066015c03f80e501ce01cc00980a902761dd466781db020a2e3c1f081fb0b5e288437085bd271a4b7455b41fb96b200cc02b807f01ce03945c7810503b604ec667868f06be22a41a490a705f9004e1f0801283071bec42940138612004c0fd834f1202060c323cb59015a039407380730de64b745238a7513c20e0c6f94183861201cc054801312022d6407280e703f60d3c8268b6302762bac8368775199e14e42a18545171e09440c190610c8e4b747278aa68613004c0fd834f1202081e5ac803300fe015c0298b9b15ba2aac493828d04860afc96e8a5914ea0c2453241fb802607ec103807516b20a643e180e501ce029401987a7035e060c056807306a6240496e89ef1339081e0098206846724f4256420786a625f20fdc01303f62d644be80e501ce01d4039813b07ba02a4019806712022d8c14c90f90eea333c11b830d046604d40d7818325ba081a0fdc3530027004c5ac897301ca039c03a81db03f60a643e141fb96b2004c4b980e501ce01d420780ef82760a42009c97300ea03bc00981fa86e32e3c17a41fb96b20394073803305322e4c0448023171e1b8413b82f4802703bc4b9807516b20dc44b9807516b200cc0728299002604ec58040ef86a225cc5ac80ef014a0394073807500660a644aa87c3020a2e3c0fd8bc9044209dc45a41fb92e603bc03a8b5901ce039403982990f862e3c17e827b006602944aa81af07ba2ffc28f8abb030602b412388d703f61bec55f48d7846e235c31d8e390aa5235e46b87250a5219b442748d7850e23ec3598b38916b235c87c831711692ace2218ab281df25cc03a8b5901ca039c019835100e603bc5b1437185321f0c05280330ffe0abc37d82f504ee43e2134c37104d24e3a077c20d062a03ba370c2f90dc20bd2465c8cb0f6127ae35481d692e725cc5ac803300fe483c4c9c033033a068c39c497d96b200cc03f805700aa2df4192497396b200cc03f805300ae015456e897317322e6c192828d04ee090c17f82f50c2a27aa4b9cb59006601fc02b805506a22e644c9897305ca15dc4be4b9b9fd21baa5cccb5900662df24c9cb590066264a5c2c1db023d1e7e10683150f3d20865208a6d132a2a144ed8715029916f65c986870276140c55f842d20da16f429c8b8504a10d7e09d837b10420a42119c35f04650ec611b83b096cb02a45b24b9787fa0fd23b4d1f30ed12e568b2854b140d2e4e575928e971f040c07f81ae97170ff41fd4b5987c20f745558b58970f1c6434b43fd8b6e0ff200dcfbd00352e16353864c970712dc23949499706114c22289489707253c2238ae294872f2c228844f126d263616982dd1ca51da65218a45131a) (ReplayFast.packedGroup 6 0x1c4c54c4c07a0a60422602d2551655300e3538388927b24f47fc4ac98276333a554d30115922aa2476cf9d1a863ddc9ce8e8a813f027c6438415115722ac72347bb91da1eea600ceed1dea11fc7734bff841a018c0114b0d9ef6351c747939d1f45024e04983f8879314e41e448839106125a41ac2771619149e41a85271eda157c7b545278aae15647b742a78a4e0a9a588c2390aa52ace6a48d0f05aa34624c3c9871b951cb62b2872c92a71b9c0d6817b0e9a0d0416345918b222c42362c6c515662b02438cbbd1b8903a63e180e883df07bc43846558caa254a5fec9370b8a24ea5fdc1d90212032a5fcd2eb132d09862c783d484bb098412e4bf5810a43725f8c24704fd2fbe79a8fa11f3e3b6412f8eb8854f34ec1538d3497d7107c2048e26967702dc0d388c690e307c44384ac3923a2f8a501ca0309de2b0a580c0b700762cea25cc4b916012fa63d084c497cf28a451c88a71465261649a84e512751a4e349829282c7058c00947ad945228944e78a390f5a28da485c90b13091cd639a8218908f217c423805897c700ec08f4be1895619225efc2af13052f069018108918324849018ad8875b23041d64279a04209e20aec365049205724b8c15f0076055408989a892d325a44b88447167d25a6221845112d1045e08b810f13052ebe0858214965b2bfc4694b21a35e0742583c2ff1082249a45dced91e6a0b4474547e9960e0bfa14ac29511761fa21e6c3cd161d2c2e021938895cf3ddc6a18e8b0a163e7250ec8412562393a4d1d1a1108106169078184923f0a645e048c189d6247a2f1c2e3175d0ec62f183b091730d0c590489f85322c2a12fc25f113d0eae14c83aa915f0844460430d841a0c320a7c00b029d21fe10888b88187030c43f461f8e32268a1d6c8af075a2872083c1070c3e2f7a39dc00d0e752a365db8a8d1659138e48e80b722c20b1a072c0e51125134627184d115cd250e5f0844f08a2250a5f0c94108a62b025eed2b117ba04c43734bdf8a5e1f8c1484bdb828e08d437d84c897b31f9c11e484190822d4c6e082d91b9d21066f988411b7d2de603b80228eeb1dd45bc82d905b639a2300ca630c012efe8438bbe97af0fb41f34b7f8c5242ea3bacb790eea39725a9c2d705b63832167c2cf1be5248e5c782be923f13d45bf435b86b6247c4af837312452d166808cf29303333c14883af01651a7e14e937084771aac34f823b0aa525b64b68453088e2d4a4b6c981088a25b24b5c96b08a6111c5a2496b92ee11144b541fb83f6249a5eac9c7153d2eae1718baa97a3142c7d24bcf9a823a247ba850b1f2d2ec65d8834a979b09145dd46058c0a06aa5e5c1cf0525061614c924703092f260b6801280fb01f40094bc78e3a43a25e2c0e101412dfe26f8b7e9783211458c4bbfa0260a3a5dece0705a237aa4e9c9d313c52eee297828c97532ea4703432786a225541934b498a522d225dcc4a506a505de0bb9150976f436c92a8bba976b00ac67c433fa4ea0cfc2844b7397422bc250cc0a7015e008a245cb731432122a4eac36f13a92ece1bd84ac976310ac44b43ed95b60fb25d7c16719612eae0b39292975337ac1698e3687db1ee42a283ec963307540e781aa93f70a3c3dc828d0df61bdc29780fb1631271629782908f8b1f1408f87a701f60c9a199d28304920fea067c0cf138a27ec199438d9e6e34ac734850b1e4d033e4fd838d1389015602a89f68197032c0674ba5971e185a2e4c6ef0b912e8e8ec8350912f225c1a5498d931a3b125d0c1a5033e06ba3e2c00d0f892e6e7ae8f9708fe3e925ccc6ed2691232e37b88ca96d7005c9364ae58a2a418a531c4f109de279250dc4ef09e2135c50d46f988561be2268c4d115c9122e5b9848a91071bbc5b5461b9536298c5394367a50624641b383650c36220a50cc4d709e228625c9cf951f4211fc7ad4b7d95de0d4250eca1d09b22862578c00b18c1138e27184d715e12dd63ae878d072900be0178d64931b263499c4b6b8dea1bec4674b638682004a595cfcb1775191e3238e068de71bcc59546478c8e37125acc2ad11c21bd41b34b4d8ff6419259dc1a3118d2ce651e89d106e628fa599ce451c7611fc70b4b0d801e006466980ba95b31aa4265401b803612ac56c4ab7956e2222582c19f0a5e048a580c48f03ad2bae4eb809b12592b7656e912095c3347c06c8d7a859f38341678de495772b8455d426b8f621b4a06ec26b01ba038467748fd8e3623f42ff4ae182262ada56cc01b15c22bac3c1824d00362b64039829915ba058489087fb033a3ee48004aed88564442575c8b722212b8600d8ad9021a04544b34add82c2055c28b4ad9803622747f44abb8226222255bc0af014e1e960969064811b02343d246af88021aba507c4171c69006e8ba8a0f1816006a360d05d27191afe3608f1b0d7e3c4a553c93b125a0dd44954a0f8b56006a46fc8df1259282e3de888094033c7c79684091e71006e00d881308de12b200dc01b0bf927be4f7923c91a706a489045d5925a306449a4265925a24d45b5893a8037093413285a30b4e0f6c45b82990852163404584ad003621e424b9165096e175441884fe8037022c45b85090e363fb400d42659d2a169c2d180a9133a28a44e0871b04ca28e41c283751446289c46991b1210216324e0c13b0bfd26ce37a84c8934b)) (q (ReplayFast.packedGroup 6 0x103476a45c18b8216662cc904f1d99170e2e18d788b830bb46f8459b87ae3b422cccee50a93105476f45358a6a0e3c1c58a3e8a6b27441c289d6852b1c6c37541dd8dde225a0d9c69d06fe2dc201ac20903ba0a5401a88ac82f3075c2169177036500d601a81dd02f20824214858d09f61b3480c902922ee1774216429583ba0a54104824c87a3140c8b64295814e08240ee8efd0d9610a427d8a10833f17f45904035806a02b46658035221605ec2c28b87095a05e40fb86d9033e21f40ec854923d500d61e8910b02f616145c384ad052a1c6c80b86d903ba05e410485350069161e16780e59396380201ac3e70a92125c80580e50de637e401a91f881cb393c72b907d01ca07422a4c29903a607340ec88790c0914d61e5848d03a23c2477c8f1108fe252c3ba8df91962395a1e8d10b02f616145c384ad052a1c6c80b81dd02f208247fc893d12320f2c1ee8cd103a23c2477c8f1108fe252c3ba8cb11bf10a5672d86d3202e1b640ee82090b1a30ac45941dd82f207744ad421b8d4644ba0eec179120205ec14c87190cba1a5c31e81dd0d9a1ec411b865d13d63f0c01c41dd82f61c6432e86970c6e18f414c87e303ad05e62a481dd02f20be436686cf02f61ccc104910b095a3fe414a8fcb04360f9a14ad10b0a9205ec39984ad03ba05e417c86cd0d9e0bd410f82210532216c0eb88cf091e091c14a41798a9213ec0ee817b0e6608248858179042638e417f863b0d9e1b34256858707a20a6442d88cf048e0a042e0889320510f4646c801723520b1a0bcc54909f624640ee817907a20ba46df43d183ba05ec1048e5b16064e3412680ad038505e62a484fb123207740bd873304120a6488588130dba279c15682af0b32088410f82e90b0a2ccc256823308de0f4409e935d17fe09ac88980a70e0607bc478866f1526299c53f81790a69166617f86cf0d9a161e256866710b6075a2a4c1dd0362029c057915f02f61ccc1048549002e1ffc2c3454983ba06c4057875502f61ccc104842915ee204a0eec17b0e6608240ee915f0a9225f44f58587902610a22a4c82303bb07740d48bf083bb06a4885817b04121ccc27d801303b9121606590fe83bb12b41f383cb03b908261048c2f0ae230ca21dc61505d62f7494943b397421b62104d07904120a0a15dc51b03ea12b2104c6d9099a41e42c290171cb60ed40bd825322161ad405681a918663fd42aa853b20320ecc2fc83d707c210ec0e88647041212b4238866b179e37146818029043a1d74407936717a23df2104c0ad03a2191c04b829904a6121424f8879092e246417e8a49057615247468e811d1e343c1b88e7d1ca616641d485b123fa08243a945499a0600a42a49152857707444a78ae315e62bd44d381e9057515263948e33005216648fe8f7d1ef63dc45028ece88ef396c58143b3853202bc053812d202e30cc29d90190aaa1b6483c8e5b02f617e41d983e108ee098c142827a88ef1b640d480ad221607440bd8e331ba6340c8c7859a87670f5c21d417b876605ec8b583df015e11dc05381a90eaa1a2c33d856b0b5a161c843880722be40ec4f882f10226132437390210a911b9e14c80cb08822c9413d467b821e27c20bdd16b076602bc23b856b014e0a643458807202616b484388b107ca2f940bd8bcb035916163778c7688ef11dc1d986d9035245ac0568849202e201c80c86331cb60f7c88584a107b611c421d81d10386341c59a44778766396c8b5847704f615bc22e828f18762efa2a4c81306a2163223bc3b30db206a480b80ad22d6442c13b9255109210f40e88647124e0f6c17f82fd04660d421d9c3b30ade0a0a1d9c28307ca30d403a8b1922d60ecc0fa90650dce42148df86950b5a421c31985850a9220cc10f834a876745ac23b83b30b0e09b42d64477986a45ac14c90a3001e19ec23b85870b5a1ec41c4467ba2d627c433d81b10d9a1b3c14c81d708f24e9442f447788ee212638c829910921b4a23bc075165e45ac88585ad0c66161423b9376876730d403a8b2f22d6442c5d18919076616b42c29376974745ac5d19087187716241364ba3836201d48b58c3905f230ec5d185ac98771a5417c4c398d9e1b3431f8c3788f216b261ad03b22d6431472d810f00820ecc843885c87670a6442483b291631b3c3668503116130ce05790cc985f41e41414c2d9d2a420a5f5d01904fd05ee0ea817b0a9117de2b185f696eb4ebc5f58e15081a383a5b5cde90812379a459d0db0522023c45948238db20bcc14140a38532028c7e147fd873a2dd23f0cd1b1a2e1af468e47d78a7a14e45b5926882eb05d486f45b9841a16e2226c1a910450fae1f5844c8383194c34d845b23a61f5c3ec87e10ffa070486c4c298e86004c07640f18e86004c078401f8022007c08f4c27a63a0c8430a85529327264c4804c1f9ebe3d342068f5a8db7107c60f420184021b6a612c5990c610c4e0eb83130df93086014921097cf4b5c5f349cf8152273a60ec1d517f5306e0f1809b03252afe0929387157d2d563778b54982b04ec4e24c1382663f8259acf591f3210247bf4a0989ba2d845044ac7958e2ab2455cc6f0bde22aa560c5f5166919a62488668933f1d0c039899f15822b147328aac98231a2c4f84ab5890238c24f8c63313e1280e5018ab497630a1c5d84c0fa6fa39ca604cb31153a) (ReplayFast.packedGroup 6 0xc2e08d840320f23a3208dcf8316260a2c20c8f8d0616046c714476987a645ca08dc1a90a1206a401f85990a56046c4df80c5248d0c2e589830b0ed20f1c039873f03fe16d23b4d2071cb50c2e2018b13240e396c01f8b030ed20824885830a8ed300fc92380b327a20744253811b1c510a2e145841d12c90a2e1458db08ea7083c3f1417589b605d236dc4150db51ace38e86b28043139401041ef97f214740f745078a0e142239dc56b0ed1007e00f87c48e6b1a2c4c746af8846283a108c2990d5d041e10881068da30cd43bf43339fbe0cca135c29904d51aee1078ae88d671a9436841ed812e088a010c1ed0041023612888f90119197e36c90cb109d174620a841307fe3e3a0f0c1e103c60794488455d83fe1cfa29ac53514f2292c1c189e48a171cec45743cf815228b21dbc0291a050b0e71b8e470586105470d42c387be0b0c1f08d0a861702d49e881d085870c2c72282c31ab600fc05483d71c42204495d8dce85870b0c72343578aea433a198c3df0bf90c2e0708e36860f00c42ae80a90e690c1602780291842086441e850b0bf207a43ab870d24624f32161c41d1c6d01362ae8029009a4c4495a875908a64b12145c4111f0508ee907805b00be098a10dc8d3121a00ec0d4859915fd060e309866880f701ec05b829900f6060c0d1819d108a043c173803b0436103c60a421b8fce1f743bd885c830701ec826415783521b620a7c5df0435033e345864880f70a6406782ed04420b9c0a7815704ee01ec01d83b70f56060a100d087100e219a0aecfdf047626c20abc03b014e25f456f414f819e0b9c11082ed059201ec009903b0ea609dc14c803b029e080486d815d0cda2f540ab828b1a66237c0708f3a85170a2c1618f3d0b8a3572161c6bb1a62237c0708f388517422c26690d318c60a2c3f08ec30cbe3b1a145cb431846237c6ae8331053a1c1c28985d1017e293c52f89d707360c14183869d20ea0d5c4b041578d7e434c1dc8ee8829f033c03d875312fa053a067c07b20761d4c067815703521b641a4895b0d7e2f520abc07b128d033e827807b019e055c4808947035210a20abc0cf00f6197401d929315fe0da2067c07b06a6197422e853d0a7640ec13b829900764a4c08e8be323f22bfc3e281a9033a068c64881db0db2436c1458be90d660dea03dc167019e0b9c01d80fb04ee01ec22e853d0586048401d80a723622ebc4d940cf8076033c851811315b9033e255815702c2145c0a9903b0ea609dc14c803b012e42ec0ae80cf0fb6048c0ed828d052205c40ce8023046a396c1e787830616249c388819113a51f6e81d88950a5e413c49380fd0386300431683391e8648247a0415d82ba033433d40cfa07609dc01d87db051a2eec14788950216396c06747db807620223a9c7db0ea600ec0a988231012006a411d04f0aea28ea404cbaf0b311d4e3ed88090bfa15bc22e801312fa1d4a404c27717ea44823edc1671146302c90a4753a0f2006a0bcc6ef0dea1bec0bc418383060da235fc6bf1dea3bbc35d8ef28e7f03140784703807e4b0a221c7031282110c49f4703888e114455846e7807a0bfa372c96f21791b763a183528dab1b742278abc8c6b349c16a8d148acb159431a442ba53e21021f6c23d0a8a20b20dcd0b303710e06933842a829f0fb41c086eb044240ec02089fb04860914816820105da0b9c10583ab10ce2d0c00981c30dca043c422885d0f1e008c37d86f70c421b9c8ca81d10c361b5464f814f14a91b9e8ca8ae1130a07444ff46e5802619b4570826487db0e043758221207601044fd8243040208fc17682e704160eac433881307da1bac110903b008227ec81682ed021e217443683df0d970f6c5c043ed8e7e2d0c61188df0c02357414e89d712c2297a1c0c6eb04420bb4173820b0756219c1c084a510250e063758221207601044fd8243048a40b4100801305ce0bb410581c30702217408780fd0cda30041ef83ec87031bec37b87e30512188407e9331004645f40a7928684031bac17680350d9608048ca83811fc241e446142018d960104176903b0f562bc499885850ffe1b6408d80f901ee3f2c142849703b614ac10046cb80821bac3d586e48cf7459c83343cf8dd6088486983ce87db17f457d80dd126d0f3e0b08157094208840898743053219ec52983e707da0f3c1c087628cf7145c046827e8c0b18fc42487328b8318fc244c7190911166e17f82f7007624340d48743237916663a1816102ae26a22b4c0a910791526935923d24de47f43ed922a87b302a4070883c85432b3c94e875682c715a477185c11dca166472a85691dc6157405482a11da217e468e8edf248220246f8876102c6393c10b42a18a920a8476f80e107b234722a4c5491d990a862cc8e550ad23b8c054859b1d9a1d943ad876f054217062fa8ede8b37166c1f08d1c8b37166472a85691dc602a4408859a8ad30f9468e85c10b323954054856907b63b7c76880e1259d17e62ae89ee8bbb19745c345c187be3b322ccc5c10b31170e1ce892c8963082c110821f048a12c457445c19dca170c2e08743002602a40398ee51dbe2c8c2f88a35015a09dc1b2939f1d91170601e85c10bba088413b82f913f6170417c86050bf23472302c15320f917e67648ec1073a24b40708ede8bbb170417c803d1dca02d4486808b1dc2))) (q (q (ReplayFast.packedGroup 6 0x1b1c1eb91fd0a6d11f62a7853f08fa12042a386c900061ebe83c859d0f5e0f8436347af87be1b0c01490d30a7a0f5c831853709420f0c43587af05922b5a1e2c54f08461b241ef83e120f21b0c363859d07ae14541e285368a2b09cc67144b98a2a2b9425c907689f31b1c2898511279508660548218860f17bc183447188e2417427c9246901715ac34585ac901302a451148039a4a348c20e8cec87b3013c1ec461b8c3619223fdcb9108e1046e08d8fa28fc33f0409147d78dee284c7ed47c5853214bc122812d035d1dce1e781c28b8310cc5ac80c311c113ae35d8350879f0f3c53684eb0aba2a0a275c51d018a1d0c00991eb0ee6276c4ca81eb00e62a1438a844f09d64ee43f687f7102e1e641d189e711020cdc52085c11512171443781b315022234530477393b60e0c58a8373148205dc530473980fa4b4237fc707222d186e4f8871b14f917860e981590e710d860ce8a7b03461d22128cf351e5e100c79e420f850e1bfa0c1c2eb07dd05be0c180890e864484255818302de09dc32487e90ae2083c0fe85090c02090c3368f3d1e42105479a420f82de09dc32487e90a7a0bd40c1820f001e00cc84f8cc8841f1d0c9a2418382de09dc0c18be105ea185425585e1041e02bc04487a500ce04b40fa8743012e090c253807707ba17f4011867b235e2eb405e81d1099a381c604861b04462a9a0c1c11317c105be5f084ab011205bc926825082df1d0c33f820f011202dc21287fb05ea0d840fa9193016a00cc84f8921047a22740b78183094e2c94939476b801a4812355c0730b691006056876b08021dcc3e244018ed602b40528277043e088410587d70fc21aac20047e18e861f84062928f15e2210a3f0c74304161f8417c863908011f86174920120f2282a3ebc0070cba22e43e7c23509911f1625285088ee71dac00386048ed7082c1108277000e087c052874310261e9c4ec84018fc643e20aec277043e0884003820b055a0572127cf0b1f422b9c3378f9c8423176c20085a70b46093c1084637801a18da3b0c63b0c86154a396c11d055119ee0fa88c48c6f00645e641b98e2606e20c8c63f0c6e18f435d8348829b48d40a681bd00ce3ecc0c8465f894e004a318c4a108e917c6003904e842b068c592828503b608522f3c0070fae08aa206c2c91186179c7af8f4d1c2210342038f5a8bcf0efc2038e23081238d2203c0fb13d90efe36d8f85080e3e7a17ec8bb10e2197c73a82d11d96107c76e42f985f20bf2154c5b31c060efc70385971c1617bc15485e719fa03840e245e78b660f8470142a98552380c2d9c7cf1c150aa615483bf87be3822154ce0b05521d8470242a99c160aa46a7841d1c0d0aa615480a5015616cc1fc853b077d16ce7058e070832382c70385ed055202b404b874300e601f488a898914ea278454b81990e2e4ae2154c07d1c16381c0768ff11646100c20a8e051c06484c93288748107182404182a885970b5c1658dbc81d7137c075457584860d940ea867a891b09049ad828285f3001c17c441782363daa209c66f058507860f08c2312150d9e4d0874312890d5e30991fa844f1b34367822686ab123491d42ef81523a447d38d491f4a3df42f785f885db2f841a942e180e61d0c4cc4069891a01a2155cb7b20b107162fe893681e700f413b91c880d32e0c00c80688173259c0e1408381e6008a03fc07d00fd011639681c4800f0bb45e480071a12011471a8e0b05c217f4054918f01c228d449b80c5222629d433d9370808b15bc00382ef05da0b0c170820b17921a541ed83df1c3234246f78e0b1c6a0ffc20b84131c56356471f803d205e23bc6f0833301c20d540228633100e408460b920b17f62c3a022c0730ab625744ac862912bd001e022842305da001c02284151aa5011602282ed000e41e46a84045a0f20bb420e8e10800f001c2ba8fb4800f0aac17782ed0586011405482e10592020c2b7902f16d602e42d986090d7a157c003880b102a4edc31885e70cd62efa05ccddb08123762041c2ab007a0bbc17682c3008a1af405482e102362dac0418277011240b405c853b181a46b451c40838c121af42af82c906ae383c6ec880306aa001c041880b102a30949db4357859210246ed85b3000e202c2f793b6800f1dac3b88609000d0aae01e82ef05da0b0c02286bd05c2022c83c87e106ae0aac36c88090f7a0d9c3e285f10ee601cc05983af21b91f1655a8e108ee72c5c1aa87c485570aac04584b714210aae17087e106ae41e417782ed0586011435e80a90592208c2d9825f06aa0aac71784151c250aae161855f1a0e0aac2f88d4d0ee5208e83c8dd9082a3772404c25f0f8b377c20f8dd886af0bb417090791bce10546f5404585da01143e28e050f9e0d5c70147e184ee16fc5bd8c0c8f9f105470347c585da1d862018e06808b0bb402287611c05011617680450aea353c20883bf1c091d8617684231a9d0ede1db8dc48d8b0d0c01c45cb83862dfc5ea430b95464334006800f172908762b187cf0f8e1d8440a85cb04390a2e36280730885032e04780cb07f1046e145811b0812100c7ae87c50616158c08d8403007e0f841eb8d451ef2013c71981a90b321f763d590068fb702cc12080b68b97172c9b947c58236100c2068f9c8617046c201840906163d723bfc57305d24a423bdc4fb1231) (ReplayFast.packedGroup 6 0x68444e805307ba008c2fe858d0942414c5db810903a210346078a010ffa085a07ac06f006a07d402d82990ae640ec55b908523e200dc87b863b110e46b450887e310b2053c2438835175a154c11387b880df01bc003805b0ae603d436686cf053240f422e827f163206440af864b207e45dc5d8850283231514113889e80df016c07a86cd0d9e13ec14c8283048202bc0d481a100de064429c85430a8a102c02c878f12aa40fc3318c06832305ec07a8283034206a4057827b0482016c36686cf0e720a64885815f12aa098c8d48a17048e14bc1448a43084e154c321831310e2249a0afc3e30c3d01be07a8283034e02bc13d824100b61ce4113823b00dd03d602d80f5044608cc02b83530446016c07a823300ae064413d4057850602bc13d817b04122d040af87551606094c39c8299221605040fa8baf025a0ebc0d6867b0302012402b806324aa110473a81d1184234f2119c573207a11740d8422381ea070e0bd87551606082402d8739221646a41479195052639441d78277042a4ab40e887b3077e0bf42688f5a82bf029c584842081eb016c31d864305e20ebc44f8007050602bc02d82f117ca0ebc13d86430c760a6407a867b048e2c4207ac6430c7e18ec27540bb915e0da2046d0db0eed01be142830c80b7023402d806f006a0d241a9838902be05ec35386a10db2396c23b87390532442c07a80a7015e06840d387a7035e03440e880bb051e2fb45d48926817719fc05d40f5841203d20afc5850db2055c0d2828304fe01045c2812f850a007a037c06f0222042c2978e5b076604bc327406f84121b6472d806f01eb2c6413f8c2b1fb61d8a037c06f1cb61b640bd847700b61ce488580af0342186407a88bd02be034414781d10bce2ea20afc05b0e7205ec23b892681eb1ce40bd847700b6442c05dc9271486191a037d0170b0a396c36c81f5210a05ec23b805b0e720a648858b87156e01bc8df8283006e2162037c299156e019c266809703420f7446480bd00de2edc0e8406f924e42ec6fc8b3106722534111892c80b70a6402d806f011a00d408981f5269a2aec84291bf043e2de2046c0bb08ee023205dc55b011b1ce4375406f985a016c003873905061baa02dc7390176016c037815705f21b640d380f50e361ce472d85850cee11dc20d822d02f6023427140f582ae0be436c877b034e0684037800700b61ce48858e5b0b0a1bac104817b04f61eec71c80f503860e24353815f1059070e02d806f02ae0be436c81a1034e1ce488580070dd609ec104817b1c7203d43dd80a70b0a396c3bd829912aa098c0afc2851486094c14c82470aa615e42ca81c307ba37442d78d05076e0cba07ac545056e09b43e2835080df055c39c82ff1cb619fc14882ff20f20be436c877b09f61ce433f8e5b00b6442c0ec8085167605ec23b8733051e284459581d1038642ec5cd8df911d24b9202dc29900de03d40af805b05f20abc297405b810a06a453d85c900b613220afc06f053221141a1834101ea01bc04281cf03aa0a6488582f9035a0abc27d802300ba08ca07ac739017702bc47e86ea80df057c037803b0dcd01be14c80f502be0bac88582cd00de04f436c81a90b360be425680bb0ade0c6c1be42eb806a02bc166c1310cf5057e0ab82f9062201ba07ac13900df098c36c4069815228ca001cdb10bde36ca000c0010a6e0c2c037859d0ba60f5c36480f50006151c23d876d05ae0c0a001c00300d103d61eb86c90616167403785d300d203d42a3800386ae000a07ac00305d60b343ca87cd01e901be03783d70d9101be001830b0b3a057c034816706ae2d94037854708f6196a185c003207601a20a9c74302a50556631874311a50006185800102be1b242a381550a76153c204854d083e482c32d41558002151c18586c902aa057c1e0865b0a9e102441183bb0a990f0620f854e877701a4309815f138612dc916920b0ed213fc24786cf07f9055603480010a8e184c18586c90782057c1f3868b2406153c204854d083e022c32d84b702aa48b2000c30b00021b22185c069240e057a000c00108f60c2c1e180f48617000c175c15f00d2195c32d82eb080d0006000879d0e520c2a000c50f0a220f0c2338465000214c41dd43c38f921ea4185c3c309f20f94361421d894e489a0c1c43b0305057e1e2858081eb183407a846882ab123c3678b8a820302cc0aa815f0a2d01a61e2853f0a9e16042af847d00d204042a38003007606a42cc8c62820311fc3648003007e41e41f083d70352167436385370b32013c3ee40698a9e14fc03486c90202151c67287c7102a181c83c859d105e0c0a080c47d078a160403486c9007e144c28785110a1a0c2c866854102022cfc5af8b5708da1212080c0690d9211f41e285810a2614440808499167904067fa84990ff6417423884bb020207fc634406988fa14fc2a783c50b0216dc2ce821d0a8e01a441984090a9a482c2a59247140d01a6204854d096e40a4034851e843b00c4672821d05ba0c0a2dbc47d078a16042a7853f0f5e1b1c01585b70f96151a2dbc833007a1024079854d0116482c05985b721f120ce0d480028f5f1ebc0014823881215340c2c07d03091ebe1e2858100fa01ea23ec54f0cb611f420f86c888fb000c32d847d0a9e14fc1ef86c310461ebc2a348238a2233943e483e10f52)) (q (ReplayFast.packedGroup 6 0x2bfc13e42c78b122852157c2af12ae03646ba82d51abd0abe31a8d0c819f162402f823d06320b2430182af218a033c72742af8b12017c11e83190592180c2c3824f0bb63042127c589041a1cec30d40cf8b12285408e8057019d08ce0c88290840b00c45da410f8506053205cc03310fd01ae01f83e101d901962628b990985016e376852c807f0f840ad806b021e129c0fc80570172016c1ef9079094a019401f8eb707ae3ed429685550dde1bc4054814d0b96029c1ae8e631a4e3c041828f18833f25f4422829282b701ac08780b92289043e83c8065078102e602d83df20f2019401f8eb70bfa02e2035c06507be01ac2fe805b20f200fc75b80b9878206a4583406b87be17f483c806500d61c0c1298b9d00ae0f5c02d803f1d6e0f7c5218407049d01ae83c83d700ca016c1ef8311007e3adc05c806b016616643d5406b80ae101c2058f0b1f3a3ddc7458d431f4219bc03540b98db2101c7184065a0f21d0c02d803f1d6e0f7c0328057271210241d489010bba256a032c14d045201cc1eb88db015a094c02d83df007e3adc11483d7080e1424127405b80b608a402d8065017204bc28440b980b600fc05c8eb70e861a940878e5b079d043e01f805b01721a9402b8fb50a762c8c75b85f10e860f5c092845706f640841a884cb26622afa032c03f1d6e1b6408780b9007e016c3a183d71646056c99880730c0246bc032415b898e131437b808b08ae1e82087c12f00b502e602d83d707be00fc75b85f10172043c0ad873f03ee147c0cf86d90759067e164807301a616d4476415b8a02015c27f410f8aba016a05cc05b0e862ee402d83d7021e015c2048501091602e2087c05b021e04be056814c821f0f5c02d851f00e6043c2da8505081238c2087c739075902e628f807300cb16d4718405b8be200fc1ef83d701720f0402d8167094e07d446382530bfa290c7198dc5231e340c2fc8e1c80b717c41e080b9007e3adc1ef83d700b612943418065033a068c58081af04f6056c087812f0691056e3e0815a80cb19ac2f883c1007e019446382530bfa015c0cf838d17aa0bbc35e8e3480cb17c41e08057034e0534129819f0cd6101c573405b87be17f42f883c100ae02e414c8329007e3adc1eb835106a6016c13382f9055e0ab40ad81cf03f201945218a1901522f9a0adc2990a2e008c066806480b706740d1810f00b502e62f883c100ae056c0ec81cd007e3adc1ef83d71f6a14e429e8cdb0172113411981d9039a19a40ad8299040a2ee493986f7052508160ec81cd0cd2056c16382f917120ab427f8499094a04fc4aa40b980ae07640e6829917ca076c1198fb7017212944aa80a7029902e648a840701723a9c7cf8f811f3a08147d0440da38a3102205c98d17561dd2204c03f0b320472188c91517a6290a163c2ff05f22e3c18882c6880f2dbc54d84ef15050f8e16e82c2879f12bc1a943c595422a644538a7687870a6c14943c1807e1f6a1dfc47505f10eee1758876829305244dd8447122d0af600390a2856f0af415b834a87370adc17c435d9202204c0a387fe82bf05cc0af878906b90e5e1cd839707322be21dbc00705050ece6a98e11084638d2013c0271e350ea66fc83b31bea0f7c1d983a91be90ece20a8dfe875f18dc4da425b8942096a1d4c3a907c233ea1d4c0a91bfa37e42fa83d71bee17e483c8dbe865f047416143098c5e0b0a14ac173104d0536054829500e628d414a83cf075209a4054814d093e28bc0948715052a0cbc034874300263fc496889cf107e37542598a23144e1d445104269815228a20a6c32f00d2053422780a9052a01cc51a414d852a01cc19780a90e864e5c1d48309075e267c5568ac50e221cfc0548073155a072c0fb89cf158e09a40a6919110110ebe1d48309052a0cbc03480a90e864e5c3899391015228a414a832f0e864e5c1d4801325a22c8c4e78ba7029a0dcc47d8a2287530a543a180a913150c2614a832f00d20c2411780a906ae1e045124357815228da197c55d052b1bac054829513821c8c22186eb06370e1c2fe4295865e0f9437589c10e460a5474a88b726820cbc2cb80a9145228dc51c8a3322861fbc3fb881f0f3211243cd8a2514460c6c470886311ad0cbe2fe86ea863728a451b898b174e28cc732932125ad0b362fe81178532015c194801307be006c08b85ab1026240418d832f0442087c11a898310a204d415782cc865f0ca42d589010636204c08b801307be011c5ef82f4863716ac47a41178b562404409811711e90c4e4be8282861b04a493f430b8d9a1b3c0eb430388ea11bc805420581520ea42ac857f040a17bc8ea85b1100220143fc880d0c4e173217ecb531b910ad615a82f885d708d445c42b985722862166cbc105f108ce0458b252441040601d8101128d089e20f84151d15088e0148cfe808f02bc0234217877e307a104c31d035d07260e081c3a2321baa0e0cb390382275c1bb8a5e83830e0c4ea41a19d6e003c91d419185321f8a02bc0570e721bac14a9000800300040e040d5800203520afc0010391053e0008726821317441df40f5810a03ba037c63b0c86206a02dc52f035d015e07a806f006a07d414180af00b61d5402b81c3175a217202dc739053203d414180af00de00d4120812d04f605ec1048b4104a6016c88586b5031e13ec61582630352) (q (ReplayFast.packedGroup 6 0x114634589211015101e07d929501960482169c60905a61af42b244058c461b4a167cb330b5e4dec6e840e581ca0b3a043c1e30136021a1ffca01120e3ccc1ff8f24864f0c9c02b8327080a101c228846109de339c5ea4461864e101c2288ce70ee511462288a8909ae2a52228c4ef09ba2a02202c739064d0d362528102864f0b5453189db09ea2a2216ac9af05aa13c454182d509be13c41d28a8085ab276c26b89dd135e0e944ef424f853a275a0bac1750dc60c320f6c329059a05760658ab682af0d040ae8ccc827f02f40f68b18825f01cc1708a7513c2234454f4113849e240205ac8070df1028e06580b506a6032c0518aff1591028e05a80a3019612b40d481a30a5a1bbc01d8bab0532067453d87e7064d02d609784a5033a068c34780b5014e055c01d8bab01460a640d480cb02260d843a491f9170a03449928be9119a0b5485f9048822706740d184050d2a03f601f83e6816b032c051803b158602d45808343027d028e0d4819d034603f4051887c81fb01ec01d8bab00ae0b6407e8299035206740d180cb0932127c1a68845035e1df424a849101122a3401f90dd02250d364de834c822707447258a0317262fba07ec0ad00f6068c0ce829910f206bc065803b093e2eac13d80fd0226199c422834c81fb068c0ce829910f206bc01d80fd0a5d044e24f81a3033a0a6443c81af014e032c24b828506c2118c1a7410ba11e148a065c10b0196044613d814c8217032c0a6810b022207d43e2819d0505032e0858111160a0444089822b0a761d0c03d904f02160a6421080cb0fc1102614c85a0879b1c64204417d82fa23821e2cbaf08c90e060058bda86ff07342f04215842a4162072c13501c9028e0e680a2837b14e40de422380fa1c0210cc029043100c6018822286af15c433c42b984c6254a12dd0f91301000626c800084af2d1c460423185320e02108c56b1161079e1948992827b001c09e40a383b2028a0dec545079906ce3a1897082b30ab418f4119a1b630148ca4103820602e685d80b90aba2a62081c0b922ea2a6205cc159153a113c05c89e302062a8408c8a6702b22a7434e837f03ce051a0acc0b913c60464533817302062a841bf870900e6209c49c4119820602e40d98073042224e2081c159217606f41188a370172278c3a18a7704ae004c0bb857520b629241a9810322060e0c08c8df284af1d0c19489011026092e58f80c3a746199433080c28463056496c41bd950e299c05c89e31baa29da0acc0b913c62a1c273835714ee079c85587ed0e8e0564524932314ce176c8a8415986ae056453b80b913c61c5c0398939114220a458181bd14ce0dcc14a41bd905228ac230817d0b46096a0bec6650b8105661ab807312721c6c05c89e31142266c53b8a871baa20fc5338a490cee1a9c414864301c6204c9d1824b11cd038e38b908d09ce079c86380d9029502e60a680b901c5051e274931281c7444c85d40b988a2015c55088a100e606f449c8a7703e20f143f587f10f0a1cf42ed846d114e0b340fa80b914921e0c0a3813102fa038c533857505722062071ca1f150d02e60fa88a102262aec033825702b202e4533869d171a44ec0718230817315d405c881888db29dc55088a116ba0e142ba914914920acc0668a19123d11462368451127111b6039844f15390f16384884c837b01cc49c81f100ae2a84384845109d214943fb87990a3a0ca453b83c523da2d740a68a490aea090c2ed800716b60acc05789c482971fbc3f687410e8e052c0de81928423053406990bb1142090c86e81d50e9e452c1088f54836742ec2ae8a9d1542171454e89e314ee2a8454c829d12721d0c4cd838b03ca113c4dc88a703662a4c5b48813111a299a234c7bf079e142a233ca1b14122832232c0af12fa068c5c2445d82fe0ab485f43cb8796113640d84568893150c1fe8ad8888f0cdc56944439b5a3a245e782731f3111064b985fc810f171437f408580fa4d6c36f8085010e232216bc2d70b6510ee8e08b69134e0ce44e6442783c21dcc5ea841f084e275c4f0829d1235109e2798960883f24ac52f829d14c90f3e02083ce88370764471440f8b7e230a205ca5714ba1e2c52644098c7a211a1e7c03b050500be2d18ab8805b00bc018802d1b2500be0178e72875b018c466439b9a4a34841c6c4151a450dee2b78c3686bb2bdc7e5431d8e9e090c4294319952e29d49cf8aa4862315c43254305955217ca17dca5104b10bbe3f4864885b3059c178811d00ae494216ac16717650b1e04d89ce849f00e44ad4201823a0ea209ec235096104d616c82c2823f07542978427073503a636281390e5e033e3e18aae8047017c9c08319026a04f416380e90402047c01180cf0c0616242d688a90c6615bc36082fb1481080602f8589047a04f48ba84ac81d316ac08f802300be162411e831905f208340e681d900be05341f28589047a04d407480cf124d047e1ef805f2702047c2b5868b0bb6421a08fc11f04020c64011860305ea093a100c56b0d0a04d40a681d9210e260c86e800d007a091c1c38904823f0c740eb8589041a15ac3d887348047017c301802303b2073486e840f07be0932011c02301ef00ec020810e8047180c02f82c701ee162411e8319041a008c16a82010d16047c177824515fe09fa177c6e905ed0b562b7814d048a) (ReplayFast.packedGroup 6 0x7ea0acc5a90db9008e29d856f0506055c36c85850ada008c9c08b67047609e43a1895b0b19008e29e853b041a0c8c8568023111e24020abc5851cb6055c2b6856f0a7a05ec91f846510620a0c120823502b20b1480492b1248e1d0c2d48901271a1dca0acd387079e1ffa0abc56f2231051644e8290827f04740b081da825f162450a8117004504ae48d893509da24ea061c305065d020630c835080cf074410b400580ce00144cc8a85025629640938081148e0cb46458a97018624dc0f488eb069904ae0338a850102291c31780051332030c49b81e9025e29d438591b7066e1e4c3bc82df054604ac081835307223fe4547412b894a04aa097c0670102291c1c28a748257019c5428081148e00144cc8a9700421fdc3cc91b714e9038e317869d06f221a2040c14d0102296409580e3020504ae0028081025629d46ae8067000a266454280c3126e07a43fa87970fe600842528a96810304ac0338005150a04bc54b84e514ea2a941948abd0102278432e8441027e0a0c13f821f048a22e209fc0af014e22e2097c12b000a04fc5328327025e019c53a80c3126e00144cc81e9150a1fd43c88817096a0d3209fc08108ba2782097c4a5157904ae0338a7506ea299404089e10aea452488c82b3043e14ba071c067018624dc002899903d223ac542408180ce02041c58a7481030014154818f0102299407b91bd0ae90206033800513322a1453a88d102061c2c0c787ab15e213cc0408d5d01ee22e2033ca75153e015c4f0800500ce291c1c1872c80cf29d454f805713c200144cc8a85018624dc0338a971baa02a40718a65146a0ca41258d5c80cf12940028999018624dc5428a75153e015c4f08abd0206038c54b81450bd60e9426d8a90800b2a1400289e1094e2a5c0338a91099e030c49b81f103ea032c53a812b153e1a6c25581030a46135441286290fde29949558385103e206451a8a470ce6055c52c412b800a04ba033ca75018624dc00289e1094e2a5c06581f500ae2a7c0c08a4303561c2454284e505320a5c51a9039210a02bc532812d06ea06bc878813f019a0ca40338b4c800b030c49b818f025600145328173094e2a5c604939f104d00160ba8a8f0256040c3298a85018624dc0f18005148e18b453a83830672496a002c175151e2a140b88a9f000a2a5c6368199152100160b88a9f02ea2a3c09581030ca62a140fe8a75266a0e2c194936f14d204c4470815915221bd40c5800482e302a40bb8a34825705d45478a8509522a5c273817d02e2291c2708a7514b242ac05487ef146a1f640959039152105c60be8a8502ea2a3c2548a97031e05c454f8c6d02fe2a4422c8bf282e305f454284a9152e139c061893703c629d485580a907061fb451a8747032a05c482d417d950a12a454b84e714ca11bc53a4175893a2a1454b84e702ea291c251810314b629d20bac175153e2a1454b84e7031e02a451a84a302fa4dbc0bb831882fb05d454f8a9714ea02a451a8717031e030c49b817d14ca4e7c14a4175952e2b443fb879902ea0ca42bd8a7482eb2a5c061893702ea078c45a8a65148e2a149798a590946040c9b792c0833302a481c8a3482eb2a5c0ba84a3020505fe56887d1090505d6542838f09ce030c49b81e30a461fb43a3809b0331052e1218b58828b063c0a680c3126e1a7c1c18177148d030e0618a74825f015c4f040c3950a0b840a28a97094a040c061910b153e04bc2698a46825f04bc52c8145152e129408180c322162a7c3148743157a07fc17081eb0532052c532932102fe0ab437686f70d620d94548887b10ca28d4547884b06c5052e0a28a97094a040c061910b153e18a41708743157a07ac34e8375064e10e2097c145152e129408180c322162a7c31482e10e2207ac7f240c385c2051454b84a502061c443a18abd13c204bc38e83270b8e13040408a35148e299409286a703ae030c52c8405245d051617087430e2e052c19483371aba291c0a289e11baa423453287ef0fd64bcc3ec87df02ea2a3a0a2c2e102960cdc52382990152051451a414b864e0b840f590ab029a30a404b80ad029627820bac2e102521c5c3a1883f1baa05d42598a4714ca2a444468d5c854317bc1508eaa88f7352c06c800288ef032c44444718cb21882237d0a5204a42aa220c00b002a1f3a1adc42d0c890bc61218ba485db23fc9308e1685771d8c13e4257a4ea095c27f42b78ad6304461c845084cf114c4874251800e06cc14141dd8c1600be0a6802f000e17c4220810b8d9609fa017c14d0b4e168c8b583df07b61ed4017827b0216091c13c410b916e176c03982990c02141c48a8c30805f0f6c3da810507be01cc14c814d04f6091c01782832002452c74a85db11f21a548b580af014609e40858fe912ce047c15b81dc82170ca4142826704c6128488482bb0f7a25a458d4105a2d61a54082800705d904168b5869505da0a640a6827b048e00bc141916b0bb615ac47c82f10216041461988d520322dd2082c329029a45ac34a85db11f2226c039828304f60bc408583e50aea188c2cb835b08de041479a8f3d082a3c845ce825088df45ac8dc435b93ea180479a8d2d01c224d2085c299048e00bc2368508820b0d6c08289f503e2042a236c0af023e098a085c10b0ce9119e2b1938288cb25fc160446385922872230cb6108cd))))) (q (q (q (ReplayFast.packedGroup 6 0x34c406d80a910220f5c795420b883a33ba0ffc339020507f658582fe83f7124c1304045808a05320f6c4bd085907a6121874c83bf077c1f081ec83bf3cfc69781fb1cd6158c0f48f3707b2077a0fdd07903db3cfc0f4cf37082a3c8a0efc3d71e51076e21580f083a338dc23f8e2e822f1d2c0174051829a01448b590012296045c3368e06822f17f445b8e950e9600bc02885fd029a0a646fc83e503d9014602885fd00e60cc401481d104361b6c045811683a301cc193821b1f3d045e01d80730166032c051811682a7054c0d1819d0445014602885fc82171eb45164051829a0f7c085402b820a17f2001c003235e05340158171076a0aea001c3db000500ae001802b1146354a015cd531b0205c41da8bc307ca33cc0828db5005621541ed8d9d03a235b40288d7705ce0c0a0e8c6e9008a431401581711b0204146da84811b5e0ed442a8d8b07ca15bc1058db30d7a0744410855b0bb612e429481ed0a1107462c4869104da12e42ed8bd4805704146da817107ca33cc01590c51b160b9c6bb87a302e20b4c6d940038bfa000c00241b7801a005403f417182e205546b24171a0f2364a021c043080d0556109810e80cb0194901849b247503c615482cb075103561f384ab0025034e2b38466818b1a540ee40a584862b344fc407186ee0352025d095193a2bba022c74300fa30a405680451a8e012c68782771a56344c0388d4100d600a40528d491a060bcc08e40a58e8611fc12f8d19173e340a025c04b00e330a402280a500fa00fc014817102aa340a025c07d008a30a405682531a82012c03880a1807e00a2038cd4904261d0c23f91351a060b244a88ab28097011403e8073020a352c0024045831601ac014802b185202b4055874304a606dc0258071018a04141ed811d0e620b248de80a11d1e3a4418a83710b8a0112050c0d3259e028489a40c5985202b40558743266101c602581b700d6094c0148e350ac2034c1ed807081433dd423f8f7c80e337149678e1c809701ac014818b036e3acc5a0825301a602840e8807d0eca1d6c3b7883d009201c41f38c29014a02b40558fcb053e031402592dc818b1d0c19e918f020622e408e404b80d6062c0db8eb31682094c069832918520c9c41e804b00e202b413d8afb018a03c40ff82430a424db20e8c2a11d5106de0c58c29036e2bec05680ab0e860744003845f06a62ee4244853483a302b496e84010e86490a0dbcc2900d602ac2b7822b185202ac15e856f04ee082c03e8b23014a02b403984010b1a10a47758a1306d619b461c8849100e18cc1ed844d07f106be19b88848333179488e4195820a0bda0c9cb4105e6149a0c5c0730009053e29788c48287155c29985f681b341241ad4083879e22ba014c02907b60662014c1990052020c4518e10810700a40ca8ef90286364c0418d3701b2170c78f4083805200dc04190a30331020e0148143235e053411087630106066206fc2451209020e0098083112a037a0a1c19500f6384206fc01311ee020e1468233086610c2014c1af1ce63d140a680a901063be401480131a6e013c1f38f5f020a158c7b08219031630843ab875d01ae037c70881431fae203c3c683cf036e3a7c7088e7305b63d7c04b814d015231ec78f827b073a1af4142839507260f140b99331029e3d643a28b51032500a60148aab005200141f28b26810738440b3814d1c220f3c5e48d371ebe3d14739856304321d6439592db1eba04147b087571fae06dc74f877105321a541a8835306020c3c11a82c91d96090404140299a6e3d7c7a28e730ac608643af8737009e00a47ff41998bfa06620d7d1af057605320cac073000a2c9c0ca8e73035e158c7af41af832a39cc3a180131a6e034c0c5c569009e062a0cac14d00fa03b40558073032a3be415e8199964e00120cac073080200144b98b26831f041417f418b87b63d120c0c26708750086272862f0fa600820bfc3c1050505f6229936882f720e40ef4161910612b202dc1d5039e016c2634159983a2c3a086c123021a0632082c3db235e05840ac82b70209056608281590ad61a2c8b5825682c304140ac83db02c205fc0be84ff205205ec48182fb051505fe08281590a1245ac15b4161820a0adc0ac816102fa45ac284417d820a3f8434584fb249a408413f814c82c3041415b8fe102c2056434586230b2e13fc28083f5205205ec116825d0ca2040c5198975124905d602b8500820b05640b083df0d1605f408285bd070e49340ba410587be16f40a6810502fd045e08b8428820b056414c83e507be07b4082842882ff05840ac85db241e491c1ed83df235e193c01e827b1fc2245410b417d853205f441b8ad482fb05640b083db07be1a2c40385bd235e05d60e89021042d056614c868b0ad605d40ac871d0a5a073c445908720260a4a0bac52920020ada0b0c16100e60adc5e3815882e33f1c6a341618e8601cc1ed83df0d1615ac8439013100e0adc22b85bd204205841a982e516f9058608480730e8610a436a8c1e82b31a2c2b584510c8a1c8c2ed850282af08342c480230f62420c106858900461ec41c4908680cf3f84033402382ae1b642c28e5b0ade14ec2c4817b050609ec12083e500460bdc17c825102aa234c1148b230a021a94265861f1825008e2b782831cb620c4120815702f6008c2b781592242) (ReplayFast.packedGroup 6 0x17645a74133829a16f446181430bfe1bbc3918133169d050e25b925d250e152c2488c1722ca26945d081230f55036e2b8803f07be0f5c8fb907901b622fc0a18d671b3e0f6467a4143a19600fc1ef83d70ae247dc83c80db1ab233a40088143015233c493c8cea828722fc0a186b71ac5050e2f686b50152338c8ab814281b715c48fb90cb083a34240bd841d20f20f5c86580db02f2083413788111c3d05ee20e83df2196390a0bcd0cb1b9902c65a58c0e8103406481485430a7645dc4e4817902f5019e05881050c7e0204256834102da019c7e580fc80cf001c02b80ad04f602c4067923b0102481c31d864322d6019c0ea889e80cf2c9402b8271232a019a040c63b0c8606441d28007221602b413d92550482060406780e90e3a18fc32180b1020a02048b580050e3a481c07e8b270d261b340844081862e075c56586a7046e0634142808083030b2c05640b180ae02c2018c2050062370a058c181000e02b4058827a83433b747cc8e8f1d764e2c79c40b1815a060431d86430ea602c436686cf048e0682058c0ad0302481c172863f0c76190c082916b01621bb4352825f093a13ac2a8425fa2be190c31d8753015a481c8b5825f00ce1aec08c40b18c7e18ec32186d70e3a019c8ca86bb0161097e12f81d6830312847ec4161800a058487541598532056201ac0350301009601a8024829f0a640a742078532081a0bfc03502fd0c0601a87da82f70a640bd42fb806a4b2a033c03500cd04ae01a812a816b0a6405a42ef85321d82170c035083d0b7e01a842685b700d41e0409d806a02720cfc299033d040601a8100839300d40e441c3806a070a0aec29902b90b4e01a837e80df0a640374149806a0522165c03509190b1614c87a483c300d40f042bb85320d820e2c03503890ade01a85ca830f0a640c3423b806a08ea0bcc29902f10ace01a8bd4843700d410d407b806a01ea108c29904210a8614c888283df00d40f7429f806a25a214bc0350ca90a5601a8bfc84f30a641e6426d806a250a133c03512d9099601a896a84c300d4379425f8532232a12ec03504c9095e01a8aea84a300d446e424b806a237a11ac0350ba908ce14c8aba845b00d4212422b85322bb2114c035154d07f601a85fa83ef00d448a41ed806a22420e6c035129106f601a8a4283630a6441541a18532233a0ccc0350cfd054614c8150832f0a64452418b806a4b220c4c035077105c601a912082c300d44974157806a2d0a09dc035124d04e601a89c6825b0a6435441258532062208dc29910a103fe01a891c81db00d44b140e9806a483a067c035248d031e14c87a6816f0a6409640b3806a02ca056c035016d02ae01a8924812f00d4499407d806a24a203ac035123501ce01a892c80d700d44954069806a24c2032c03512ed016e01a897a80ab00d449a4045927600d62ae8034803f197400f403580fa03b401a81f7015a011403e805a806b0c9c0a6804500e60014227804500e615742da80c71852001402a81bd00ca025c01a874314e6265c4ef8a9b0e2a066c5228007024a0f1c13d85bf24aa1d8443984892296040c9b685ea80cb1ad42ae860100e6001435a855d006a0ca4022807d0e8626240328b23089e171453989df071611ac34c874f11e501962ae8073000a0114227806880b73fc459180a918d20a2a02ac44f113100d60a6874300b630a4056803504ee08042ae90db008a1d0c0398591088e26da01ac05b006a1574022874300e601e42278004806b30a405680350aba0114039806b0b1a09ec4ce8fe10332015202dc07d01da019403a8fe100b600fc2c6407580b600d461480ad0aba0114039803f0852141494180aa80cb01f4076803f0aba00d402d806500e902ae02a899c80eb1424214406580fa02b442b405b80fa019406780ff00b61d9c03a80e9023610f421a80ed199e02ac175405b8aba016a08dc44d08ae190443640ff8aba1aac02240cf8aba0114355805b0ece01d42d485a500fa03a421e908107962b6c226407593b2073439f405b808a1d0c03989e9089e357201ac03500b61814032c55d008a1d0c03986d480b71574022874300e6016c19d844f0875016e3a187190aba01144ad86ab0cba4c7402d80c7037a10f41fe885f02ae1a5a01ac065031604943028073006a190c03a84290d9a1b3c067837b25b9033e2c68429053209ec2df821125b901d603e8b28806b1d0c01a807520f207f203ac743006a0934055938904ee3222032c743006a080202dd31d00fa0c84192813901fe033a012cb2d1219004601f9079050615c402d80110a1212942948024802315c400884a5007e432c324907905de0edc02d80110a5215c42528025827626aa008c05b1d6e0094008800d20f200fc082857107ae0ed427f927500ca19ac33e8687093e1a3c0d0844902c20b2431c8409114a01d42bc86e10b6a05c408d915908950586032849f03421a1c02d927509fe3adc008800d0ae219344b7850300da2b6203ac3f9103607b2032c05b1d6e0044006800b007e0f5c865833f00ea15c4901924d02c1016e865803f045206c475b8011001e00341eb85710c02118425280652406493449083f900b6081c21f81cb032d08a66ab8e31083a38fa111c04105ce0fbc06592928417082c6948d2b082a34c2105cd311a5600fc10542198bfa0012106c41d07c2)) (q (ReplayFast.packedGroup 6 0x1e402b9187004101e600885f1029a09ec0088017268200141a281d7068604ec0ab82b3029a090c0e982e080b329bc14e8096802f004425583490022005c0a64021a31e001200bc03f076d00460088017029a020c2168287004240ec13d40218022005c33e868700b210b42ef8197268204ec25581570ee604dc0d882b3029a0ea403c83370a3a038c010849f14de0b8422c845b13f22fcc5384083829a0eac00b80110cfa1a1c02c819709564d040ab813b01062db408981e71fd6076430a81e90519020e0a683ab002e004433e868700b2065c9a0813b0ee609e415984ab02ae068c10080a5094a0b840718a7280234d040089195026e1bdc14981d5039e12942da84ab051e076458e814d048608fc002801325ba256c125873308f6463c0cf82de80f30ea4252807880bf01d4002401180be005c0a680110aea1dfc88c4011817a005c09b805f010602ec32086110dee03641d68010817b04dc00b805f010602ec35681970b26004600880d48177184437686e50c9a0eb42b880d4810704dc37b86f52682053486d80d1048a46bc5b380630fae02ec0028327158238c202fc1370dee1bd425580172682015c1be85b90c7a315c08e815702760ec45b683a8807319b4159800505c2180457e8074802f12ac00b813710da053401c805f0442087c05e80c92296053409b801700be08844368039043e02f4064872101050326436825511ca091c0a840bd85d6006457b4083802e053402f821f007204dc4368083052203241758fcb20f20352041d3410072005c0a6805f027a3f2c46d8277026e1ccc9a08005002611ec114824b0469017e01c934102ae004c0a68137002e1ccc159886d000a0bdc17f82a301ee03ec1ae8af7138a193c11f82470486017c170897f2402185c1cb853d05421c8452a81ef06261a7433680750416057c8ed80d7025500e60a68137002e21b431b8293019a00e417b808305fd00e69a0814d026e005c39982b310da095418e82e10d3a0e6414981d9007202f4147823f000a46541d58157044209dc0a8891f0e42262433680750b6a102c093815e802f04dc43682552682053400b828f0526090c0ec80390956256c0d181810712207200bc017029a04dc9a085dd056621b432e844101764d040ca813a802f04dc436814d02f6005c14893a90a7245a413d401782f60644065895b2682015c159814d026e095443680f7031e005c14283c5035645a429c86bf047a4b1c5b941ab80264d0409d82af034601ca0c8c14d026e0954436817b01ee063c00b8fcb268204ec7ea847108c6413c06a418f93f2090c7fd89c5030e03ec1b6417b8956256c1d44017857e0b0400b927c826f05340c883ab031e04dc255817b0df6160c0d5856b184e256c100417ba68212ac0ab8137031e04ec0c8814d051e0a4c11f824303b200e4089800503820b8403a817b00e20a7497d41aba68212ac0ab8137031e04ec2528773023a0c241d482b3066e01e438f8005180606e452f413789561a049a0814d0322063c09d8637026e0cac08981e708823fac0d54137a682055c02b82b3029a0644052818f027604dc0fc82e1034629cc0e9c0e30ee504de340814d032218dc09b8c9d007211040d5c9eb0106074c0d54137a682015c159814d032202940c7813b232a0834147828d0b9e160c06688cd000a0b840d1820f0e0e1a7452782bf0582466c09b8a6e841f4d04107813a841b1a440a68191014a063c9a0813b232a0834107c00505c2068c0398a4f037e0a9475f420d92460a2437e419586121dca0c8d341029a063c09d81910386090413d820f08c6210472789a30cb203dc22088ae8323063c9a0813b029a16244b990c50ade09fc123820f050e2a2c072861d0d19063e0a6818f032209141238277032a04f47e583df235e24120cad195029a063c0c8824704ee09141ef8904832305340c78221032a087c13f81a9041a064466783ba841b05340c78221043e4d040ca81a904fe18142d28639056a0be41ef82b1258e127c10282a908da19b20d4c28d0f72047e0ec811e832b01ec13f418f829a09ec0ca818f01f603dc0a69341094a0a0c1ef81a906260c020d4c243232a12ac74281a9042a16d410b420586be1dca0f2c1d10051075e5bb805480eb093c03a41a3827600140ab829d0402015c1598385034601546b987728347001438a829d0936218404b419d82ae001409d814d02060d4c480870d033a0a740d182b300ae01d491a84fd0752049c04b8469137a01f20cec90106a6004c002807303ae067402b85c50565075e69280e11e1d068e0f5862b0bde167a0cec90106a608020c0cafb000905ee03a807300fa05cc38a81e507460a941ac414388260ea2097c39b01c20972096c4990636050a08bca3d148a292c52084d5147d01fe019807e803704142d385a30d2a006c09780c502f612b424782f9123204b408b417b818a04bc082801b09320efa0bcc8c3245a16f2097c69503ba176c0974133922610542018e9c825f1a541a883db0fca103200dc1790036228c08780a3019e3a1200dc3e507be006c0bd8133116e04ba099c17907be04ca0bdc3df02f205ec09940bb879e193c00c80ba82f70f941ef801b0b4600ec80086ef0de203a411e8ccf017504be01d8589034606740978bd90a2e1f9c05d4179894e0e1c0a1c1f700a104ce2d5814d0266) (ReplayFast.packedGroup 6 0x73c077910b015a0e94164925500261b64082801b00060b1c461907907ae23b40dd8b0c803702b406d84208027004c32f80d880272f2400983e1049a0f741f083e501aa00cc1ee91af00260f841f28103000600a4461842300361a2400c924c80670f842de801397920f84009802900ee011c04583dd07ca00cc7868f0f060e3bfa019c3dd002646bc03b8047011602140a980a700660b4c1f08253005201fc0368fe12052006c16b9135011e014c27d84b7095649340e8408f82a600cc12d407f810a054c875407780660bec0c580f4802702140a9807f0066004c03b8169023606b203fc03305a6014c25380d880a700cc0db807f0166014c131408b9b8a028404582271d1d022e0b2802480df4b7410c4061823e19b4154405d87ca010201bc057022100c6023827e805b006436686cf0b160f541eb805d00c2230c13180e8803b244c099827480331b3c05e901f020a0064903818507ce1b3c05e901f003202d49038011005a45dc810808b031212fc047806d086e0c2c80f80cf015a124c2568619003a03b482d81da803b00a46fc8dc505ae381c1ce8a3e8033053436786cd011e02f480f802d00320a0c036801c803300641f9809524c61dac94f81f704fe000c04e8e35012e21c2016c6cf017a407c36686430c7600b4056808b006e11e48408030806f1b3c05e901f005a0614074808b240e1b341f3858b00da0bbc18583f103f500b631d86430d9e02f425b808f0d9a0044016810f20f20ba409681f700de0fc4185821105de163c1f3803702b104b60018e35012f41e42118028805b46ac179802d05023f848d7858b210100b617990cb0556096404b8003005200b408281930846068205ec175011f13dc05e808e811b495404640bd817a13dc92a827e817b13dc92a910b015a022c018408f811e0fdc06880bc801f003c0c04039801e00e2095c00f033904a600788da806b003c01a4005801e0012093c00f05c1049600781c8823f003c0e14117801e0522089c00f1041012600780488223003c1594107801e0a52080c00f177d03ee007826681f3003c13240ed801e0982075c00f0399038e0078abc81b3003c0de4075801e01d206bc00f02ad033600788068193003c9ca40c7801e03b2062c00f13ed02fe007908680cb003c032405b801e016a047c08f017b495407740b5807a02d2018c03104fd02ee13982030afa155c28a85f924461d5a05cc04704f502de007813a815f031c18f404784ee00f403d80af0ae602dc02b80a718661dfc008845f23de436c0d48921249a1914810860f023e0da4421906d0476011c40989ac816f02bc01e80b3016e02e4057803d23de216c66740b98efe092433640b7807a02d483c83fe815f01ec049800f002209dc01e807b0442001c17c8bbf00a2041c03a8143007e2cca049c00f00ea1dcc09d862d0585017e007805e80a3003c3b9404180a2010481a800f07be014403d88c30ade004484383ae80a3043c1ef81050f760f6c088821b14a239d410b810900a2106469d83d91e91014669c83d91e8d00ae1688162803b00441e8400f803a003c19888c2803b0c6c00e401b87f2024c047801a803b05347f0800f04fd006e46481b6801f17f41f2802b0bfa0074007801a803b02bc01585fd02b6006c01585fd020a0c6c028916b094e0074284829f05f218c43de40af805603142fe402ba68200ac2ed8ccf029a02e405b80af017502de05b814d0bb645d405e827700f6051205ed16b0a1202e42ed8ccf22d6040c3008171029a176c8b5889d05fa446c17f81168177011c16640b9a2ea02e42fe91ff22d604bc02840b98bb6333c0a680af008e02de8ba812d0959028e051803b00f60c0205ac08b016501e603c8d21007e200a03cc38d1a4900760d9807880031c14329830d000200749b087d50bd219c2052c08b1421016605f8058812f09b418d828a812341e40bf4083844238e2011c56b004501e60518100802b00541c04075802202e2038c44f028d016622280ea8093004415b40018e0a0002023c0cb058900be017800f0bf900be1a380cb00ae0adc161400f8956003c0038105094e07d4065814d021e421417c83df015e09ec01780b7048e18cc15c80d120420582007c16d029a129c0fa80cb028212841a5813107be0f6c8d781dd0696015c08287250c6604ec3b9800f20ba011c4b9856f272a206428c80b4808f341405487bb008e16bc0a780491841003e082800f057a16d4323404381ee032c091809101f204940c3818c806302cc01e827a802f1c3c19a8127193d00469a087730022005c00384ab02761a3c34a814d0062178c08e857500ae0604159837905c100c69a0813b06120aa415980571806070200bc0110d1e1a5400b93410cd605340218bc900b20b241a191190506028c13d82f90062480424f8773040a0b3c0d3823b050a0fb202cc04326820044347813b00ae0acc0a687730612028c1414043a682001402180110d2a463a021c14d004303dc00fc3010505005e0108011002e4d041a1813b068a19742f8814d00b20acc03881f90ee61a3c18480f70086007c10e827b08361e7a038c0110be2053414185f105b501669a080050042004400b834302760d140ab85f10652053402b91190392078403a82e102e60b548d387470f223eb403980710252126c02c40218022005c9a083430d2a))) (q (q (ReplayFast.packedGroup 6 0xe05480170156000c02280d70002040c19e81eb0036041c1148127064e175a00bc03d0001005603680d70002000c00a833d00e90056002832701b200040a6829d21e2006c114400381ae000c00a80b700ae00040028715064e017c0cd81af0136015200ac0570006036406b80050022040c0a681d700020014732829d00be0dcc0bb806a80170bfc003c14d000200f4003800b22320054065805f00a201546ea806a802b0174000803d002207b40378007001b028c1414007802e129c00b803b000e004c0a6829b02460b9c2ba8001007a004411080cb207601ec018823f008609141238015001a094403c8039017e018c11c80271516012436c826b09762d5201cc07500021c441e18e5b009200e200bc03b001601040a682e7000e03dc0188245232a02bc000807501ae00f402a807d03ee005a020c00b007608bc0a68031027a07bc000807501ae1b4403e803d853a001201dc00b007600f411280410446012c00890c5000a00043c1804d1f9230640eb404181960044095403d8076088c0b3801115de0d3a01dc03b02ce00441a940279e023c640138d84807741e400990c507ce431411180b7207601ec00980f701520f5c03185930b7a230c01d80cb034a395c5c28437050a0024145403b87ae04740908b37086e04fa01bc04f0051002e0a6800b185e00dc06890db232a179421e8b67048a091c2de852b1692305c1044037804a0534005801307ce42e41d58637120900960a6800b094a0f7c1ed80cd235e037c080856f04f9002e012803f094a1264009800307ce00dc324892100e240cc01d800b0552463c0a682430189002e009803f004a0f9c2528003006e248424c803d00160f5421e864900e240cc01d83d3014900f60018025093200dc2528649007e01c400983e7124240cc01d80890316090c05983d3014a10f41ff822921d606fc002403b8112004c01f83e70076060c15d818b043215d43368afa806f1264012803d002600fc0398089006e00ec009803f07ce1294253830101460aec480806e806f1264012803d00a200fc01b8076807b004c01f83e7008e00f411680ff0332039c4e24037807e0094009852700a2129424c84a7015201cc014835305f211d43de807f029a14a42959387050a0a1c178402580a200fc2528499094e004c00180a9020a0f6c02091af006e0184023803d01e6044c2b781a9004900de2cb8037029901fe2d78d05178a374201bc037008e1eec014832900ee045c18480b705f211d42d78d0501c20f6407d80f9018e10ba03bc64703ca0efc05b40738aee2f5a038c013020a248441d40538002014c06c8c1900db075c00240538002014c03680e280a700040ff8053016d01b614e81ec80b3001c05b4023816e0d042198009002a0914123823122221ffc01186bb077a020a029c013065202a443182332731008e01180be809f411c0194001800a01cc0278a73000629e41938053000229c422985c517ed0006536804f14e6129c4c8800314f201d40028629000228c2029c04f14e6000c53c8269000a01d4386807313ae078c12b85c5010e297c121903914e21a6c0da80590a6a29ac21e8119055a0cca027c327009e275c02b805300da0232029c06d14e2001403990430fd61edc029406d94f20014039845503e209a403a85c52072297c34e89790181013e0278a5f02e6001403990430fda1d1c60d405387d610f4535404f84d200241218268809b006c0e0403581ca00b2019c2f501e202da016c2f9016d00a642082ff016d009632480c2803b1a74038401b84860022006c29b0219002605c827e8007006c88584a500a2129c001800901b60f5c08e82c3235e03ac31680fa8013006c88584a7023a014400486b3003a033c006910b0036129402884a7023a000c004803506a64e3200ec4990039002601680090036006400184a5094e00d41a9858c8013006c88584a7023a1c7429685bd0396071c0408b748007006c88584a7023a0144252871d001200a401281d10d5e45dc00180330a5a04240e581c7203100ce00c90ea804b0024012802d805a230c00c85bc805b0414009910b019e0d5407e40258012006c88584a7023a1acc1d980cf001b12642394009894a009400484990ff5002601f80030036442c253811d002641e467483df07ae014400685711b8a38cc70e802d1a060e9c0278e350a2a02ec139875700120264988402d874e000c2218f991a823e6c31280ba801b00fc001801b2216129c08e801320f233a41ef83d7219a00346e28e331c3a2d1406983a7009e38d42088515017609cc3ab875f0eb24c4439487370e5602640048548801b433400684a5004a00fc00190790036442c253811d22ee0c441fd861508962ef40bf809c804b006c38e84f70d6614b41e4857106ae072c103401d8b7a230c295801d02f2146c2a589a4803b16ec3578029083a386200dc14d221600b400e80910035007638e86d30d460e9492a8bea80371c7401686d30036442c46180cf008e009400e90ea804b129c012401d81621eec16482f905fe42dc1878b63003a24240be8004805b006c1d280bd0066041400983e7093210f40164033a216024200dc3a50e3a14b40e7801b0db21b5c8af8643020a2b2c00983e9172e00cc83c8fb5050500ce084825307ce16f410b82a7082e315c0238b4b009a007200dc71d0a5a) (ReplayFast.packedGroup 4 0x492019c2c917c1001600285ae80630b241b3402f800a3aca015c00520bd00a61a080b6804f001472f4025822a02da00bc0051cc1003e01a8631271900360ff80008017019c2844005800e084c002800b006500160038005020a0f7c006800b0426027a002c005001a005c16c800e802f001c002800d0016084c455400d816e05341099119001a00441948003000200f401383b70012019c11f82290052129c029400f801627cc0128105002e17bc00740298002044402f8787024d009e00582f8801f002c109898703be0b64007402585a20aa200bc00b1bdd003e00582dd0055002e005803f02a9002e0a68017020a002c05b801b024e00041b7800e802f001c00580b707c60aa2009c5ef0009002e009800b05c60b940008003004a18c41ed80288017002c009c0030426005c1a082e502d600bc0a6828300124464009828501d20fb2009c003002e0b94009834101520b2400382ed0eae3f5c10991192402009c0284017829a001c10982ff0c2a00c40018039002e0a0c88c80cf006d00e610982ff046e0a0c004824705de05ba018c00300260a6c0548213113e0f0c14689fd1c721bec0b786b9050611dc085402982520794002829d00d1009e6e88b332566341200bc01302ba000a00ac1050051002e08282130015000e00184a50029)) (q (ReplayFast.packedGroup 3 0x1400080110016044c0648036801700040028015004a057400f4005800e001400081050071001600083df020a0164001800500a100060088003001600340058001007a0e741d08251038a008c01d8139094e01ac00e80548017000c037800b0be2016402381670072230c2de80190065002e009800b00ae129c00084a100a201d40178111007a006c032805b03e6000401e811100ea129c0148053052e0e7c90c81fc8017002c00380350551002e0058013802e004c013400b894e0a0c16d84a1000e0144002800b0056033c91d4005805a18c4002400b801602da01dc14b016d00e61648092806f0f0c05b40358592) (q (ReplayFast.packedGroup 1 0x44005800d008e15bc0898009001e001c00883df020a04d406e840f045600c2007c001000a001c1ef8105001e0142006c00502ba000401080148017) (ReplayFast.packedGroup 0 0x14d00020f940018001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29574 : (runProg 6 (evenMask 217) (s29574,get4 s29574 0) p29574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h24 h38 h84 h87 h88 h94 h96 h100 h102 h104 h106 h108 h118
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s29574 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z810 u96 96),(R Z5146 u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u38 Z1926 38),Z6184,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7117 u10 10),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z194,(R (R Z4190 u20 20) u84 84),Z194,Z194⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5293 u20 20) u84 84) u106 106),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2153,Z6547,Z2153,Z2153⟩,⟨(R u108 Z3105 108),(R Z7265 u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z447 65),Z4712,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,Z5638,Z1341,Z1341⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6739 u10 10),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7659,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4901,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1511,Z5867,Z1511,Z1511⟩,⟨(R u49 Z2610 49),(R Z6975 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3579,(R Z7799 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,Z5192,Z908,Z908⟩,⟨(R u38 Z1942 38),Z6232,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2961,(R Z7144 u10 10),Z2961,Z2961⟩⟩,⟨⟨Z268,(R (R Z4246 u20 20) u84 84),Z268,Z268⟩,⟨(R u24 (R (R Z1205 u20 20) u23 23) 24),(R (R Z5312 u20 20) u84 84),(R u24 (R (R Z1205 u20 20) u23 23) 24),(R u24 (R (R Z1205 u20 20) u23 23) 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6599,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3151 127),(R Z7360 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4757 u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1389 u95 95),(R (R Z5732 u96 96) u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2476 u44 44),Z6819,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3296 127),(R Z7693 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z706,Z4966,Z706,Z706⟩,⟨(R u24 Z1623 24),Z6000,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2678,(R Z7009 u104 104),Z2678,Z2678⟩,⟨Z3637,(R Z7829 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1048,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1048,Z1048⟩,⟨Z2029,Z6416,Z2029,Z2029⟩,⟨Z3006,(R Z7169 u10 10),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z328 79),Z4460,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1283,Z5412,Z1283,Z1283⟩,⟨Z2338,(R (R Z6647 u104 104) u118 118),Z2338,Z2338⟩,⟨Z3197,Z7577,Z3197,Z3197⟩⟩,⟨⟨Z565,Z4795,Z565,Z565⟩,⟨Z1423,Z5823,Z1423,Z1423⟩,⟨(R u113 Z2529 113),(R Z6863 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3434,(R Z7731 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z733 15),Z5042,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1765,Z6071,Z1765,Z1765⟩,⟨(R Z2750 u118 118),(R (R Z7042 u10 10) u94 94),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4072,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1086,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1086,Z1086⟩,⟨Z2095,(R Z6496 u94 94),Z2095,Z2095⟩,⟨(R u127 Z3057 127),(R Z7236 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u24 Z372 24),Z4648,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1316,Z5562,Z1316,Z1316⟩,⟨Z2358,Z6707,Z2358,Z2358⟩,⟨(R u63 Z3235 63),Z7629,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4851 u96 96),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1491,(R Z5846 u106 106),Z1491,Z1491⟩,⟨(R u49 Z2547 49),(R Z6906 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3496,(R Z7753 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5070 u20 20) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z6124 u10 10),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u127 Z2849 127),(R (R Z7080 u10 10) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5173 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1930 38),Z6196,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2921 49),(R (R Z7125 u10 10) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4204 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1171 87),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨(R Z2212 u44 44),Z6559,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3110,(R Z7272 u104 104),Z3110,Z3110⟩⟩,⟨⟨Z455,Z4728,Z455,Z455⟩,⟨Z1362,(R Z5659 u96 96),Z1362,Z1362⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z6746 u10 10) u118 118),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3267 63),(R Z7667 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4917,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1515,(R Z5959 u10 10),Z1515,Z1515⟩,⟨(R u113 Z2624 113),(R Z6984 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3595,Z7804,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5197 u20 20) u84 84) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1948 38),Z6256,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2977,(R Z7149 u10 10),Z2977,Z2977⟩⟩,⟨⟨Z284,Z4264,Z284,Z284⟩,⟨Z1259,Z5339,Z1259,Z1259⟩,⟨(R u108 Z2287 108),Z6607,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3162 127),(R Z7380 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4771 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1394,(R Z5740 u96 96),Z1394,Z1394⟩,⟨(R u108 Z2492 108),(R Z6829 u94 94),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3318,(R Z7702 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z715,Z4977,Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6023 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2687 100),(R Z7014 u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3644,(R Z7838 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3986,Z88,Z88⟩,⟨Z1057,(R (R Z5233 u20 20) u84 84),Z1057,Z1057⟩,⟨Z2038,(R Z6452 u94 94),Z2038,Z2038⟩,⟨(R Z3014 u106 106),(R Z7191 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z4492,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1288,Z5417,Z1288,Z1288⟩,⟨Z2345,Z6663,Z2345,Z2345⟩,⟨Z3201,(R Z7587 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4818,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R (R Z1441 u84 84) u96 96),Z5827,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2533 113),(R Z6868 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3454,(R Z7739 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z741 15),Z5051,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1789 u36 36),Z6080,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u38 Z2769 38),(R Z7049 u10 10),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3699⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4100,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u24 Z1090 24),(R (R Z5257 u20 20) u84 84),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2109,(R Z6512 u94 94),Z2109,Z2109⟩,⟨Z3068,(R (R Z7241 u94 94) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R Z400 u88 88),(R Z4660 u106 106),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1323,(R Z5569 u106 106),Z1323,Z1323⟩,⟨(R u38 Z2362 38),(R Z6713 u10 10),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3242 63),(R Z7635 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4876 u106 106),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5853,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2551 49),(R Z6915 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3505,Z7765,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z763 15),Z5085,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,(R Z6136 u10 10),Z1871,Z1871⟩,⟨Z2860,(R Z7099 u10 10),Z2860,Z2860⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5179,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1934 38),(R Z6207 u104 104),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2943 113),(R (R Z7130 u10 10) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4224 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R Z5304 u20 20) u84 84),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R u108 Z2219 108),Z6567,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3114 108),(R Z7277 u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z496,(R Z4740 u96 96),Z496,Z496⟩,⟨Z1370,Z5693,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6762 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7672 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z692 u10 10),(R (R (R Z4926 u20 20) u84 84) u96 96),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1520,Z5968,Z1520,Z1520⟩,⟨(R u113 Z2635 113),Z6993,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,Z7814,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R (R Z5203 u20 20) u84 84),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z2001,(R Z6288 u118 118),Z2001,Z2001⟩,⟨Z2987,(R (R Z7154 u10 10) u104 104),Z2987,Z2987⟩⟩,⟨⟨Z294,Z4412,Z294,Z294⟩,⟨Z1265,Z5393,Z1265,Z1265⟩,⟨Z2317,Z6620,Z2317,Z2317⟩,⟨(R u127 Z3166 127),(R (R Z7437 u94 94) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1400,(R Z5747 u96 96),Z1400,Z1400⟩,⟨(R u49 Z2511 49),(R (R Z6837 u94 94) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3341,(R Z7709 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R Z722 u94 94),(R Z5006 u96 96),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6032 u10 10),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),(R Z7019 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3671,(R Z7852 u118 118),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4024 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1074,(R (R Z5239 u20 20) u84 84),Z1074,Z1074⟩,⟨(R u38 Z2045 38),(R Z6467 u104 104),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3018,(R Z7216 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R Z4542 u96 96),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1293,(R Z5521 u96 96),Z1293,Z1293⟩,⟨(R u38 Z2350 38),Z6691,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3224 u118 118),Z7604,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z4827 u96 96),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5834,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2538 113),(R Z6891 u10 10),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3463,Z7744,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5059 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1799 100),Z6092,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2814 63),(R Z7058 u10 10),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4124 u20 20) u84 84),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1094,(R (R (R Z5263 u20 20) u84 84) u96 96),Z1094,Z1094⟩,⟨(R Z2130 u106 106),(R Z6532 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3092 u44 44),Z7249,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4678,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1330,Z5577,Z1330,Z1330⟩,⟨(R u38 Z2366 38),Z6722,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3250 127),(R Z7640 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z618,(R Z4885 u106 106),Z618,Z618⟩,⟨Z1502,Z5857,Z1502,Z1502⟩,⟨(R u113 Z2575 113),(R Z6939 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3553,(R Z7769 u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z767 15),Z5114,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,(R (R Z6144 u10 10) u104 104),Z1911,Z1911⟩,⟨(R u24 Z2875 24),(R Z7106 u10 10),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3848,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z887 u20 20),Z5183,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u38 Z1938 38),(R Z6225 u118 118),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2953 113),(R (R Z7135 u10 10) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4238 u20 20) u84 84),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u24 Z1197 24),(R (R Z5308 u20 20) u84 84),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6576 u104 104),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3124,(R Z7341 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z506,Z4749,Z506,Z506⟩,⟨Z1381,Z5707,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6811 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),Z7686,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z696 u10 10),(R (R Z4934 u20 20) u84 84),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5991,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2652,(R Z6999 u118 118),Z2652,Z2652⟩,⟨Z3619,(R (R Z7821 u104 104) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z962 87),(R (R Z5207 u20 20) u84 84),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z2019,Z6404,Z2019,Z2019⟩,⟨Z2995,(R Z7159 u10 10),Z2995,Z2995⟩⟩,⟨⟨(R Z298 u102 102),(R Z4444 u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1273,(R Z5401 u106 106),Z1273,Z1273⟩,⟨Z2327,(R Z6632 u104 104),Z2327,Z2327⟩,⟨Z3190,(R Z7470 u104 104),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4782 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1407,(R Z5751 u96 96),Z1407,Z1407⟩,⟨(R u113 Z2525 113),Z6844,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,(R (R (R Z7716 u94 94) u104 104) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z728 15),Z5032,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1730 38),(R Z6060 u94 94),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2739 113),(R Z7034 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1079 24),(R (R Z5244 u20 20) u84 84),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2083,(R Z6487 u118 118),Z2083,Z2083⟩,⟨(R u127 Z3045 127),Z7228,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u24 Z365 24),Z4628,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1301,(R Z5538 u96 96),Z1301,Z1301⟩,⟨Z2354,Z6700,Z2354,Z2354⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7614 u104 104),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4842 u106 106),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1468,(R Z5840 u106 106),Z1468,Z1468⟩,⟨(R u49 Z2543 49),(R (R Z6899 u10 10) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3489,(R Z7748 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5065 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1848 100),Z6100,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2840 127),(R Z7072 u10 10),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3719⟩⟩,⟨⟨⟨Z178,(R Z4164 u106 106),Z178,Z178⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R (R Z5267 u20 20) u84 84) u96 96),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2135,Z6540,Z2135,Z2135⟩,⟨(R Z3097 u44 44),(R Z7255 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4696,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1337 u94 94),(R Z5587 u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2378,(R Z6731 u10 10),Z2378,Z2378⟩,⟨(R u127 Z3255 127),(R Z7645 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4894,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1507,Z5862,Z1507,Z1507⟩,⟨Z2594,Z6970,Z2594,Z2594⟩,⟨Z3566,(R Z7779 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z788 79),Z5136,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1920 u102 102),(R (R Z6163 u10 10) u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7111 u10 10) u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5147 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1927 38),Z6188,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R Z7118 u10 10) u94 94),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4191 u20 20) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z5294 u20 20) u84 84) u106 106),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R (R Z2159 u10 10) u44 44),Z6548,(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨(R u108 Z3107 108),Z7268,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4716,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1343,Z5639,Z1343,Z1343⟩,⟨(R Z2397 u106 106),(R (R Z6741 u10 10) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3264,(R Z7660 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4904 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1512,Z5870,Z1512,Z1512⟩,⟨(R u113 Z2621 113),(R Z6980 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3585,(R Z7800 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z910,(R (R Z5194 u20 20) u84 84),Z910,Z910⟩,⟨(R u38 Z1943 38),Z6244,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2965,(R (R Z7145 u10 10) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z275,(R (R Z4248 u20 20) u84 84),Z275,Z275⟩,⟨Z1235,(R Z5329 u96 96),Z1235,Z1235⟩,⟨(R u108 Z2278 108),Z6600,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3152 127),(R Z7370 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z511 u106 106),Z4767,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R Z1390 u95 95),(R (R Z5735 u96 96) u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2477 u44 44),(R Z6822 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3298 127),(R Z7694 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z708,(R Z4968 u96 96),Z708,Z708⟩,⟨Z1629,(R Z6003 u104 104),Z1629,Z1629⟩,⟨(R u100 Z2679 100),Z7010,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3639,(R (R Z7830 u104 104) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1051 87),(R (R Z5229 u20 20) u84 84),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u38 Z2032 38),(R Z6423 u104 104),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3009,(R (R Z7170 u10 10) u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z331 79),Z4464,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1285,Z5414,Z1285,Z1285⟩,⟨Z2342,(R (R Z6648 u104 104) u118 118),Z2342,Z2342⟩,⟨Z3198,(R Z7578 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z573,Z4796,Z573,Z573⟩,⟨Z1424,Z5824,Z1424,Z1424⟩,⟨(R u113 Z2530 113),(R Z6865 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3437,(R (R Z7732 u94 94) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z734 15),Z5043,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1786 u36 36),(R Z6073 u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u38 Z2756 38),(R Z7043 u10 10),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4080 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1087 24),(R (R Z5254 u20 20) u84 84),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2099,(R Z6500 u94 94),Z2099,Z2099⟩,⟨(R u127 Z3061 127),Z7237,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z375,(R Z4650 u106 106),Z375,Z375⟩,⟨Z1317,Z5563,Z1317,Z1317⟩,⟨(R u38 Z2359 38),Z6708,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3237 63),Z7631,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z605,(R Z4856 u96 96),Z605,Z605⟩,⟨Z1493,(R Z5847 u106 106),Z1493,Z1493⟩,⟨(R u49 Z2548 49),Z6908,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3498,(R Z7757 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5071 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1860 100),(R (R Z6128 u10 10) u94 94),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z7095 u10 10),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5174 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1931 38),Z6199,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2927 49),(R (R (R Z7126 u10 10) u94 94) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4208 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1174 87),(R (R Z5298 u20 20) u84 84),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R Z2214 u44 44),Z6560,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3111 108),(R Z7274 u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z486,Z4733,Z486,Z486⟩,⟨Z1364,(R Z5660 u96 96),Z1364,Z1364⟩,⟨Z2401,(R Z6747 u10 10),Z2401,Z2401⟩,⟨(R u63 Z3268 63),(R Z7669 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4921 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1516,(R Z5960 u10 10),Z1516,Z1516⟩,⟨(R u113 Z2632 113),(R (R Z6985 u94 94) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3596,Z7807,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z914 u84 84),(R (R Z5200 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1978,Z6260,Z1978,Z1978⟩,⟨Z2978,(R (R Z7150 u10 10) u118 118),Z2978,Z2978⟩⟩,⟨⟨Z285,Z4298,Z285,Z285⟩,⟨Z1260,Z5360,Z1260,Z1260⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6615,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3163 127),(R (R Z7381 u104 104) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4772 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1395,(R Z5741 u96 96),Z1395,Z1395⟩,⟨(R u108 Z2493 108),(R (R Z6832 u94 94) u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3320,(R (R Z7703 u94 94) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R Z718 u94 94),(R Z4980 u96 96),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6024 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2690 100),Z7015,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3645,(R Z7842 u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4006 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1058,(R (R Z5234 u20 20) u84 84),Z1058,Z1058⟩,⟨Z2039,Z6456,Z2039,Z2039⟩,⟨(R Z3015 u106 106),(R Z7195 u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4500,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1289,(R Z5510 u96 96),Z1289,Z1289⟩,⟨Z2347,Z6664,Z2347,Z2347⟩,⟨Z3203,(R Z7590 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4819 u106 106),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5828,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2534 113),(R Z6881 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,Z7740,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z742 79),Z5052,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1796 100),Z6087,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u38 Z2773 38),(R Z7050 u10 10),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3703⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4112,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u24 Z1091 24),(R (R (R Z5260 u20 20) u84 84) u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2121,(R Z6520 u94 94),Z2121,Z2121⟩,⟨Z3071,(R Z7245 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R Z401 u104 104),(R Z4664 u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1324,Z5572,Z1324,Z1324⟩,⟨(R u38 Z2363 38),Z6714,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3247 63),(R (R Z7636 u94 94) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4877,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5854,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2569 113),(R Z6921 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3517,(R Z7766 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z764 15),Z5103,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1873 38),(R Z6139 u10 10),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u24 Z2866 24),(R (R Z7100 u10 10) u104 104),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z5180,Z864,Z864⟩,⟨(R u38 Z1935 38),(R Z6208 u104 104),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2946 113),(R Z7131 u10 10),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R Z5305 u20 20) u84 84),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R u108 Z2223 108),Z6568,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3116 108),(R Z7288 u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z497,Z4743,Z497,Z497⟩,⟨Z1371,Z5694,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6786 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7683 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z693 u10 10),(R (R Z4929 u20 20) u84 84),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1522,Z5980,Z1522,Z1522⟩,⟨(R u113 Z2636 113),(R Z6994 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,(R Z7817 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z941 u20 20),(R (R Z5204 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2002,Z6292,Z2002,Z2002⟩,⟨Z2989,(R (R Z7155 u10 10) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R Z295 u102 102),Z4424,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1267,Z5394,Z1267,Z1267⟩,⟨Z2318,(R Z6623 u118 118),Z2318,Z2318⟩,⟨Z3175,(R Z7441 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4778 u20 20) u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1401,(R Z5748 u96 96),Z1401,Z1401⟩,⟨(R u49 Z2514 49),(R Z6838 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3351,(R (R Z7710 u94 94) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R Z723 u94 94),(R Z5008 u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6036,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),(R (R Z7020 u104 104) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1076,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1076,Z1076⟩,⟨(R u38 Z2046 38),(R Z6468 u104 104),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3024 63),(R Z7220 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z353,(R Z4544 u96 96),Z353,Z353⟩,⟨Z1295,Z5529,Z1295,Z1295⟩,⟨Z2351,Z6692,Z2351,Z2351⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7605 u104 104),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z593,Z4832,Z593,Z593⟩,⟨(R (R Z1446 u84 84) u96 96),Z5835,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u113 Z2540 113),(R (R Z6894 u10 10) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3465,Z7745,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5060 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,(R Z6095 u118 118),Z1808,Z1808⟩,⟨(R u63 Z2820 63),(R (R Z7061 u10 10) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3710⟩⟩,⟨⟨⟨Z172,Z4140,Z172,Z172⟩,⟨Z1095,(R (R (R Z5264 u20 20) u84 84) u96 96),Z1095,Z1095⟩,⟨(R Z2131 u106 106),Z6535,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3094 u44 44),(R Z7250 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z406,Z4680,Z406,Z406⟩,⟨Z1334,Z5578,Z1334,Z1334⟩,⟨Z2367,(R Z6724 u104 104),Z2367,Z2367⟩,⟨(R u127 Z3251 127),(R (R Z7641 u94 94) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4889,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,Z5858,Z1503,Z1503⟩,⟨(R u113 Z2576 113),(R Z6944 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3557,Z7770,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z768 15),(R Z5127 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1912,(R Z6155 u10 10),Z1912,Z1912⟩,⟨(R u24 Z2877 24),(R (R Z7107 u10 10) u94 94),(R u24 Z2877 24),(R u24 Z2877 24)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z888 u20 20),Z5186,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u38 Z1939 38),(R Z6227 u118 118),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2955 113),(R Z7136 u10 10),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4240 u20 20) u84 84),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u24 Z1198 24),(R (R Z5309 u20 20) u84 84),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u108 Z2274 108),Z6580,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3127 63),(R (R Z7351 u94 94) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4751 u20 20) u84 84),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1383,(R Z5726 u96 96),Z1383,Z1383⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6816 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),(R Z7687 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z697 u10 10),(R (R Z4935 u20 20) u84 84),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5992,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),Z7000,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3620,(R Z7822 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z963,(R (R Z5222 u20 20) u84 84),Z963,Z963⟩,⟨(R Z2024 u104 104),(R Z6408 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2998,(R Z7160 u10 10),Z2998,Z2998⟩⟩,⟨⟨(R Z299 u102 102),Z4448,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1274,(R Z5402 u106 106),Z1274,Z1274⟩,⟨Z2328,(R Z6639 u104 104),Z2328,Z2328⟩,⟨Z3194,(R (R Z7472 u104 104) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4783 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1410,(R Z5752 u96 96),Z1410,Z1410⟩,⟨(R u113 Z2526 113),(R Z6846 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3378,(R (R Z7717 u94 94) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z730 15),Z5033,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1736 u36 36),Z6063,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2743 113),(R Z7036 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1080 24),(R (R Z5245 u20 20) u84 84),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2084,(R Z6488 u118 118),Z2084,Z2084⟩,⟨(R u127 Z3049 127),Z7230,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z366,Z4632,Z366,Z366⟩,⟨Z1303,(R Z5539 u96 96),Z1303,Z1303⟩,⟨Z2355,(R Z6701 u118 118),Z2355,Z2355⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7615 u104 104),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u108 Z601 108),Z4845,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1470,(R Z5841 u106 106),Z1470,Z1470⟩,⟨(R u49 Z2544 49),(R Z6900 u10 10),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3491,(R Z7750 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6104 u10 10),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 (R u87 Z2841 87) 127),(R Z7074 u10 10),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,Z3721⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4168,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R Z5288 u20 20) u84 84),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2141,(R Z6541 u104 104),Z2141,Z2141⟩,⟨Z3099,Z7256,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z440 65),Z4700,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1338,(R Z5605 u96 96),Z1338,Z1338⟩,⟨Z2384,(R Z6736 u10 10),Z2384,Z2384⟩,⟨(R u127 Z3257 127),Z7648,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4898,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1508,Z5863,Z1508,Z1508⟩,⟨(R u49 Z2596 49),(R Z6971 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3572,(R (R Z7780 u104 104) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z789 79),Z5137,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1922 u102 102),(R (R Z6164 u10 10) u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7112 u10 10),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3795,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5166,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1928 38),(R Z6192 u94 94),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2912,(R (R Z7120 u10 10) u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4192 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1167 87),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2189,Z6555,Z2189,Z2189⟩,⟨Z3108,Z7269,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z450 65),Z4720,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1344,Z5643,Z1344,Z1344⟩,⟨(R Z2398 u102 102),(R Z6742 u10 10),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3265 63),Z7663,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4910 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1513,Z5872,Z1513,Z1513⟩,⟨(R u113 Z2622 113),Z6981,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3589,(R (R Z7801 u104 104) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨(R Z911 u84 84),(R (R Z5195 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u38 Z1944 38),Z6248,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2968,(R Z7146 u10 10),Z2968,Z2968⟩⟩,⟨⟨Z276,(R (R Z4252 u20 20) u84 84),Z276,Z276⟩,⟨Z1236,(R Z5333 u106 106),Z1236,Z1236⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6603 u104 104),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3153 127),(R Z7375 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,(R (R Z4768 u20 20) u84 84),Z512,Z512⟩,⟨(R Z1392 u95 95),(R Z5738 u96 96),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2478,(R Z6827 u118 118),Z2478,Z2478⟩,⟨(R Z3316 u96 96),(R (R Z7695 u94 94) u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z710,Z4975,Z710,Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6004 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2681 100),Z7012,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3641,(R Z7831 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3980,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1052 87),(R (R Z5231 u20 20) u84 84),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R u38 Z2033 38),(R Z6443 u118 118),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z3012 u106 106),(R Z7171 u10 10),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z4468,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1286,Z5415,Z1286,Z1286⟩,⟨Z2343,(R Z6651 u104 104),Z2343,Z2343⟩,⟨Z3199,(R (R Z7581 u94 94) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z582,Z4813,Z582,Z582⟩,⟨Z1430,Z5825,Z1430,Z1430⟩,⟨(R u113 Z2531 113),(R Z6866 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,(R Z7734 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z735 15),Z5046,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1787 u36 36),(R Z6075 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u38 Z2767 38),(R (R Z7046 u10 10) u104 104),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3691⟩⟩,⟨⟨⟨Z139,Z4092,Z139,Z139⟩,⟨(R u24 Z1088 24),(R (R Z5255 u20 20) u84 84),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2104,(R Z6504 u94 94),Z2104,Z2104⟩,⟨(R u127 Z3062 127),(R Z7238 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z380,(R Z4652 u106 106),Z380,Z380⟩,⟨Z1318,(R Z5567 u106 106),Z1318,Z1318⟩,⟨Z2360,(R Z6711 u118 118),Z2360,Z2360⟩,⟨(R u63 Z3238 63),(R Z7632 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4857 u96 96),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5848 u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2549 49),(R Z6910 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3500,Z7758,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5072 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6131 u10 10),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u127 (R u87 Z2852 87) 127),(R (R Z7096 u10 10) u94 94),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5177 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1932 38),Z6200,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2932 49),(R (R Z7127 u10 10) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4210 u20 20) u84 84) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R Z5299 u20 20) u84 84),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R u108 Z2217 108),(R Z6563 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3112,(R Z7275 u104 104),Z3112,Z3112⟩⟩,⟨⟨Z488,(R (R Z4734 u20 20) u84 84),Z488,Z488⟩,⟨Z1366,(R Z5661 u96 96),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6752,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),(R Z7670 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z669,(R (R Z4923 u20 20) u84 84),Z669,Z669⟩,⟨Z1518,Z5963,Z1518,Z1518⟩,⟨(R u113 Z2633 113),(R Z6989 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3602,Z7812,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z915,(R (R (R Z5201 u20 20) u84 84) u106 106),Z915,Z915⟩,⟨Z1983,Z6264,Z1983,Z1983⟩,⟨Z2981,(R Z7151 u10 10),Z2981,Z2981⟩⟩,⟨⟨Z287,Z4300,Z287,Z287⟩,⟨Z1262,(R Z5370 u96 96),Z1262,Z1262⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6616,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u127 Z3164 127),(R Z7423 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4773 u20 20) u84 84) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1397,(R Z5742 u96 96),Z1397,Z1397⟩,⟨(R Z2504 u104 104),(R Z6835 u94 94),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3324,(R (R Z7705 u94 94) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R Z720 u94 94),Z4988,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6027,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2695 u84 84),(R Z7016 u104 104),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3649,(R Z7849 u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4008 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1063 87),(R (R Z5235 u20 20) u84 84),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2040,Z6460,Z2040,Z2040⟩,⟨(R Z3016 u106 106),(R Z7200 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z4504,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1290,Z5518,Z1290,Z1290⟩,⟨Z2348,(R Z6667 u118 118),Z2348,Z2348⟩,⟨Z3209,Z7596,Z3209,Z3209⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4822,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1443 u96 96),Z5832,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2535 113),(R Z6884 u10 10),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3458,(R Z7741 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z743 79),Z5054,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1797 100),Z6088,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2775,(R (R Z7051 u10 10) u118 118),Z2775,Z2775⟩,Z3704⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4116,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u24 Z1092 24),(R (R (R (R Z5261 u20 20) u84 84) u96 96) u106 106),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2122,(R (R Z6527 u94 94) u118 118),Z2122,Z2122⟩,⟨Z3075,(R (R Z7246 u94 94) u118 118),Z3075,Z3075⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4672 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1328,Z5573,Z1328,Z1328⟩,⟨Z2364,Z6719,Z2364,Z2364⟩,⟨(R u127 Z3248 127),(R Z7637 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4881,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1499 u95 95),Z5855,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2570 113),(R Z6925 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3525,Z7767,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z765 15),(R Z5104 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1874 38),(R Z6140 u10 10),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2871,(R Z7104 u10 10),Z2871,Z2871⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z885 u20 20),Z5181,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u38 Z1936 38),Z6212,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2947 113),(R Z7133 u10 10),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4232 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u87 Z1181 87) u95 95),(R (R Z5306 u20 20) u84 84),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R u108 Z2224 108),Z6572,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3117 108),(R Z7290 u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z499,Z4747,Z499,Z499⟩,⟨Z1375,Z5704,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6806,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),Z7684,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z694 u10 10),(R (R (R Z4930 u20 20) u84 84) u106 106),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1526,Z5984,Z1526,Z1526⟩,⟨Z2645,Z6995,Z2645,Z2645⟩,⟨Z3617,(R Z7819 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z960 87),(R (R Z5205 u20 20) u84 84),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2015,Z6316,Z2015,Z2015⟩,⟨Z2990,(R (R (R Z7156 u10 10) u104 104) u118 118),Z2990,Z2990⟩⟩,⟨⟨(R Z296 u102 102),(R Z4428 u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1268,(R Z5399 u106 106),Z1268,Z1268⟩,⟨Z2319,(R Z6624 u118 118),Z2319,Z2319⟩,⟨Z3177,(R (R Z7442 u94 94) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4780 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1404,(R Z5749 u96 96),Z1404,Z1404⟩,⟨(R u49 Z2522 49),Z6840,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3352,(R (R Z7714 u94 94) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),(R Z5009 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,Z6040,Z1712,Z1712⟩,⟨(R u49 Z2719 49),(R Z7021 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1077 24),(R (R Z5241 u20 20) u84 84),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2050,Z6472,Z2050,Z2050⟩,⟨(R u63 Z3025 63),Z7226,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4548 u96 96),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1297,Z5531,Z1297,Z1297⟩,⟨Z2352,(R Z6695 u118 118),Z2352,Z2352⟩,⟨(R Z3226 u94 94),Z7611,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z594,Z4836,Z594,Z594⟩,⟨Z1452,(R Z5838 u106 106),Z1452,Z1452⟩,⟨Z2541,(R Z6895 u10 10),Z2541,Z2541⟩,⟨Z3467,(R Z7746 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5061 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,(R Z6096 u118 118),Z1817,Z1817⟩,⟨(R u127 Z2834 127),(R Z7062 u10 10),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3716⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4144,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1096,(R (R (R Z5265 u20 20) u84 84) u96 96),Z1096,Z1096⟩,⟨(R Z2133 u106 106),Z6536,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3095 u44 44),Z7253,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4684,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1335 u94 94),Z5581,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u38 Z2368 38),Z6728,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3253 127),(R Z7642 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4890,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,Z5859,Z1504,Z1504⟩,⟨(R u113 Z2577 113),Z6959,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3559,(R Z7776 u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z785 79),Z5134,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1918 u102 102),(R Z6156 u10 10),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u24 Z2878 24),(R Z7108 u10 10),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z889,Z5189,Z889,Z889⟩,⟨(R u38 Z1940 38),(R Z6228 u118 118),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2956 113),(R (R Z7138 u10 10) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4242 u20 20) u84 84),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u24 Z1202 24),(R (R Z5310 u20 20) u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 Z2275 108),(R Z6595 u118 118),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3128 63),Z7354,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z508 u106 106),Z4754,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1387,(R Z5728 u96 96),Z1387,Z1387⟩,⟨Z2454,Z6817,Z2454,Z2454⟩,⟨(R u127 Z3293 127),(R Z7689 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z702,(R (R Z4936 u20 20) u84 84),Z702,Z702⟩,⟨(R u24 Z1617 24),Z5995,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7002 u104 104),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3632,(R Z7827 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R (R Z5223 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2027 u104 104),Z6411,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3002,(R Z7162 u10 10),Z3002,Z3002⟩⟩,⟨⟨Z300,Z4452,Z300,Z300⟩,⟨Z1277,Z5405,Z1277,Z1277⟩,⟨Z2329,(R Z6640 u104 104),Z2329,Z2329⟩,⟨Z3195,(R Z7567 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z557 79),Z4785,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1413,(R Z5817 u106 106),Z1413,Z1413⟩,⟨(R u113 Z2527 113),(R Z6856 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R (R Z7728 u94 94) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z731 15),(R Z5036 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1754 100),Z6064,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2744 113),(R Z7040 u10 10),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1084,(R (R Z5246 u20 20) u84 84),Z1084,Z1084⟩,⟨Z2086,Z6492,Z2086,Z2086⟩,⟨(R u127 Z3051 127),(R Z7231 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4636,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1306,(R Z5540 u96 96),Z1306,Z1306⟩,⟨(R u38 Z2356 38),(R Z6703 u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3233 63),(R (R Z7616 u104 104) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z602,Z4847,Z602,Z602⟩,⟨Z1471,(R Z5842 u106 106),Z1471,Z1471⟩,⟨(R u49 Z2545 49),Z6902,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3493,(R Z7751 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5068 u20 20) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6108 u10 10),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u127 Z2846 127),(R (R Z7075 u10 10) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3722⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4180,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5289 u20 20) u84 84),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2142,(R Z6543 u104 104),Z2142,Z2142⟩,⟨(R u108 Z3100 108),(R Z7258 u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z441 65),Z4708,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1339 u94 94),(R Z5606 u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2390,(R (R Z6737 u10 10) u94 94),Z2390,Z2390⟩,⟨(R u127 Z3258 127),(R Z7650 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4899,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1509,Z5864,Z1509,Z1509⟩,⟨(R u49 Z2597 49),Z6972,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,(R Z7781 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z791 79),(R Z5144 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1923,(R Z6168 u10 10),Z1923,Z1923⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z7115 u10 10),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5168,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1929 38),Z6195,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2920 49),(R (R (R Z7121 u10 10) u94 94) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4200 u20 20) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1168 87),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R Z2211 u44 44),Z6556,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3109 108),(R Z7270 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4724,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1345,(R Z5657 u96 96),Z1345,Z1345⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6745 u10 10),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3266 63),(R Z7665 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4915,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1514,Z5956,Z1514,Z1514⟩,⟨(R u113 Z2623 113),(R Z6982 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3591,(R Z7802 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z912 u84 84),(R (R Z5196 u20 20) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u38 Z1946 38),(R Z6252 u94 94),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2971,(R Z7148 u10 10),Z2971,Z2971⟩⟩,⟨⟨Z281,Z4260,Z281,Z281⟩,⟨Z1257,Z5337,Z1257,Z1257⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6604 u104 104),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3154 127),(R Z7379 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4770 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1393 u95 95),(R Z5739 u96 96),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2479 u44 44),Z6828,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3317,(R (R Z7698 u94 94) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z712,Z4976,Z712,Z712⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6019,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2685 100),Z7013,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3642,(R (R Z7832 u104 104) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3984 u20 20) u84 84),Z87,Z87⟩,⟨(R u87 Z1053 87),(R (R Z5232 u20 20) u84 84),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u38 Z2034 38),Z6448,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3013,(R (R Z7172 u10 10) u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z335 79),Z4484,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1287,Z5416,Z1287,Z1287⟩,⟨Z2344,(R Z6652 u104 104),Z2344,Z2344⟩,⟨Z3200,(R Z7582 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R Z586 u10 10),(R Z4815 u96 96),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1436,Z5826,Z1436,Z1436⟩,⟨(R u113 Z2532 113),(R (R Z6867 u104 104) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,Z7737,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z737 15),Z5047,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1788 u36 36),(R Z6076 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2768,(R Z7047 u10 10),Z2768,Z2768⟩,Z3697⟩⟩,⟨⟨⟨Z141,Z4098,Z141,Z141⟩,⟨(R u24 Z1089 24),(R (R Z5256 u20 20) u84 84),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2105,(R (R Z6507 u94 94) u104 104),Z2105,Z2105⟩,⟨(R u127 Z3063 127),(R Z7240 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z390,(R Z4658 u106 106),Z390,Z390⟩,⟨Z1322,(R Z5568 u106 106),Z1322,Z1322⟩,⟨Z2361,(R Z6712 u118 118),Z2361,Z2361⟩,⟨(R u63 Z3239 63),(R Z7633 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4858 u96 96),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5849 u106 106),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2550 49),Z6914,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3503,(R Z7764 u118 118),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z762 15),Z5074,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6132 u10 10),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2859,(R Z7097 u10 10),Z2859,Z2859⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5178,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1933 38),Z6204,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2940 113),(R Z7129 u10 10),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4212 u20 20) u84 84) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R Z5300 u20 20) u84 84),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R u108 Z2218 108),(R Z6564 u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3113 108),(R (R Z7276 u104 104) u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z491,Z4737,Z491,Z491⟩,⟨Z1369,(R Z5662 u96 96),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6757 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z7671 u104 104) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z671,(R (R Z4924 u20 20) u84 84),Z671,Z671⟩,⟨Z1519,Z5964,Z1519,Z1519⟩,⟨(R u113 Z2634 113),(R (R Z6990 u94 94) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3613,(R Z7813 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,(R (R Z5202 u20 20) u84 84),Z917,Z917⟩,⟨Z1990,Z6272,Z1990,Z1990⟩,⟨Z2984,(R (R Z7152 u10 10) u104 104),Z2984,Z2984⟩⟩,⟨⟨Z290,Z4401,Z290,Z290⟩,⟨Z1264,(R Z5372 u96 96),Z1264,Z1264⟩,⟨Z2300,Z6619,Z2300,Z2300⟩,⟨(R u127 Z3165 127),(R Z7432 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4776 u20 20) u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1398,(R Z5744 u96 96),Z1398,Z1398⟩,⟨(R u49 Z2509 49),(R Z6836 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3333,(R Z7708 u94 94),Z3333,Z3333⟩⟩,⟨⟨(R Z721 u94 94),Z4989,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6031 u10 10),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,(R Z7018 u104 104),Z2700,Z2700⟩,⟨Z3651,(R Z7851 u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4020,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1064 87),(R (R (R Z5236 u20 20) u84 84) u96 96),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u38 Z2044 38),Z6464,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z3017 u106 106),Z7215,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4512,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1292,Z5519,Z1292,Z1292⟩,⟨Z2349,(R Z6668 u118 118),Z2349,Z2349⟩,⟨Z3215,(R Z7598 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R Z590 u44 44),Z4823,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1444 u84 84),Z5833,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2537 113),(R (R Z6890 u10 10) u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,Z7742,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5057 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1798 100),Z6091,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2806,(R Z7052 u10 10),Z2806,Z2806⟩,Z3706⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4120,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1093,(R (R (R Z5262 u20 20) u84 84) u96 96),Z1093,Z1093⟩,⟨Z2125,(R (R Z6528 u94 94) u118 118),Z2125,Z2125⟩,⟨Z3086,(R Z7247 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4676,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1329,Z5574,Z1329,Z1329⟩,⟨(R u38 Z2365 38),(R Z6720 u94 94),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3249 127),(R Z7639 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z612,(R Z4883 u106 106),Z612,Z612⟩,⟨Z1501,Z5856,Z1501,Z1501⟩,⟨(R u113 Z2571 113),(R Z6930 u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3547,(R Z7768 u118 118),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z766 15),Z5112,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1885,(R (R Z6143 u10 10) u104 104),Z1885,Z1885⟩,⟨(R u24 Z2872 24),(R (R Z7105 u10 10) u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z886 u20 20),Z5182,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u38 Z1937 38),Z6220,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2952 113),(R Z7134 u10 10),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z247,(R (R Z4236 u20 20) u84 84),Z247,Z247⟩,⟨(R u24 Z1196 24),(R (R Z5307 u20 20) u84 84),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2241,(R Z6575 u104 104),Z2241,Z2241⟩,⟨Z3119,(R Z7292 u118 118),Z3119,Z3119⟩⟩,⟨⟨Z502,Z4748,Z502,Z502⟩,⟨Z1376,Z5706,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6807 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),(R Z7685 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z695,(R (R Z4933 u20 20) u84 84),Z695,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5987 u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,Z6997,Z2647,Z2647⟩,⟨Z3618,(R Z7820 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z961 87),(R (R Z5206 u20 20) u84 84),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2016,Z6336,Z2016,Z2016⟩,⟨Z2992,(R (R Z7157 u10 10) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R Z297 u102 102),Z4440,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1271,(R Z5400 u106 106),Z1271,Z1271⟩,⟨Z2326,(R Z6631 u104 104),Z2326,Z2326⟩,⟨Z3184,Z7445,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4781 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1406,(R Z5750 u96 96),Z1406,Z1406⟩,⟨(R u49 Z2524 49),(R Z6841 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,(R (R Z7715 u94 94) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z727 15),(R Z5010 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1729 38),Z6056,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2738 113),(R Z7032 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1078 24),(R (R Z5243 u20 20) u84 84),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2055 u36 36),Z6480,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z3037 63),(R Z7227 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4624 u106 106),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1299,(R (R Z5535 u96 96) u106 106),Z1299,Z1299⟩,⟨(R u38 Z2353 38),(R Z6696 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7612 u104 104),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4838 u96 96),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1464,(R Z5839 u106 106),Z1464,Z1464⟩,⟨(R u49 Z2542 49),(R Z6897 u10 10),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3488,Z7747,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5062 u20 20) u84 84) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6099,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 Z2837 127),(R Z7067 u10 10),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3718⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4160,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1108,(R (R (R Z5266 u20 20) u84 84) u96 96),Z1108,Z1108⟩,⟨(R Z2134 u106 106),Z6539,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3096 u44 44),Z7254,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4692,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1336 u94 94),Z5585,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2377,(R Z6729 u118 118),Z2377,Z2377⟩,⟨(R u127 Z3254 127),Z7644,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4891,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1506,Z5861,Z1506,Z1506⟩,⟨(R Z2593 u118 118),(R Z6964 u104 104),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3561,(R Z7778 u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z786 79),Z5135,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1919 u102 102),(R Z6159 u10 10),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2880,(R Z7109 u10 10),Z2880,Z2880⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z907,Z5191,Z907,Z907⟩,⟨(R u38 Z1941 38),Z6231,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2958 113),(R (R Z7143 u10 10) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4244 u20 20) u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u24 (R (R Z1203 u20 20) u23 23) 24),(R (R Z5311 u20 20) u84 84),(R u24 (R (R Z1203 u20 20) u23 23) 24),(R u24 (R (R Z1203 u20 20) u23 23) 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6596 u118 118),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3140 63),(R Z7355 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z509 u106 106),Z4756,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R Z1388 u95 95),(R Z5729 u96 96),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2475 u44 44),(R Z6818 u94 94),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3295 127),(R (R Z7690 u94 94) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z704,Z4949,Z704,Z704⟩,⟨(R u24 Z1620 24),Z5996,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R (R Z2673 u20 20) u36 36),Z7006,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3633,(R (R Z7828 u104 104) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R (R (R Z5224 u20 20) u84 84) u96 96),Z1023,Z1023⟩,⟨(R Z2028 u104 104),Z6412,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3004,(R (R Z7168 u10 10) u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z309 15),Z4456,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1282,Z5408,Z1282,Z1282⟩,⟨Z2330,(R Z6643 u104 104),Z2330,Z2330⟩,⟨Z3196,(R Z7571 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z562,Z4791,Z562,Z562⟩,⟨(R Z1418 u20 20),(R Z5819 u106 106),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2528 113),(R Z6861 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3432,(R (R Z7730 u94 94) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z732 15),(R Z5038 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6068,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2745 113),(R Z7041 u10 10),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4056 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1085,(R (R (R Z5247 u20 20) u84 84) u96 96),Z1085,Z1085⟩,⟨Z2089,(R Z6495 u94 94),Z2089,Z2089⟩,⟨(R u127 Z3056 127),Z7235,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u24 Z370 24),Z4640,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R Z1311 u10 10),(R Z5541 u96 96),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u38 Z2357 38),(R Z6704 u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3234 63),(R Z7617 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z603,Z4848,Z603,Z603⟩,⟨Z1490,(R Z5843 u106 106),Z1490,Z1490⟩,⟨(R u49 Z2546 49),Z6905,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3495,(R (R Z7752 u104 104) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5069 u20 20) u84 84),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6120 u10 10),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z7078 u10 10),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3733⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4188,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R Z5290 u20 20) u84 84),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2144,(R Z6544 u104 104),Z2144,Z2144⟩,⟨Z3101,(R Z7263 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z446 65),Z4710,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1340 u94 94),(R Z5634 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6738 u10 10),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3260 127),(R Z7653 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4900,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,Z5865,Z1510,Z1510⟩,⟨(R u49 Z2598 49),Z6974,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3578,(R Z7797 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z793 79),(R Z5145 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1925 38),Z6172,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R Z7116 u10 10) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29574 ok29574)
