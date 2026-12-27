import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s36374 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506477) (lf 1098993765584617480) (lf 57349)) (node (lf 1826967) (lf 981897979403911246) (lf 9002920936257845018680) (lf 1826967)) (node (lf 12027736550504854511682) (lf 109963377033260) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449927727) (lf 882810539720867852) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033287691) (lf 3440987) (lf 9003056020057410568204) (lf 5033287691)) (node (lf 1053944579064422562) (lf 1116991673299042320) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12470512453668972421186) (lf 1008906384169500726) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139104664461493) (lf 7248273444) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422773267) (lf 734170311808974864) (lf 882798990016725028) (lf 3422773267)) (node (lf 134702859460787) (lf 819754098428919832) (lf 134702859460787) (lf 134702859460787)) (node (lf 9224371956382669815962) (lf 981894682412531770) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084829) (lf 1044940129527726140) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12416458905) (lf 123158389325868) (lf 8560172046994641551398) (lf 12416458905)) (node (lf 138001260044443) (lf 981883685282988060) (lf 138001260044443) (lf 138001260044443)) (node (lf 6912794663) (lf 9298239990318203011150) (lf 6912794663) (lf 6912794663)) (node (lf 3162371) (lf 747674506507681800) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3391803) (lf 828739301008506892) (lf 1335431)) (node (lf 15100813469) (lf 1135030262339436640) (lf 8560199080687033729084) (lf 15100813469)) (node (lf 13490512069) (lf 119852807749676) (lf 13490512069) (lf 13490512069)) (node (lf 7584211049) (lf 860278798225293332) (lf 7584211049) (lf 7584211049))) (node (node (lf 24740957888517) (lf 3260771) (lf 6789167512429386874900) (lf 24740957888517)) (node (lf 11068532865973856059404) (lf 1080943082922835984) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 2007237) (lf 123158725558368) (lf 2007237) (lf 2007237)) (node (lf 16577880279) (lf 1004411579695415334) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182728842672787832836) (lf 1116982327450206224) (lf 1044936275599491108) (lf 10182728842672787832836)) (node (lf 65424633258023) (lf 9150404799263056248856) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843297) (lf 138551887888448) (lf 1843297) (lf 1843297)) (node (lf 141304224719037) (lf 107759388057668) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698111115) (lf 13423247523) (lf 8560118005998136262698) (lf 14698111115)) (node (lf 68723570745373) (lf 927827290380304412) (lf 68723570745373) (lf 68723570745373)) (node (lf 1621361844068098150) (lf 9298276029010826690656) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3293449) (lf 91262015537160) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 9002758782482003574796) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 702640709660016656) (lf 1098989367538319434) (lf 10773348923200854310916)) (node (lf 14698504331) (lf 1008923970718318636) (lf 14698504331) (lf 14698504331)) (node (lf 16577896691) (lf 1098983322371915796) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301739535) (lf 3375473) (lf 9002839851673342902292) (lf 5301739535)) (node (lf 96218744414351) (lf 8855401004873196158992) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843415) (lf 1117024661063794800) (lf 1843415) (lf 1843415)) (node (lf 13872528070710125199416) (lf 891817740988891178) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537312389) (lf 89620667007004) (lf 1044943972181000228) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 1135017067461705752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876131) (lf 1135039055815114816) (lf 1876131) (lf 1876131)) (node (lf 2105591) (lf 1044946177043005514) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280084) (lf 1135007172595253302) (lf 1044928579286925354) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 8265069172313467502620) (lf 1564859) (lf 1564859)) (node (lf 9150666052579048063176) (lf 105014769303560) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375385) (lf 846770192460890120) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 8560117989505461846028) (lf 13355901063)) (node (lf 1515687) (lf 963849490866208784) (lf 1515687) (lf 1515687)) (node (lf 113813078204559) (lf 900819992709611566) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675405039932162148) (lf 107764957872164) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1187857) (lf 3375485) (lf 1044916484659019796) (lf 1187857)) (node (lf 102816485367955) (lf 9297861658262689251352) (lf 102816485367955) (lf 102816485367955)) (node (lf 16711753881) (lf 1135017069474971702) (lf 16711753881) (lf 16711753881)) (node (lf 8255332443) (lf 122607492759602) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429642899) (lf 95662008287276) (lf 6936741474914936373286) (lf 14429642899)) (node (lf 1531963) (lf 98966515843100) (lf 1531963) (lf 1531963)) (node (lf 7315693605) (lf 1080987069293920352) (lf 7315693605) (lf 7315693605)) (node (lf 8658067569) (lf 127556167467100) (lf 8658067569) (lf 8658067569))) (node (node (lf 270351) (lf 123156241842240) (lf 7231970454783723536440) (lf 270351)) (node (lf 1728707) (lf 98967723819052) (lf 1728707) (lf 1728707)) (node (lf 62129722662957) (lf 12818677768) (lf 62129722662957) (lf 62129722662957)) (node (lf 3195173) (lf 882808885621522440) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548869) (lf 3457327) (lf 127550597431304) (lf 548869)) (node (lf 2214830105) (lf 1135020366734786638) (lf 1044936275599786040) (lf 2214830105)) (node (lf 127007486189767) (lf 1116992771199516716) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194343) (lf 909832137485139980) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 3277149) (lf 846758097832935444) (lf 9597722763)) (node (lf 33538124898341) (lf 8043600150440423374864) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698602707) (lf 109963646500922) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 134153237332004) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 98966986424336) (lf 93465736462372) (lf 12013707411)) (node (lf 134702591025301) (lf 981883685014552600) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725987057693) (lf 1135017069743407162) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889492573) (lf 1004411581708681284) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6107144219) (lf 138549404860460) (lf 1044926379995136038) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 1135006072613863452) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638257831) (lf 8855446079352376918102) (lf 15638257831) (lf 15638257831)) (node (lf 3227907) (lf 882782497342062600) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 76971988254732) (lf 7158066364012550996100)) (node (lf 1008894837687255184) (lf 684626311150501904) (lf 103361341521980) (lf 1008894837687255184)) (node (lf 127556839325892) (lf 138546787123244) (lf 127556839325892) (lf 127556839325892)) (node (lf 13577380161132323242088) (lf 860288693830090772) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887652997285959254020) (lf 3211625) (lf 8560054943508725055508) (lf 9887652997285959254020)) (node (lf 61026049810471) (lf 963880281084444688) (lf 61026049810471) (lf 61026049810471)) (node (lf 134154513055892) (lf 963883582035247182) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577650871) (lf 105014501277734) (lf 16577650871) (lf 16577650871))) (node (node (lf 1243008891927830532) (lf 83567380365336) (lf 891816085010481188) (lf 1243008891927830532)) (node (lf 93696104730989123407855638) (lf 109961363849240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 140752589668512) (lf 1117005965339246656) (lf 140752589668512) (lf 140752589668512)) (node (lf 140754468946108) (lf 1099000917779185732) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 33537051025429) (lf 131953476264048) (lf 7453331375972059414570) (lf 33537051025429)) (node (lf 139100906021021) (lf 1080949679992602652) (lf 139100906021021) (lf 139100906021021)) (node (lf 16175145191) (lf 122606687084582) (lf 16175145191) (lf 16175145191)) (node (lf 3293453) (lf 107756703219720) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3162439) (lf 7231889365801174908940) (lf 1105927)) (node (lf 30239724199943) (lf 7600761199080276983824) (lf 127550597431388) (lf 30239724199943)) (node (lf 1654980) (lf 1080983764853276716) (lf 1654980) (lf 1654980)) (node (lf 16577880275) (lf 105014500835364) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723143) (lf 3228021) (lf 8560136008302017871892) (lf 5301723143)) (node (lf 1974447) (lf 9298167898639304491024) (lf 1974447) (lf 1974447)) (node (lf 15101255881) (lf 9150422830154240180278) (lf 15101255881) (lf 15101255881)) (node (lf 141303956283577) (lf 1044928579018416170) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237015) (lf 837759151358033948) (lf 111057922768932) (lf 1237015)) (node (lf 66524816023607) (lf 9298086838244058185752) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990891) (lf 1008919579651211342) (lf 1990891) (lf 1990891)) (node (lf 2056439) (lf 122609103372362) (lf 2056439) (lf 2056439))) (node (node (lf 86322065875085) (lf 927843788759089210) (lf 828760195219259442) (lf 86322065875085)) (node (lf 11806208975238779568160) (lf 8265105201110486532124) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742795) (lf 122607894986760) (lf 7315742795) (lf 7315742795)) (node (lf 3522841) (lf 846774590507466760) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13745036271621) (lf 3162451) (lf 846753701934104588) (lf 13745036271621)) (node (lf 1400875) (lf 1116971880478507024) (lf 1400875) (lf 1400875)) (node (lf 1071978770998018190) (lf 1008901980485582894) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712114419) (lf 122608834625572) (lf 16712114419) (lf 16712114419))) (node (node (lf 1140957193) (lf 3539325) (lf 801731996492808228) (lf 1140957193)) (node (lf 133603213631667) (lf 83567179038744) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626206978131) (lf 8855446061760190873654) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980599027) (lf 1004411580903374904) (lf 16980599027) (lf 16980599027))) (node (node (lf 7896026202252887867526) (lf 100060054863916) (lf 801732000385220646) (lf 7896026202252887867526)) (node (lf 94902964506261946789871642) (lf 109961632120860) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16443580645) (lf 1135039060915486832) (lf 16443580645) (lf 16443580645)) (node (lf 8658034785) (lf 14966161500) (lf 8658034785) (lf 8658034785))) (node (node (lf 86441664369572614215221262) (lf 113263120769102) (lf 846777891189915704) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 109962840096812) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 110016824881924623630630956) (lf 134155384815624) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3326245) (lf 1044938474622779400) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155659) (lf 3277107) (lf 6272559594774731063308) (lf 155659)) (node (lf 2214797329) (lf 1008926174237950042) (lf 1098979471933669432) (lf 2214797329)) (node (lf 118211393151111) (lf 927843783054671916) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943791) (lf 1044957718492545036) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 3408225) (lf 81371108507668) (lf 11476787339)) (node (lf 59927477723179) (lf 837748699823554576) (lf 59927477723179) (lf 59927477723179)) (node (lf 14698569875) (lf 113261777895488) (lf 14698569875) (lf 14698569875)) (node (lf 7986896983) (lf 1004396186532397094) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013756563) (lf 109960826740752) (lf 1044932977064558628) (lf 12013756563)) (node (lf 1098979476296319124) (lf 1135006072345427992) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 794719) (lf 9298140900131284402234) (lf 794719) (lf 794719)) (node (lf 68727329235005) (lf 1004418178778546244) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107389979) (lf 109962841055278) (lf 1098969576329019430) (lf 6107389979)) (node (lf 35738222026781) (lf 9150404801462079504412) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577781927) (lf 9298276023513268551766) (lf 16577781927) (lf 16577781927)) (node (lf 3293443) (lf 81366276538376) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 6567788564747913576460) (lf 2483101701)) (node (lf 352291) (lf 684626312492679184) (lf 8560199085085080240196) (lf 352291)) (node (lf 12175256455500754599946) (lf 123158724870188) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1990771) (lf 1004411578487455764) (lf 1990771) (lf 1990771))) (node (node (lf 10537246859) (lf 3342697) (lf 6936804515414115024916) (lf 10537246859)) (node (lf 11142328850567594852366) (lf 1117002668415320080) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12617996332616565440534) (lf 1135020367875637326) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528440295481) (lf 1098983323579875366) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537312403) (lf 837759151089598488) (lf 1044938474622779428) (lf 10537312403)) (node (lf 135802102669491) (lf 1080947480969347096) (lf 135802102669491) (lf 135802102669491)) (node (lf 876647) (lf 1135024762163740736) (lf 876647) (lf 876647)) (node (lf 1056887) (lf 122608834805830) (lf 1056887) (lf 1056887))) (node (node (lf 51129505521685) (lf 837769597188259894) (lf 846770195682263082) (lf 51129505521685)) (node (lf 1135011022429913244) (lf 963880281889751068) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 132506789388489) (lf 105012755791880) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457297) (lf 127550328438792) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 765688909715030028) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 9150287701274697891856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13557596300) (lf 1135030259721961516) (lf 13557596300) (lf 13557596300)) (node (lf 16309182643) (lf 105015306240036) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 3252619) (lf 8560172037099036901396) (lf 11745239183)) (node (lf 32439284424723) (lf 702645107706527768) (lf 32439284424723) (lf 32439284424723)) (node (lf 2040033) (lf 1080963973643763766) (lf 2040033) (lf 2040033)) (node (lf 17249018041) (lf 1098983323848310826) (lf 17249018041) (lf 17249018041))) (node (node (lf 5838675991) (lf 109961632309276) (lf 127550328897572) (lf 5838675991)) (node (lf 101717107974297) (lf 8855419023669752184856) (lf 101717107974297) (lf 101717107974297)) (node (lf 8929278100447367282850) (lf 981902379933450326) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023663) (lf 122609640112210) (lf 2023663) (lf 2023663))) (node (node (lf 103914386137229) (lf 1080966176089964602) (lf 846774593728774194) (lf 103914386137229)) (node (lf 11806492703664705568800) (lf 8855419025868775440412) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7181262891) (lf 122608834625544) (lf 7181262891) (lf 7181262891)) (node (lf 3522845) (lf 882806686598234120) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1188963496369373188) (lf 3342675) (lf 882782500026875916) (lf 1188963496369373188)) (node (lf 58827831894059) (lf 819754097892048912) (lf 58827831894059) (lf 58827831894059)) (node (lf 7583948817) (lf 1008916279371497518) (lf 7583948817) (lf 7583948817)) (node (lf 16443662517) (lf 122609640030244) (lf 16443662517) (lf 16443662517))) (node (node (lf 10805715085) (lf 3441023) (lf 891803990382395428) (lf 10805715085)) (node (lf 8929061901273753084066) (lf 1008889885857513496) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357961242) (lf 109963645550650) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 1044957721445335096) (lf 16846315739) (lf 16846315739))) (node (node (lf 18143619751945) (lf 4496818220) (lf 9002839861568947552294) (lf 18143619751945)) (node (lf 103916399648939) (lf 1008892084880769052) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892455) (lf 8855401038958056620110) (lf 1892455) (lf 1892455)) (node (lf 8657838145) (lf 127558314983528) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564833) (lf 123158725419104) (lf 7305793459875714990136) (lf 1564833)) (node (lf 15369576645) (lf 13423247404) (lf 15369576645) (lf 15369576645)) (node (lf 13429788193594314358828) (lf 1004393985764278284) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3309863) (lf 107758314094600) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 666609717912698892) (lf 1204357)) (node (lf 6509830161) (lf 1080987063388209187) (lf 9002893916859104002108) (lf 6509830161)) (node (lf 7896134315035445444742) (lf 1135009369000722476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8855513644349823500462) (lf 1098955282677751820) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 3539297) (lf 7231871355800711905300) (lf 13624500363)) (node (lf 59926403915789) (lf 927820693310537744) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728661) (lf 138550545711168) (lf 1728661) (lf 1728661)) (node (lf 16712130803) (lf 860290894061338662) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220629) (lf 963859940119330832) (lf 891813885987192868) (lf 1220629)) (node (lf 31339772796967) (lf 7896026202248525037592) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843423) (lf 119860189937728) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672121417788) (lf 1044942878508122180) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 1080959579020197934) (lf 6936804527508742930474) (lf 14698127515)) (node (lf 68723570860061) (lf 8264979100320919928860) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642343) (lf 9298239996915272777818) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178761) (lf 882786895388639240) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 7305658327697637818380) (lf 4630618117)) (node (lf 1466531) (lf 8264825971336519286800) (lf 9003056050843736145988) (lf 1466531)) (node (lf 14698537163) (lf 1008919572671741996) (lf 14698537163) (lf 14698537163)) (node (lf 7986896947) (lf 122605479362580) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537246853) (lf 3260781) (lf 7748461254658811691028) (lf 10537246853)) (node (lf 16040452267) (lf 9150512881256066826256) (lf 16040452267) (lf 16040452267)) (node (lf 14430134423) (lf 1117012566435889242) (lf 14430134423) (lf 14430134423)) (node (lf 113643749955258445950943288) (lf 828755796300333098) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 99516071190661) (lf 981891931351760920) (lf 107758314094628) (lf 99516071190661)) (node (lf 135801968418967) (lf 981894680130830360) (lf 135801968418967) (lf 135801968418967)) (node (lf 106994141370981130044981282) (lf 1080987063388209216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 974959) (lf 108858899685446) (lf 974959) (lf 974959))) (node (node (lf 51131384569877) (lf 981884785264377910) (lf 882798992701292586) (lf 51131384569877)) (node (lf 532543) (lf 1117002669220626460) (lf 532543) (lf 532543)) (node (lf 136905372803273) (lf 12818087944) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227925) (lf 882796790993436680) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4765048839) (lf 3244363) (lf 7231952416195958210572) (lf 4765048839)) (node (lf 12282290311) (lf 837748699420786704) (lf 12282290311) (lf 12282290311)) (node (lf 7449731147) (lf 837768498414829614) (lf 7449731147) (lf 7449731147)) (node (lf 68727597867109) (lf 122607894986788) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745222791) (lf 3506553) (lf 9002920916466635718676) (lf 11745222791)) (node (lf 11289920815357025861650) (lf 8043483061248158040088) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 2039961) (lf 981894682144096310) (lf 2039961) (lf 2039961)) (node (lf 8389615731) (lf 1004411580500721714) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268893319) (lf 1080953531236483100) (lf 1099005860212703268) (lf 10268893319)) (node (lf 12416622745) (lf 9150593950447406153752) (lf 12416622745) (lf 12416622745)) (node (lf 7047258181) (lf 1008926176720978010) (lf 7047258181) (lf 7047258181)) (node (lf 1958079) (lf 122609640243282) (lf 1958079) (lf 1958079))) (node (node (lf 846764701413228684) (lf 13423108160) (lf 1044932977064902706) (lf 846764701413228684)) (node (lf 680003) (lf 9150593952646429409308) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 14966030344) (lf 16846250155) (lf 16846250155)) (node (lf 3473695) (lf 101161244229640) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006739467) (lf 3490135) (lf 945832894810177548) (lf 1006739467)) (node (lf 129205167055019) (lf 963869285968166928) (lf 129205167055019) (lf 129205167055019)) (node (lf 184725470298128) (lf 8265105211006091182126) (lf 184725470298128) (lf 184725470298128)) (node (lf 16712114405) (lf 127550328660004) (lf 16712114405) (lf 16712114405))) (node (node (lf 1812111379) (lf 89620667195420) (lf 1098969576328445988) (lf 1812111379)) (node (lf 103916265447603) (lf 6715398552731947221016) (lf 103916265447603) (lf 103916265447603)) (node (lf 1126021967331868874) (lf 1080966172667019322) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846119099) (lf 882810542942093372) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893333) (lf 113260637044780) (lf 8560136018197622521894) (lf 10268893333)) (node (lf 138001394393259) (lf 900815593455075356) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047274535) (lf 8855446074954330406990) (lf 7047274535) (lf 7047274535)) (node (lf 17249018097) (lf 134148204101727) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564827) (lf 131954818023491) (lf 8560181064089500958776) (lf 1564827)) (node (lf 1613957) (lf 136351522422828) (lf 1613957) (lf 1613957)) (node (lf 7584211023) (lf 1004400582834143244) (lf 7584211023) (lf 7584211023)) (node (lf 3375405) (lf 1098987168514752520) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 90117) (lf 3359023) (lf 127550328897544) (lf 90117)) (node (lf 1564815) (lf 1008919577168183374) (lf 945857082992246840) (lf 1564815)) (node (lf 12027736546106338197510) (lf 963870381587218476) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449731119) (lf 1004410478438940684) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885902347) (lf 3490139) (lf 747678904554389524) (lf 2885902347)) (node (lf 1053937981793255562) (lf 1135006071808557072) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12470404365078690807826) (lf 1080963978207559734) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549813) (lf 12818677796) (lf 16980549813) (lf 16980549813))) (node (node (lf 5570453523) (lf 734172510832263184) (lf 891806189405683748) (lf 5570453523)) (node (lf 134702322573461) (lf 98966247571480) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057755) (lf 1008916280176803898) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732019293) (lf 105015977803836) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 828750302635278484) (lf 131952334995500) (lf 882796793678037030) (lf 828750302635278484)) (node (lf 7010609527555859234970) (lf 1008905283047260188) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040927463) (lf 8265123247394833252438) (lf 16040927463) (lf 16040927463)) (node (lf 3187075) (lf 765688905285599240) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3440955) (lf 846753699786424332) (lf 1204363)) (node (lf 10805780625) (lf 1135039058432458864) (lf 8560235109484052758588) (lf 10805780625)) (node (lf 128106595147973) (lf 123151745286188) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194665) (lf 1004393986301149204) (lf 7584194665) (lf 7584194665))) (node (node (lf 9887580933094851559428) (lf 3309923) (lf 6936741465019331723284) (lf 9887580933094851559428)) (node (lf 11068532865973856010252) (lf 1116971880478670864) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1613973) (lf 131954818580592) (lf 1613973) (lf 1613973)) (node (lf 16577880247) (lf 1004413778718703654) (lf 16577880247) (lf 16577880247))) (node (node (lf 1243008891927830546) (lf 1134996725959720976) (lf 101162317971492) (lf 1243008891927830546)) (node (lf 65424633159703) (lf 837753097870065688) (lf 65424633159703) (lf 65424633159703)) (node (lf 8657838173) (lf 963883575726948416) (lf 8657838173) (lf 8657838173)) (node (lf 140754468946164) (lf 122608700719172) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14698373275) (lf 113261778591822) (lf 828755797172748330) (lf 14698373275)) (node (lf 11658900734477227884572) (lf 963856087936139292) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1621361844068098148) (lf 9298276037806919712880) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3326217) (lf 93461307228168) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 6567806579146423091212) (lf 13221601413)) (node (lf 1315106069256880132) (lf 810733704497561616) (lf 115455969427538) (lf 1315106069256880132)) (node (lf 15772246155) (lf 1080981565829988396) (lf 15772246155) (lf 15772246155)) (node (lf 16846332147) (lf 1098959680724262932) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154239499) (lf 3482023) (lf 7231970434992514236436) (lf 3154239499)) (node (lf 131403384971407) (lf 9150566924451595370512) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761481) (lf 1135043457619820664) (lf 1761481) (lf 1761481)) (node (lf 136905775554745) (lf 1004411579963850794) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12147990677) (lf 783715955829489692) (lf 108858899480612) (lf 12147990677)) (node (lf 9076653868811560468630) (lf 8265069170114444247064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 1135043453861691456) (lf 1925351) (lf 1925351)) (node (lf 2105583) (lf 1044957722653294666) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280076) (lf 102265520652346) (lf 6936804531906789441586) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 8855364982673246896156) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 122606955347976) (lf 1925227) (lf 1925227)) (node (lf 3408153) (lf 882798990016725000) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3260753) (lf 828739304498331660) (lf 13356032135)) (node (lf 1908903) (lf 981863889644126224) (lf 1908903) (lf 1908903)) (node (lf 1071978770998051014) (lf 9150404811357684154414) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1675407238955417700) (lf 107758515421220) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1140973581) (lf 3391869) (lf 9003056024455457079316) (lf 1140973581)) (node (lf 133603213615283) (lf 98966247407640) (lf 133603213615283) (lf 133603213615283)) (node (lf 1117015867253129368) (lf 8265069186607118663734) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8255332411) (lf 1099000916571226162) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159239) (lf 12080930860) (lf 7231889380094826070054) (lf 12282159239)) (node (lf 33539064487979) (lf 819740897712635932) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852564549) (lf 1117015866312949856) (lf 7852564549) (lf 7852564549)) (node (lf 8658067553) (lf 127558314950748) (lf 8658067553) (lf 8658067553))) (node (node (lf 221207) (lf 131952334995520) (lf 7305757431078695960632) (lf 221207)) (node (lf 1613893) (lf 819750793317302316) (lf 1613893) (lf 1613893)) (node (lf 68727060930605) (lf 7248535560) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227941) (lf 909830483788398600) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 90119) (lf 3506479) (lf 1099005860212703240) (lf 90119)) (node (lf 2214830097) (lf 981902377450422358) (lf 101162318266424) (lf 2214830097)) (node (lf 113812943986823) (lf 1135007169977434156) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194319) (lf 1004418175020449804) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 3293533) (lf 882786895388770324) (lf 10403029131)) (node (lf 24741897609229) (lf 8264961079325340647440) (lf 24741897609229) (lf 24741897609229)) (node (lf 16309215443) (lf 1116994974249844794) (lf 16309215443) (lf 16309215443)) (node (lf 8121147507) (lf 134148203995172) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161191059) (lf 819744752043212816) (lf 846774590507466788) (lf 14161191059)) (node (lf 134702859460757) (lf 1008905282778824728) (lf 134702859460757) (lf 134702859460757)) (node (lf 1567320846489067610) (lf 8265069188806141919290) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 70926889492541) (lf 909834889686761540) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 3959644179) (lf 98967724777518) (lf 91266713616422) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 819740898383806492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911047) (lf 9150593984532266614870) (lf 16040911047) (lf 16040911047)) (node (lf 3252619) (lf 891789696731021320) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 3326269) (lf 1044912086343516172) (lf 1089541)) (node (lf 1335331) (lf 810731505474273296) (lf 1044938474891575356) (lf 1335331)) (node (lf 1663051) (lf 113263120072748) (lf 1663051) (lf 1663051)) (node (lf 16175194345) (lf 882810540257738772) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887652997286160605188) (lf 3228009) (lf 765693307761541140) (lf 9887652997286160605188)) (node (lf 61026049777679) (lf 981894679593959440) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 1008919578309034062) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 122606687322150) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99516071190675) (lf 107212584615960) (lf 909830483788398628) (lf 99516071190675)) (node (lf 93696104730989123407757334) (lf 927825091357048856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 1135020364117164096) (lf 843877) (lf 843877)) (node (lf 139105000128700) (lf 909835989198389318) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 51129237069845) (lf 136351522775160) (lf 7748479281151949111338) (lf 51129237069845)) (node (lf 139100905971869) (lf 1116978477548437532) (lf 139100905971869) (lf 139100905971869)) (node (lf 16712016103) (lf 107764958093380) (lf 16712016103) (lf 16712016103)) (node (lf 3326221) (lf 108856349065224) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 7305676342096147333132) (lf 1006706695)) (node (lf 56628540203047) (lf 7895909104260166680592) (lf 1099005860212703324) (lf 56628540203047)) (node (lf 13557596300) (lf 1135026961187029036) (lf 13557596300) (lf 13557596300)) (node (lf 16577880243) (lf 122606686879780) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 3277173) (lf 846758101054357524) (lf 5301985295)) (node (lf 1974417) (lf 9150666003643397701648) (lf 1974417) (lf 1974417)) (node (lf 16711950551) (lf 109963377115190) (lf 16711950551) (lf 16711950551)) (node (lf 16712114409) (lf 1044957720505810986) (lf 16712114409) (lf 16712114409))) (node (node (lf 1677910035) (lf 89620667170844) (lf 1098989367538040868) (lf 1677910035)) (node (lf 66524279136281) (lf 8265105198911463276568) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925283) (lf 1080977173689270350) (lf 1925283) (lf 1925283)) (node (lf 2056431) (lf 1098989367538212938) (lf 2056431) (lf 2056431))) (node (node (lf 103914386186381) (lf 963872585778118714) (lf 9002839868166017318962) (lf 103914386186381)) (node (lf 11806492703664705601592) (lf 8855401011470265925660) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742763) (lf 107764957872136) (lf 7315742763) (lf 7315742763)) (node (lf 3375389) (lf 882803388063301640) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9739988966106397196292) (lf 3227987) (lf 8560136003903971360780) (lf 9739988966106397196292)) (node (lf 32438747504683) (lf 1134986279256424464) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092016033906830) (lf 1116988373153087534) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320629) (lf 111063492804644) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 2214731785) (lf 3359103) (lf 828753594659684388) (lf 2214731785)) (node (lf 133602945163411) (lf 109961363685400) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398278171) (lf 9150593966940080570422) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599019) (lf 909832140437930040) (lf 16980599019) (lf 16980599019))) (node (node (lf 1253401) (lf 102265520603180) (lf 6936804525309719674918) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 927827290380140572) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15638241477) (lf 1135043458961997944) (lf 15638241477) (lf 15638241477)) (node (lf 8658034753) (lf 134148203995228) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319067) (lf 119860189937699) (lf 8560136028093227171896) (lf 1319067)) (node (lf 1459221259480481796) (lf 100067638165548) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429734148749317144620) (lf 1004384090159480844) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162407) (lf 103361341259784) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309875) (lf 6789068428839538032652) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 1080983768276009050) (lf 882808887232200764) (lf 4362346521)) (node (lf 127007486173319) (lf 1008908577555300396) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911055) (lf 105012756578316) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 3440993) (lf 1098959680723779604) (lf 13624270987)) (node (lf 59926403964941) (lf 900822189719633936) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056095482002) (lf 123157382692928) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798679) (lf 860285396503117862) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 109962102702096) (lf 97863783039012) (lf 14161240211)) (node (lf 1098981675319574676) (lf 6863008534118911098904) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 778331) (lf 9298167921729048674362) (lf 778331) (lf 778331)) (node (lf 68726792364093) (lf 107764958068804) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361555) (lf 927837191689322542) (lf 6789203553321033809962) (lf 10537361555)) (node (lf 68723839311931) (lf 837755296893321244) (lf 68723839311931) (lf 68723839311931)) (node (lf 15503777959) (lf 8855446081551400173658) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 765693303332175880) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 6789149493632830849036) (lf 4630585349)) (node (lf 417827) (lf 900803498021683216) (lf 107759388033092) (lf 417827)) (node (lf 12175328513094792527882) (lf 131954818023468) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679251) (lf 1004413777510744084) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321394720901) (lf 3178861) (lf 7231952420594004721684) (lf 86321394720901)) (node (lf 11142328850567594819598) (lf 1135017066924834832) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248672278) (lf 1008923976355545174) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926621122665) (lf 1099000915765919782) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12147925139) (lf 89620398735384) (lf 103361341259812) (lf 12147925139)) (node (lf 135802102669463) (lf 1134990677303099416) (lf 135802102669463) (lf 135802102669463)) (node (lf 942183) (lf 1008926169741606976) (lf 942183) (lf 942183)) (node (lf 1056879) (lf 1044943978019749958) (lf 1056879) (lf 1056879))) (node (node (lf 51129505521677) (lf 100066497396790) (lf 9002857878166480322602) (lf 51129505521677)) (node (lf 138551150198940) (lf 981894680399265820) (lf 138551150198940) (lf 138551150198940)) (node (lf 16175145189) (lf 122604941836296) (lf 16175145189) (lf 16175145189)) (node (lf 3490065) (lf 7248052232) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617368583) (lf 3342663) (lf 6936777489418304241676) (lf 2617368583)) (node (lf 12282355879) (lf 9297861653864642740240) (lf 12282355879) (lf 12282355879)) (node (lf 1605772) (lf 1117024657037197356) (lf 1605772) (lf 1605772)) (node (lf 9224480056519836713138) (lf 122607492284452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 3375481) (lf 882786898073387028) (lf 13892722831)) (node (lf 63225878470707) (lf 6715317487938654404632) (lf 63225878470707) (lf 63225878470707)) (node (lf 1843353) (lf 1135007169977516086) (lf 1843353) (lf 1843353)) (node (lf 16712016057) (lf 1004403883919212594) (lf 16712016057) (lf 16712016057))) (node (node (lf 3691175955) (lf 927831143905607708) (lf 7248511012) (lf 3691175955)) (node (lf 136901614297269) (lf 9150566928849641881624) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876069) (lf 1008923977697722454) (lf 1876069) (lf 1876069)) (node (lf 2023647) (lf 1044950569250971730) (lf 2023647) (lf 2023647))) (node (node (lf 6936696433977169445004) (lf 1116994973108994106) (lf 882803389674061874) (lf 6936696433977169445004)) (node (lf 565315) (lf 9150566931048665137180) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 111063492804616) (lf 16040943819) (lf 16040943819)) (node (lf 3359007) (lf 891813885987192840) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188963496839159814) (lf 3359063) (lf 8560181039900245147660) (lf 1188963496839159814)) (node (lf 90068884478223274941366282) (lf 98965710700560) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7584096273) (lf 1117002670428586030) (lf 7584096273) (lf 7584096273)) (node (lf 139104933028069) (lf 12818546724) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 87970662170764) (lf 3506559) (lf 909818389160312868) (lf 87970662170764)) (node (lf 8929043885775664726162) (lf 1080947480969183256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608357357895706) (lf 927843783054721082) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 105015709368376) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759285257) (lf 13422133283) (lf 7231970444888118886438) (lf 31337759285257)) (node (lf 103916399648923) (lf 1080949679992438812) (lf 103916399648923) (lf 103916399648923)) (node (lf 7449944167) (lf 8265123242996786741326) (lf 7449944167) (lf 7449944167)) (node (lf 17249050873) (lf 1099005865245966440) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826977) (lf 123158724870211) (lf 882806688208945208) (lf 1826977)) (node (lf 13490495621) (lf 117659824472108) (lf 13490495621) (lf 13490495621)) (node (lf 1957999) (lf 860280996711710732) (lf 1957999) (lf 1957999)) (node (lf 3326247) (lf 1044942872669356040) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 9002677717688710758412) (lf 1335429)) (node (lf 6510092321) (lf 1080987066810892384) (lf 891816086486958140) (lf 6510092321)) (node (lf 8486430125394151096454) (lf 13422297132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974385) (lf 1099000914021089292) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 8560036929110215540756) (lf 7453250302387237781643)) (node (lf 59927477723149) (lf 963849490866372624) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443400389) (lf 113263120908366) (lf 16443400389) (lf 16443400389)) (node (lf 16712130791) (lf 1004406082137194534) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944596496403) (lf 981874338628845584) (lf 909828284765110308) (lf 15944596496403)) (node (lf 31339772796951) (lf 8043600154838469885976) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827035) (lf 123158724870208) (lf 1827035) (lf 1827035)) (node (lf 114852565098911132447113276) (lf 1044942872669577284) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550627475) (lf 1135002774548742190) (lf 7231952432688632627242) (lf 12550627475)) (node (lf 35738221912093) (lf 8855274910680699322396) (lf 35738221912093) (lf 35738221912093)) (node (lf 13282196226605860044900) (lf 9298276025712291807322) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211529) (lf 1044916484389896200) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 747674510131773452) (lf 2483200005)) (node (lf 55528357404677) (lf 8855121781696298680336) (lf 1098986069003436100) (lf 55528357404677)) (node (lf 15772278987) (lf 1080977167783411756) (lf 15772278987) (lf 15772278987)) (node (lf 8255332435) (lf 1044957719029415956) (lf 8255332435) (lf 8255332435))) (node (node (lf 702640716170477700) (lf 3342701) (lf 828743701471100948) (lf 702640716170477700)) (node (lf 11745419407) (lf 9298086833846011674640) (lf 11745419407) (lf 11745419407)) (node (lf 16577650887) (lf 1080987067951743072) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259515448) (lf 1004403883382341674) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268876933) (lf 1008913529116033048) (lf 1044942872669356068) (lf 10268876933)) (node (lf 7010591510958326464662) (lf 1008916277895102488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892581) (lf 1117015860944044096) (lf 1892581) (lf 1892581)) (node (lf 909407) (lf 122608834936902) (lf 909407) (lf 909407))) (node (node (lf 51131384569869) (lf 1008906383028650038) (lf 891806191956049962) (lf 51131384569869)) (node (lf 516155) (lf 1135017067730141212) (lf 516155) (lf 516155)) (node (lf 16712081641) (lf 6375637000) (lf 16712081641) (lf 16712081641)) (node (lf 3277077) (lf 91266713174024) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3260747) (lf 7305739392490930634764) (lf 11208351879)) (node (lf 15503646887) (lf 79169132527632) (lf 15503646887) (lf 15503646887)) (node (lf 7449731143) (lf 109963243798574) (lf 7449731143) (lf 7449731143)) (node (lf 13724936103172250681444) (lf 105015977410596) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706439) (lf 3539321) (lf 9002956945263654748180) (lf 13892706439)) (node (lf 102816619602099) (lf 8264843990133075312664) (lf 102816619602099) (lf 102816619602099)) (node (lf 16711950537) (lf 1008916279908368438) (lf 16711950537) (lf 16711950537)) (node (lf 8389615723) (lf 1004418177570586674) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282175639) (lf 1116982328255512604) (lf 134148204101668) (lf 12282175639)) (node (lf 16711622837) (lf 9298167903037351002136) (lf 16711622837) (lf 16711622837)) (node (lf 7047258149) (lf 1080983770759037018) (lf 7047258149) (lf 7047258149)) (node (lf 9445859000902036996286) (lf 1098993770618060882) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 846763051944411276) (lf 13422321728) (lf 97863783383090) (lf 846763051944411276)) (node (lf 1614019) (lf 9298167905236374257692) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 127556167467016) (lf 15772246187) (lf 15772246187)) (node (lf 3490079) (lf 1044936275599491080) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2885787659) (lf 3539287) (lf 1044912086343974924) (lf 2885787659)) (node (lf 129204361715851) (lf 981883684477681680) (lf 129204361715851) (lf 129204361715851)) (node (lf 1728595) (lf 837769598329110582) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 127556167467044) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3422724115) (lf 95668450910254) (lf 801734195516096548) (lf 3422724115)) (node (lf 101716973740181) (lf 783709902341521432) (lf 101716973740181) (lf 101716973740181)) (node (lf 999919527894007962) (lf 1116994970222854202) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 9298289549712696230074) (lf 1004410481660166204) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416393367) (lf 117658683621420) (lf 846767996659007526) (lf 12416393367)) (node (lf 102816351084699) (lf 837768497206870044) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449927751) (lf 9150593980134220103758) (lf 7449927751) (lf 7449927751)) (node (lf 17249018081) (lf 134155384815724) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826971) (lf 136352864952440) (lf 891813888537444408) (lf 1826971)) (node (lf 1630279) (lf 138550545711148) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 860288693293219852) (lf 7584210991) (lf 7584210991)) (node (lf 3391789) (lf 111057922768904) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155653) (lf 3408175) (lf 7248510984) (lf 155653)) (node (lf 1826959) (lf 1008919579315667022) (lf 945857084065988664) (lf 1826959)) (node (lf 12027736550504384708614) (lf 1008906378532012076) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110620845065368920025317422) (lf 891817738975625228) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5033385995) (lf 3539291) (lf 765693303332306964) (lf 5033385995)) (node (lf 1053944578863022218) (lf 819734301314039824) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470512451469747699730) (lf 1116992775226589238) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443547829) (lf 7248535588) (lf 16443547829) (lf 16443547829))) (node (node (lf 10134659219) (lf 89619861700624) (lf 93464662720548) (lf 10134659219)) (node (lf 103916265447573) (lf 109963243618328) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332555816989) (lf 1080973874214862906) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019261) (lf 1099000917242314812) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1269787) (lf 136350381572140) (lf 9002893904764476096550) (lf 1269787)) (node (lf 9224227824150620029098) (lf 1080962877085319196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577798375) (lf 8855419057754612645974) (lf 16577798375) (lf 16577798375)) (node (lf 3195139) (lf 828739301008310280) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3473723) (lf 882782497342259212) (lf 1335435)) (node (lf 15100813465) (lf 1135043456478969976) (lf 945859283089244220) (lf 15100813465)) (node (lf 15638012103) (lf 131948912050220) (lf 15638012103) (lf 15638012103)) (node (lf 8657969261) (lf 1004396185324437524) (lf 8657969261) (lf 8657969261))) (node (node (lf 9887652990688889487364) (lf 3342691) (lf 7231889370199221420052) (lf 9887652990688889487364)) (node (lf 1433647) (lf 1134986279256588304) (lf 1433647) (lf 1433647)) (node (lf 2007189) (lf 136352865091704) (lf 2007189) (lf 2007189)) (node (lf 16577781975) (lf 945860936248999974) (lf 16577781975) (lf 16577781975))) (node (node (lf 1243006692703223812) (lf 734172511369134104) (lf 1098979471933243428) (lf 1243006692703223812)) (node (lf 93694038668630720082395158) (lf 900822190256504856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321697) (lf 1008919572671742016) (lf 6510321697) (lf 6510321697)) (node (lf 1153060609606975676) (lf 1098986074036666436) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8043618171440365453450) (lf 119858848358490) (lf 9002839863767970807850) (lf 8043618171440365453450)) (node (lf 103916399665309) (lf 981870486714056732) (lf 103916399665309) (lf 103916399665309)) (node (lf 136905372803303) (lf 122605479125012) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244301) (lf 101158828146696) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 6789167508031340363788) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 702640711002193936) (lf 1044950569519480914) (lf 10773348923200854310916)) (node (lf 8634058124478159274122) (lf 1135024762163740716) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 1099000914557960212) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723147) (lf 3539313) (lf 7748479269057321205780) (lf 5301723147)) (node (lf 8781505959233624260750) (lf 8855446040869469945872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2040023) (lf 837769590544482358) (lf 2040023) (lf 2040023)) (node (lf 16712130793) (lf 122606955757610) (lf 16712130793) (lf 16712130793))) (node (node (lf 12147925125) (lf 98966986522652) (lf 1098987168514752548) (lf 12147925125)) (node (lf 1515577) (lf 8855364980474223640600) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 963883583377424462) (lf 1990887) (lf 1990887)) (node (lf 2105567) (lf 111063493083210) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663780156267462668) (lf 109963646361658) (lf 7748461271151486107698) (lf 85837127663780156267462668)) (node (lf 1564847) (lf 9298086840443081441308) (lf 1564847) (lf 1564847)) (node (lf 7449976939) (lf 122607492284424) (lf 7449976939) (lf 7449976939)) (node (lf 3424537) (lf 93465736462344) (lf 3424537) (lf 3424537)))) (node (node (node (lf 891803995751956615) (lf 3293521) (lf 9002839847275296391180) (lf 891803995751956615)) (node (lf 1908921) (lf 1008885487811002384) (lf 1908921) (lf 1908921)) (node (lf 999912930287337614) (lf 900822191732899886) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1675407239156768868) (lf 122608700391460) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1140973577) (lf 3416479) (lf 1098959680724369428) (lf 1140973577)) (node (lf 133602810945683) (lf 819738698689380376) (lf 133602810945683) (lf 133602810945683)) (node (lf 1794139) (lf 9150512902146787754038) (lf 1794139) (lf 1794139)) (node (lf 8255266875) (lf 882810542673657912) (lf 8255266875) (lf 8255266875))) (node (node (lf 14429642887) (lf 12080144428) (lf 765703203366191142) (lf 14429642887)) (node (lf 32439015923739) (lf 837755296490553372) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564517) (lf 1135030264822464608) (lf 7852564517) (lf 7852564517)) (node (lf 8658067521) (lf 7248511039) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 136350381572160) (lf 7453331383668640809016) (lf 221199)) (node (lf 178127595151426) (lf 837765192095219756) (lf 178127595151426) (lf 178127595151426)) (node (lf 68726792429613) (lf 14966161416) (lf 68726792429613) (lf 68726792429613)) (node (lf 3260709) (lf 945859281344233480) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155655) (lf 3522863) (lf 134148204101640) (lf 155655)) (node (lf 4362346525) (lf 1008923975214694486) (lf 1098979471933538360) (lf 4362346525)) (node (lf 127007083520135) (lf 102258876825644) (lf 127007083520135) (lf 127007083520135)) (node (lf 16175194287) (lf 122604942491660) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 3318163) (lf 81370034765844) (lf 11476770955)) (node (lf 59926403964965) (lf 9150404794865009737744) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430134419) (lf 1135009372759359546) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 134155384815652) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 837759150552727568) (lf 882803388063301668) (lf 12013723795)) (node (lf 846777897163571348) (lf 1080962876816883736) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1567305453124927516) (lf 9298086856935755857978) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727329366109) (lf 945863686705791044) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959644171) (lf 837765199141748782) (lf 1044926380263669798) (lf 3959644171)) (node (lf 1548349) (lf 900819991501651996) (lf 1548349) (lf 1548349)) (node (lf 16040911015) (lf 9298167937122211463254) (lf 16040911015) (lf 16040911015)) (node (lf 3260675) (lf 1044912086343319560) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3350935) (lf 76973061996556) (lf 872488965)) (node (lf 303139) (lf 6715299469142098378768) (lf 9003056046445689634876) (lf 303139)) (node (lf 58829979639883) (lf 117661166649388) (lf 58829979639883) (lf 58829979639883)) (node (lf 17248952553) (lf 882786897200971796) (lf 17248952553) (lf 17248952553))) (node (node (lf 86321394720907) (lf 3260777) (lf 9002776801278559600660) (lf 86321394720907)) (node (lf 11142112669538808283150) (lf 1008916277358231568) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 65426781003847) (lf 1080977172347093070) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 1044957720237375526) (lf 2039929) (lf 2039929))) (node (node (lf 10268876947) (lf 783715955561054232) (lf 945859281344233508) (lf 10268876947)) (node (lf 101717107957927) (lf 981868287690801176) (lf 101717107957927) (lf 101717107957927)) (node (lf 876645) (lf 1008923970718318656) (lf 876645) (lf 876645)) (node (lf 140754468896956) (lf 1004413780866187334) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 33537051025421) (lf 136352529547384) (lf 846770194608521258) (lf 33537051025421)) (node (lf 103916332548252) (lf 1134992876326354972) (lf 103916332548252) (lf 103916332548252)) (node (lf 15638257865) (lf 122608834625599) (lf 15638257865) (lf 15638257865)) (node (lf 3375377) (lf 111055640756232) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1543577607) (lf 3227975) (lf 765688908641288204) (lf 1543577607)) (node (lf 10846928735012479320070) (lf 8264843985735028801552) (lf 134148204101724) (lf 10846928735012479320070)) (node (lf 13557596300) (lf 1080987063388209196) (lf 13557596300) (lf 13557596300)) (node (lf 16846315731) (lf 105014769303588) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 3309941) (lf 9002857866071852417044) (lf 9731956875)) (node (lf 16107552912) (lf 9298239956233342550032) (lf 16107552912) (lf 16107552912)) (node (lf 15101255833) (lf 927841584031465526) (lf 15101255833) (lf 15101255833)) (node (lf 16712114361) (lf 105014769844266) (lf 16712114361) (lf 16712114361))) (node (node (lf 1677910023) (lf 109961632047132) (lf 1044950569250865188) (lf 1677910023)) (node (lf 66524816023577) (lf 9150548914451132366872) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990851) (lf 1117005970708299854) (lf 1990851) (lf 1990851)) (node (lf 2056415) (lf 1099000918181838922) (lf 2056415) (lf 2056415))) (node (node (lf 88521223348365) (lf 981886984287633466) (lf 846774592655032370) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 9298122869240100470812) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449960523) (lf 122608700391432) (lf 7449960523) (lf 7449960523)) (node (lf 3391773) (lf 97863783038984) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9739988966106397196292) (lf 3277139) (lf 846753703007846412) (lf 9739988966106397196292)) (node (lf 25841543503883) (lf 810743600102359056) (lf 25841543503883) (lf 25841543503883)) (node (lf 7584096335) (lf 927851486078681134) (lf 7584096335) (lf 7584096335)) (node (lf 16980549875) (lf 122609103093796) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035172900632860393480) (lf 3383707) (lf 846767993437601828) (lf 10035172900632860393480)) (node (lf 133603213598867) (lf 927825091356885016) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626206978123) (lf 9298167919530025418806) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599003) (lf 1004413779926663224) (lf 16980599003) (lf 16980599003))) (node (node (lf 13745439023113) (lf 102259078152236) (lf 7231952430489609371686) (lf 13745439023113)) (node (lf 94905178124558541550665754) (lf 963856087935975452) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443547845) (lf 8043744299713359953998) (lf 16443547845) (lf 16443547845)) (node (lf 8657969249) (lf 134155384815708) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319063) (lf 119860190535770) (lf 846777892263657528) (lf 1319063)) (node (lf 1459221259480481796) (lf 102266661453868) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314407980) (lf 105012755988492) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3211559) (lf 1098981670956531720) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3326259) (lf 6936642381429482881036) (lf 1106053)) (node (lf 6509830169) (lf 1117012565295038554) (lf 8560172059089269456956) (lf 6509830169)) (node (lf 127008023044231) (lf 1080966172666970156) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911023) (lf 76973062479884) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 3490145) (lf 6272640663966070390804) (lf 11476885643)) (node (lf 33538124849165) (lf 9297996761853464100880) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728709) (lf 131953475846208) (lf 1728709) (lf 1728709)) (node (lf 7986798647) (lf 1004400584578973734) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161436819) (lf 109960827002896) (lf 846777889042399268) (lf 14161436819)) (node (lf 1098981675520925844) (lf 900819991233216536) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 778327) (lf 113263120072768) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419772) (lf 107758515617860) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361547) (lf 981880387217866798) (lf 6936777505910978658346) (lf 10537361547)) (node (lf 33539064438813) (lf 900822190524940316) (lf 33539064438813) (lf 33539064438813)) (node (lf 9076870068535266164902) (lf 9150593986731289870426) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326211) (lf 828743699054886920) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 6936723446222775697420) (lf 1409392645)) (node (lf 1368227) (lf 7600743184681767469072) (lf 1098986069003305028) (lf 1368227)) (node (lf 12175328519691862294538) (lf 136352864600108) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679219) (lf 1004418175557320724) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940485) (lf 3195245) (lf 7305739396888977145876) (lf 9731940485)) (node (lf 11745452199) (lf 7896134284241535614992) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248573974) (lf 1080981570393604182) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528306077753) (lf 801734198536060970) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516339658901) (lf 109962102767640) (lf 1098981670956531748) (lf 99516339658901)) (node (lf 100617327796375) (lf 927851484602286104) (lf 100617327796375) (lf 100617327796375)) (node (lf 942187) (lf 1080983764853276736) (lf 942187) (lf 942187)) (node (lf 1007735) (lf 1044957722384859206) (lf 1007735) (lf 1007735))) (node (node (lf 33537050976269) (lf 927841589735833654) (lf 882798991627550762) (lf 33537050976269)) (node (lf 138551150149788) (lf 1008916278163537948) (lf 138551150149788) (lf 138551150149788)) (node (lf 16712016101) (lf 105013292728328) (lf 16712016101) (lf 16712016101)) (node (lf 3178773) (lf 134148203511816) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764852231) (lf 3162443) (lf 8560090967907697573900) (lf 4764852231)) (node (lf 11745419399) (lf 98965710536720) (lf 11745419399) (lf 11745419399)) (node (lf 1695823) (lf 1135039055815114796) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 101159298072612) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 3424633) (lf 9002893894868871446548) (lf 11745222795)) (node (lf 11289920815357227327522) (lf 702645109048705048) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2040009) (lf 927851486615552054) (lf 2040009) (lf 2040009)) (node (lf 9445854497302812360888) (lf 882810542271004722) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5838921751) (lf 981874339434151964) (lf 134148203970596) (lf 5838921751)) (node (lf 12416639129) (lf 9298140881439586730008) (lf 12416639129) (lf 12416639129)) (node (lf 7315726437) (lf 1080981571735781462) (lf 7315726437) (lf 7315726437)) (node (lf 2023615) (lf 1044957723190165586) (lf 2023615) (lf 2023615))) (node (node (lf 720662262378037388) (lf 1135009371618508858) (lf 8560172053591711318066) (lf 720662262378037388)) (node (lf 581699) (lf 9298140883638609985564) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 122609103093768) (lf 16040943787) (lf 16040943787)) (node (lf 3408159) (lf 909828284765110280) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1188963496839159812) (lf 3408215) (lf 891789699281633292) (lf 1188963496839159812)) (node (lf 90068884532266470469812234) (lf 109963243552784) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 184725470445646) (lf 1135017068938100782) (lf 184725470445646) (lf 184725470445646)) (node (lf 16980582645) (lf 6376095780) (lf 16980582645) (lf 16980582645))) (node (node (lf 1204243) (lf 3539327) (lf 1044926379994693668) (lf 1204243)) (node (lf 8929061900174174208146) (lf 1116976278525018136) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825607806998102042) (lf 981886979388473402) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846250203) (lf 122607895412792) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598996) (lf 13423108140) (lf 7305757421183091310630) (lf 10330428900450345598996)) (node (lf 138001394393267) (lf 1116978477548273692) (lf 138001394393267) (lf 138001394393267)) (node (lf 7986815079) (lf 8855419053356566134862) (lf 7986815079) (lf 7986815079)) (node (lf 17249050865) (lf 1099005867393450088) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269911) (lf 131954818023459) (lf 8560172056890246201400) (lf 1269911)) (node (lf 15369576645) (lf 123157382692908) (lf 15369576645) (lf 15369576645)) (node (lf 7584211051) (lf 765688908842614796) (lf 7584211051) (lf 7584211051)) (node (lf 3162411) (lf 107759387836424) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 747674506507878412) (lf 1138823)) (node (lf 10805813401) (lf 1080987063388209219) (lf 8560181066288524214332) (lf 10805813401)) (node (lf 8486466154191170060422) (lf 113254932676652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856946281) (lf 105013292859412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 3195235) (lf 747678909252026388) (lf 1155085)) (node (lf 11068316684945203691532) (lf 981863889644290064) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14161584277) (lf 117661167419478) (lf 14161584277) (lf 14161584277)) (node (lf 16712130775) (lf 882810541465698342) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944596496389) (lf 1008895936393117712) (lf 945857082320945188) (lf 15944596496389)) (node (lf 31339772698647) (lf 8264961083723387158552) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827031) (lf 131954818023488) (lf 1827031) (lf 1827031)) (node (lf 114852675792886373586534460) (lf 1044957722250641476) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111123) (lf 102266662314042) (lf 7305739408983605051434) (lf 14698111123)) (node (lf 68723839311917) (lf 9297996768450533867548) (lf 68723839311917) (lf 68723839311917)) (node (lf 1621357445551800420) (lf 9150666047623862812768) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3227913) (lf 81371108376584) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 8560036924712169029644) (lf 4630683653)) (node (lf 1315075282931302404) (lf 9150269686876188377104) (lf 108858899660870) (lf 1315075282931302404)) (node (lf 13893197963) (lf 1117005965339246636) (lf 13893197963) (lf 13893197963)) (node (lf 8255332403) (lf 81371108990996) (lf 8255332403) (lf 8255332403))) (node (node (lf 1171471) (lf 3211631) (lf 8560117993903508357140) (lf 1171471)) (node (lf 16040452263) (lf 8043744265628499492880) (lf 16040452263) (lf 16040452263)) (node (lf 14430036119) (lf 1117015864970772576) (lf 14430036119) (lf 14430036119)) (node (lf 13872496543863466164280) (lf 882810541734133802) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12147957909) (lf 1116982327987077144) (lf 107759387836452) (lf 12147957909)) (node (lf 9076653869361651925158) (lf 1080973871933161496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 1135030259721961536) (lf 1925349) (lf 1925349)) (node (lf 115457138689183988937637950) (lf 1099000917913403462) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85835946946058649289785356) (lf 1080963977066709046) (lf 1044928579018391594) (lf 85835946946058649289785356)) (node (lf 516151) (lf 7896134290838605381660) (lf 516151) (lf 516151)) (node (lf 16175145161) (lf 14965571592) (lf 16175145161) (lf 16175145161)) (node (lf 3293461) (lf 1098969576328445960) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 7748461250260765179916) (lf 13355835527)) (node (lf 127005875364007) (lf 109960826814480) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302181903) (lf 1116991675312308270) (lf 5302181903) (lf 5302181903)) (node (lf 13724936103172250681444) (lf 103360468844580) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892968591) (lf 3187075) (lf 81371108966420) (lf 13892968591)) (node (lf 100617462112403) (lf 8855139800492854706200) (lf 100617462112403) (lf 100617462112403)) (node (lf 15101141145) (lf 1080973873946427446) (lf 15101141145) (lf 15101141145)) (node (lf 8389615707) (lf 122607492628530) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429659287) (lf 1134996726765027356) (lf 6567806593440074252326) (lf 14429659287)) (node (lf 16711622809) (lf 9150666008041444212760) (lf 16711622809) (lf 16711622809)) (node (lf 7852630117) (lf 1117012567778066522) (lf 7852630117) (lf 7852630117)) (node (lf 2105473) (lf 1098993765584724050) (lf 2105473) (lf 2105473))) (node (node (lf 846764701413179532) (lf 113260637044800) (lf 1044932977333436466) (lf 846764701413179532)) (node (lf 1630403) (lf 9298239962830412316700) (lf 1630403) (lf 1630403)) (node (lf 1126030764498567338) (lf 127550328922120) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3522847) (lf 101162317971464) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5033271307) (lf 3359067) (lf 76973062455308) (lf 5033271307)) (node (lf 129205167022219) (lf 1008905282241953808) (lf 129205167022219) (lf 129205167022219)) (node (lf 63228026216531) (lf 100067638247478) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114357) (lf 127550328922148) (lf 16712114357) (lf 16712114357))) (node (node (lf 5570207763) (lf 102265520676922) (lf 828755793682972708) (lf 5570207763)) (node (lf 134702591025331) (lf 900815593186639896) (lf 134702591025331) (lf 134702591025331)) (node (lf 1126021967331868826) (lf 1135009369000771642) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2072701) (lf 1004418178241675324) (lf 2072701) (lf 2072701))) (node (node (lf 10805780629) (lf 119857706909740) (lf 9002857875967457067046) (lf 10805780629)) (node (lf 138001260109995) (lf 98966516006940) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449927719) (lf 9298167932724164952142) (lf 7449927719) (lf 7449927719)) (node (lf 17248952545) (lf 666609712007053320) (lf 17248952545) (lf 17248952545))) (node (node (lf 1237135) (lf 138551888207996) (lf 9002902921859335503928) (lf 1237135)) (node (lf 56630687948871) (lf 837769590141796396) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449960527) (lf 1004403881369075724) (lf 7449960527) (lf 7449960527)) (node (lf 3440941) (lf 1098989367538040840) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 286725) (lf 3440943) (lf 134148203970568) (lf 286725)) (node (lf 8191210140627507527822) (lf 1080977171206242382) (lf 9002956965054864048184) (lf 8191210140627507527822)) (node (lf 118211393167559) (lf 1080963973643681836) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194347) (lf 1004411577950584844) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 3244381) (lf 828743699055018004) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 900819990696345616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512453668770955282) (lf 102266661503034) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9298276040563618513076) (lf 14966161444) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10403094675) (lf 783715955024183312) (lf 1044928579017981988) (lf 10403094675)) (node (lf 134702859493557) (lf 927840489486008344) (lf 134702859493557) (lf 134702859493557)) (node (lf 68725718605853) (lf 1117002671233892410) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558125) (lf 891820491177246788) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959660571) (lf 136347495456812) (lf 891803992932794406) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 1116991674104348700) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638257863) (lf 9298140915524447191126) (lf 15638257863) (lf 15638257863)) (node (lf 3219847) (lf 846753699786227720) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3506491) (lf 891789696731217932) (lf 1335443)) (node (lf 15100813457) (lf 5756068777307456864272) (lf 1044938474623041596) (lf 15100813457)) (node (lf 15638012101) (lf 136347495432236) (lf 15638012101) (lf 15638012101)) (node (lf 8657969257) (lf 1004400583371014164) (lf 8657969257) (lf 8657969257))) (node (node (lf 9887652997286160605194) (lf 3178857) (lf 765693306687799316) (lf 9887652997286160605194)) (node (lf 25841409253391) (lf 927851484065415184) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443285653) (lf 138551888347260) (lf 16443285653) (lf 16443285653)) (node (lf 16577781943) (lf 1004418176765280294) (lf 16577781943) (lf 16577781943))) (node (node (lf 1243008891726479364) (lf 89620398571544) (lf 882808885621522468) (lf 1243008891726479364)) (node (lf 93696104730989123407855654) (lf 9150422813661565763608) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12987084341976450695200) (lf 1080977167783411776) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606975676) (lf 1098986069003329604) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1286173) (lf 123157383241824) (lf 7231970447087142141994) (lf 1286173)) (node (lf 139100906021045) (lf 1008892084880932892) (lf 139100906021045) (lf 139100906021045)) (node (lf 132506789404873) (lf 14965792804) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260685) (lf 103358119837704) (lf 3260685) (lf 3260685)))) (node (node (node (lf 107762072780933) (lf 3342661) (lf 6936741460621285212172) (lf 107762072780933)) (node (lf 1368103) (lf 900805697044971536) (lf 1098993765584830546) (lf 1368103)) (node (lf 13624713357) (lf 1008926169741606956) (lf 13624713357) (lf 13624713357)) (node (lf 16443662515) (lf 91263693275172) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154239495) (lf 3178869) (lf 846758099980615700) (lf 3154239495)) (node (lf 1433745) (lf 9150593946049359642640) (lf 1433745) (lf 1433745)) (node (lf 1761433) (lf 900822192269770806) (lf 1761433) (lf 1761433)) (node (lf 16712130745) (lf 1044940128319766570) (lf 16712130745) (lf 16712130745))) (node (node (lf 6641530511650192507012) (lf 819744752848519196) (lf 1044946171204288548) (lf 6641530511650192507012)) (node (lf 35737953558553) (lf 9150512885654113337368) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892515) (lf 981897981886939214) (lf 1892515) (lf 1892515)) (node (lf 2105535) (lf 111057922941002) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736230924) (lf 109963645575226) (lf 828760194145517618) (lf 85837127663781805736230924)) (node (lf 70922862534689) (lf 8043744272225569259548) (lf 70922862534689) (lf 70922862534689)) (node (lf 8255283307) (lf 105015708942344) (lf 8255283307) (lf 8255283307)) (node (lf 3490073) (lf 1098971775351734280) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271623) (lf 3342673) (lf 7231970430594467725324) (lf 13745036271623)) (node (lf 15570763942) (lf 1080943082922672144) (lf 15570763942) (lf 15570763942)) (node (lf 1071978770998050958) (lf 109962840244270) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028083) (lf 108864469516324) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 18143082815497) (lf 3506557) (lf 765703198936973348) (lf 18143082815497)) (node (lf 102816619585683) (lf 837753097467297816) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 8265105215404137693238) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 1004410481391730744) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 100066497314860) (lf 7231925408891845099558) (lf 14429905047)) (node (lf 67623924949035) (lf 85766202294300) (lf 67623924949035) (lf 67623924949035)) (node (lf 6778560549) (lf 1117024662405972080) (lf 6778560549) (lf 6778560549)) (node (lf 8658034801) (lf 7248535644) (lf 8658034801) (lf 8658034801))) (node (node (lf 188431) (lf 138549404860480) (lf 7748479288848530505784) (lf 188431)) (node (lf 178125514752004) (lf 95661806960684) (lf 178125514752004) (lf 178125514752004)) (node (lf 13429788193594314408036) (lf 134153237331976) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309861) (lf 103360267517960) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286727) (lf 3162419) (lf 666609713080860684) (lf 286727)) (node (lf 6509830173) (lf 1008923977362178134) (lf 1044936275868319800) (lf 6509830173)) (node (lf 127008023109831) (lf 109963645501484) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943823) (lf 1044940126306500620) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 3375457) (lf 1044916484390027284) (lf 13624254603)) (node (lf 33538124898317) (lf 9297978747454954586128) (lf 33538124898317) (lf 33538124898317)) (node (lf 16309248211) (lf 13423247424) (lf 16309248211) (lf 16309248211)) (node (lf 8121147447) (lf 765703202493775910) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 89619861864464) (lf 97862709297188) (lf 14161207443)) (node (lf 1098981675520925874) (lf 1116991673835913240) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1826911) (lf 8265105217603160948794) (lf 1826911) (lf 1826911)) (node (lf 68727329366077) (lf 945863680263340100) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107127819) (lf 95668450885678) (lf 9003056034351061729318) (lf 6107127819)) (node (lf 35738222026797) (lf 7896026204447548293148) (lf 35738222026797) (lf 35738222026797)) (node (lf 16577781959) (lf 9298239994716249522262) (lf 16577781959) (lf 16577781959)) (node (lf 3285391) (lf 76973061799944) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 6272640659568023879692) (lf 1409359877)) (node (lf 319523) (lf 6862873421732043227152) (lf 1098981670956924988) (lf 319523)) (node (lf 12175328519692063694914) (lf 119860189937708) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 140753663541480) (lf 1004410478975811604) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731940491) (lf 3309929) (lf 8560090972305744085012) (lf 9731940491)) (node (lf 11142328850567594852390) (lf 1080973871396290576) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12618104422856248672326) (lf 1117005969366122574) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528440393833) (lf 122606687453222) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 99516339626131) (lf 819744752580083736) (lf 103360267517988) (lf 99516339626131)) (node (lf 101717107957911) (lf 1008889885857677336) (lf 101717107957911) (lf 101717107957911)) (node (lf 942181) (lf 1080981565829988416) (lf 942181) (lf 942181)) (node (lf 1056891) (lf 1004418178912763974) (lf 1056891) (lf 1056891))) (node (node (lf 18143888187405) (lf 138550546030716) (lf 8560136020396645777450) (lf 18143888187405)) (node (lf 138551150198964) (lf 927851484870721564) (lf 138551150198964) (lf 138551150198964)) (node (lf 136905372803301) (lf 127558314950719) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408145) (lf 6174310408) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 8560054939110678544396) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 8855139796094808195088) (lf 1099005860212736104) (lf 10847144907794593103878)) (node (lf 1654924) (lf 1117015860944044076) (lf 1654924) (lf 1654924)) (node (lf 16846315699) (lf 122606955348004) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 3342709) (lf 882786896999645204) (lf 9731956871)) (node (lf 1466419) (lf 9298275985030361579536) (lf 1466419) (lf 1466419)) (node (lf 1843401) (lf 1008906378532094006) (lf 1843401) (lf 1843401)) (node (lf 17249018089) (lf 122606955888682) (lf 17249018089) (lf 17249018089))) (node (node (lf 3691192343) (lf 109962102800412) (lf 115455969345572) (lf 3691192343)) (node (lf 12416639157) (lf 8265123213309972791320) (lf 12416639157) (lf 12416639157)) (node (lf 1990819) (lf 1135020369217814606) (lf 1990819) (lf 1990819)) (node (lf 2056383) (lf 115455097012306) (lf 2056383) (lf 2056383))) (node (node (lf 103914654638221) (lf 1008908582051905594) (lf 8560136024794692288562) (lf 103914654638221)) (node (lf 11806492703664705601568) (lf 8265123215508996046876) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8255266891) (lf 108864469516296) (lf 8255266891) (lf 8255266891)) (node (lf 3490077) (lf 846777889042399240) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188959098322862084) (lf 3293523) (lf 8560172032700990390284) (lf 1188959098322862084)) (node (lf 58827026571307) (lf 900815592649768976) (lf 58827026571307) (lf 58827026571307)) (node (lf 6510206993) (lf 981894681607225390) (lf 6510206993) (lf 6510206993)) (node (lf 139104664576181) (lf 115461539381284) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956877) (lf 3408255) (lf 882796790993436708) (lf 9731956877)) (node (lf 6863008549520194945170) (lf 981868287690637336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357961290) (lf 9150666024534118629430) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980598971) (lf 1004418177973239864) (lf 16980598971) (lf 16980598971))) (node (node (lf 31337759301653) (lf 10939269164) (lf 828753598149492774) (lf 31337759301653)) (node (lf 94905178124558541550600218) (lf 981870486713892892) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 134155989721284) (lf 8265105228598277226574) (lf 134155989721284) (lf 134155989721284)) (node (lf 8657969217) (lf 127556167499880) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319055) (lf 119860189937731) (lf 9002857885863061717048) (lf 1319055)) (node (lf 1646789) (lf 12080119852) (lf 1646789) (lf 1646789)) (node (lf 13429788191944845590572) (lf 122604942032908) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3260711) (lf 909834881834975240) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 8559955859918876213260) (lf 1138821)) (node (lf 4362346513) (lf 1135026963804553306) (lf 882808888305942588) (lf 4362346513)) (node (lf 8486466157489772093634) (lf 1116994970222805036) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040714415) (lf 1098983321835044876) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 3514795) (lf 6789149498030877360148) (lf 13624369291)) (node (lf 59927477723173) (lf 109960826978320) (lf 59927477723173) (lf 59927477723173)) (node (lf 2007251) (lf 136351522422848) (lf 2007251) (lf 2007251)) (node (lf 7986667575) (lf 1004403883113906214) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 927831143100301328) (lf 882806686598234148) (lf 7748434236364146507923)) (node (lf 1499191) (lf 7600878297068635340824) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 117661166649408) (lf 778319) (lf 778319)) (node (lf 114852675792889672658288700) (lf 122608700588100) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550643867) (lf 1008901984982138926) (lf 801734199408476202) (lf 12550643867)) (node (lf 68723570860077) (lf 7600896313666168111132) (lf 68723570860077) (lf 68723570860077)) (node (lf 1908841) (lf 9150666044325327929434) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 846758097832804360) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 7231871351402665394188) (lf 2483134469)) (node (lf 1400995) (lf 8043465042451602014224) (lf 1044942872938086468) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 138551887888428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896979) (lf 81370236551188) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537279629) (lf 3244397) (lf 7453313349478921994260) (lf 10537279629)) (node (lf 11745452175) (lf 8043708236831480463376) (lf 11745452175) (lf 11745452175)) (node (lf 14430134471) (lf 1008926175378800730) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259515496) (lf 860288695306485802) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537345173) (lf 981874339165716504) (lf 891820483057057828) (lf 10537345173)) (node (lf 135801968418983) (lf 963880281621315608) (lf 135801968418983) (lf 135801968418983)) (node (lf 876579) (lf 1135026961187029056) (lf 876579) (lf 876579)) (node (lf 1007727) (lf 108864469827654) (lf 1007727) (lf 1007727))) (node (node (lf 51129237020685) (lf 963870386754863158) (lf 8560172049193664806954) (lf 51129237020685)) (node (lf 1564735) (lf 1080973872201596956) (lf 1564735) (lf 1564735)) (node (lf 15638241481) (lf 122605478772744) (lf 15638241481) (lf 15638241481)) (node (lf 3195157) (lf 828753594659684360) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764917767) (lf 3195211) (lf 6936804511016068513804) (lf 4764917767)) (node (lf 15503581351) (lf 819734300642869264) (lf 15503581351) (lf 15503581351)) (node (lf 5302214727) (lf 1135043453861691436) (lf 5302214727) (lf 5302214727)) (node (lf 68727597867123) (lf 105015708942372) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706443) (lf 3449251) (lf 9002902902068126203924) (lf 13892706443)) (node (lf 11289920813158002606098) (lf 900805697581842456) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1646745) (lf 963880283634581558) (lf 1646745) (lf 1646745)) (node (lf 2056315) (lf 1004410480989077554) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 1008895937198424092) (lf 127550597431332) (lf 10268893331)) (node (lf 16711622839) (lf 8855446045267516456984) (lf 16711622839) (lf 16711622839)) (node (lf 7852597349) (lf 1135024767264325718) (lf 7852597349) (lf 7852597349)) (node (lf 1958111) (lf 115455969452114) (lf 1958111) (lf 1958111))) (node (node (lf 846764701413228692) (lf 13422297123) (lf 882803390747803698) (lf 846764701413228692)) (node (lf 614467) (lf 8855446047466539712540) (lf 614467) (lf 614467)) (node (lf 16846250187) (lf 122609640030216) (lf 16846250187) (lf 16846250187)) (node (lf 3440927) (lf 945857082320945160) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1138699) (lf 3424599) (lf 8560199054298754662412) (lf 1138699)) (node (lf 102816082649227) (lf 927840488949137424) (lf 102816082649227) (lf 102816082649227)) (node (lf 184724396556304) (lf 9150512897748741242926) (lf 184724396556304) (lf 184724396556304)) (node (lf 139104933028021) (lf 14966030372) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1543675923) (lf 89619861889040) (lf 91266713174052) (lf 1543675923)) (node (lf 8929061901273685835922) (lf 1134990677302935576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410684874907) (lf 1008908577555349562) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 1099000916973879352) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345598984) (lf 13423370284) (lf 846767995585265702) (lf 10330428900450345598984)) (node (lf 103916399583387) (lf 1134992876326191132) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047274567) (lf 9150566958536455831630) (lf 7047274567) (lf 7047274567)) (node (lf 17249050849) (lf 134153237332076) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269903) (lf 131954818441328) (lf 882806689282687032) (lf 1269903)) (node (lf 1876165) (lf 131953475846188) (lf 1876165) (lf 1876165)) (node (lf 7584211047) (lf 860285394758287372) (lf 7584211047) (lf 7584211047)) (node (lf 3244331) (lf 1098986069003108360) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 765688905285795852) (lf 1204359)) (node (lf 10805813393) (lf 1117015863829921888) (lf 891816087560699964) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 117653516058668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211053) (lf 122605478903828) (lf 7584211053) (lf 7584211053))) (node (node (lf 24740957921293) (lf 3228003) (lf 9002758786880050085908) (lf 24740957921293)) (node (lf 11068532865973856059428) (lf 1008885487811166224) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16443400341) (lf 119860190675034) (lf 16443400341) (lf 16443400341)) (node (lf 16712130743) (lf 1004410480183771174) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182728842672787832836) (lf 1080953530431176720) (lf 101161244229668) (lf 10182728842672787832836)) (node (lf 30239992635415) (lf 8855256894083166552088) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827023) (lf 136352864600128) (lf 1827023) (lf 1827023)) (node (lf 139105067245757) (lf 107764958199876) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550627467) (lf 12080930880) (lf 828755796099006506) (lf 12550627467)) (node (lf 68723839311901) (lf 109961632284700) (lf 68723839311901) (lf 68723839311901)) (node (lf 1621361843598311524) (lf 9298240000213807661152) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3260681) (lf 1098959680723648520) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 747674511205515276) (lf 4630814725)) (node (lf 1315106069726666786) (lf 9297843639466133225488) (lf 1044946171472969802) (lf 1315106069726666786)) (node (lf 15772377291) (lf 1135020364117164076) (lf 15772377291) (lf 15772377291)) (node (lf 7718199347) (lf 122605479493652) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 3285391) (lf 828743702544842772) (lf 3154255887)) (node (lf 16040452239) (lf 8265105194513416765456) (lf 16040452239) (lf 16040452239)) (node (lf 9076798001593970114710) (lf 1135030263480287328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417144) (lf 1004410480452206634) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 99516339626117) (lf 1134996726496591896) (lf 1098986069003108388) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 1117002668952191000) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 1117024657037197376) (lf 1990885) (lf 1990885)) (node (lf 2105595) (lf 122609103241290) (lf 2105595) (lf 2105595))) (node (node (lf 85837127537679366701088780) (lf 1116992774085738550) (lf 93465736871978) (lf 85837127537679366701088780)) (node (lf 516143) (lf 8043708243428550230044) (lf 516143) (lf 516143)) (node (lf 16712016073) (lf 122606686879752) (lf 16712016073) (lf 16712016073)) (node (lf 3326229) (lf 828755793682972680) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3211601) (lf 828739303424589836) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 927820693310373904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717255) (lf 819750793988456494) (lf 131405532717255) (lf 131405532717255)) (node (lf 1675407239156768882) (lf 122608163455012) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 7600842263877932630150) (lf 3219847) (lf 1098959680724238356) (lf 7600842263877932630150)) (node (lf 133602945179827) (lf 9150287705672744402968) (lf 133602945179827) (lf 133602945179827)) (node (lf 16711950489) (lf 1117002670965456950) (lf 16711950489) (lf 16711950489)) (node (lf 8389615675) (lf 1044957721042681906) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 95668450738220) (lf 6789167522324991524902) (lf 12282159251)) (node (lf 1116994424628740248) (lf 9298239960631389061144) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7315693637) (lf 1135026966287581274) (lf 7315693637) (lf 7315693637)) (node (lf 8658067577) (lf 1099000918718709842) (lf 8658067577) (lf 8658067577))) (node (node (lf 270363) (lf 119857706909760) (lf 1098976173398786098) (lf 270363)) (node (lf 1663171) (lf 9298275991627431346204) (lf 1663171) (lf 1663171)) (node (lf 68726792478765) (lf 127558314950664) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178789) (lf 1098979471933243400) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2885804043) (lf 3391835) (lf 1044912086612508684) (lf 2885804043)) (node (lf 837765199679471754) (lf 1080962876280012816) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033618214931) (lf 109963378065462) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549861) (lf 127558314950692) (lf 16980549861) (lf 16980549861))) (node (node (lf 3422740499) (lf 138549404860483) (lf 846770192460890148) (lf 3422740499)) (node (lf 103915996995733) (lf 9150368770466037219352) (lf 103915996995733) (lf 103915996995733)) (node (lf 1126021967331803290) (lf 927851486883987514) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727732084845) (lf 122608163717180) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12416393365) (lf 123156241842220) (lf 882796792604295206) (lf 12416393365)) (node (lf 138001260109979) (lf 109963243651100) (lf 138001260109979) (lf 138001260109979)) (node (lf 7986798631) (lf 9150666037728258162766) (lf 7986798631) (lf 7986798631)) (node (lf 1157563659344281824) (lf 76968229961736) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1564823) (lf 963883580894396494) (lf 909828287046959160) (lf 1564823)) (node (lf 56630687883271) (lf 100059853537324) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449960495) (lf 860290892316508172) (lf 7449960495) (lf 7449960495)) (node (lf 3457325) (lf 115455969345544) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p36374 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a3c8c79100251e363c680128f131e2400947858f0a004a3c0c78100250916116855d04890da61dd836886db0eec1b6436f87760dba27ac51309e913c628984f0895f145425744b38a2a12ca258c515096112d628a84b488630f5c218443587ae10d2217c3d7085d121e1ec84868a4f1444293534384364d0a99ec3c126791b1628d86c4a66308dc998532787824c9a971c77125c54bf632892fca5670f4c95952bf8ac24afa96fc3bb25bd4b4e1ea92d2a5cf146c973529b87824a6a162c3c5058909fe11b827e850708dc1414281846e0a0227cc51b09f111161ef844488cb147c23244638a3e118a234c51f08d10cf61e1833c86830f0c1a0434387860d0a1c5c3c107150e161e0838487070f041c1425f846a097a142c23705090bbe11c82ee85e708e4179449387c2124a20ec3dd083912fe28e84be86770f0c19d433f87860cfa17bc23905ed0bc611c82f085eb08e417a4287846e0a1a20fc3dd083d106e1ee841a882f0f7420b441987ba10629aec60b24d5140628d850089fb146c27e44fb8a3613ea27fc51b09fd14a628c8528a68f0f749a3531b846e4c6a0eec23903b94ad61e192b48f8b235c3e247d58faa07a29adc03d07d94d660939357a6220fb29aac5450d0d21e644b88789033235c40c53538cc24d461f6934f908a23329a6c0fb07d54d2e0da903ea6931ef4466534780c6164c20f534584721bbc37482f681b3036406a8028a68714443b88526a6831bb439347d190761f42999c21b26654cfe1118182a67b1bbc1c2533b8c12181c2a853398786056c19d48d591ae235299bcfe91f1a06d47cd53358e821d2439143eb87a600f4092931107d54cce28887710a4e4b94933533187be176c2a8532f808217c21c3c3c1070d4cb60f581f503054cae0f9820103051646994821d03ea075a2c6c5910b1a1d6a16bc23305ad4ca610e8182a64f1bbc1c352db8eea4b6a992c071264722bc3d0c88d0f414c8605f82b28c7315fc31c83210a7209443cb88a487130f041c4531f87821bbc1c4531d832e076298dc5db01320a12642c5590b3d31f630a86110aa12c3e118807b04e91e0e1498782960715641f54b0196022c0c63e834d19092c0e1a3834b192d2c065878b0106922c0a1f4c03907d11e0e2af85cb07a608c403d80390f0521164468844a6334a9c09247bd911a1ef298bc62d0c561d6a98ac3d3036e4acc989d2d72623211c3dfc82d0f7d4c3e110930d8e9a1cfc29446fb8a86151437d44678a32034c233530b8bf60efc05f82b0879f1d8c1dc821b073a0f3a984c76507994c1e1e983e98abe0fa2982c07b258d4c0e2ae870f0bdd4c0697787730eb5203e46e880ea5ff034c079523ba5fe15942b0923aa5ff44f42ae913ea5fb04542494329877a0ca2036c03307d201b497dc79b107d4b8e1dc92e2a5f300cc1f452f787ba017406e841e85d700a493782eb067d4bd6417880391da200a979c1f1040603ca978c8910f9b23943e652ef8dd61ba42a852ed8ba61862975c6ed0e514ba60c484f2a523147c06e9290a5cf1bc424784fca5cb20dc44ac89711294b8e10d83d0a5c301040828028a5bf1b9c0c8836ca5bb0f0437b92db8c0e1d6a96cc6750e4d0776328811505e5076e0ed81eb03b94b5e07d8126a5ab156c12152d38b02016420252d184824a7603788a98fc21e6e46f879a848b0a5c1224787907e1e1c454929ca59f1dd439152cd8a5a4b2e45b87e28f171f8c3c587a5258d4b2638685eea58f00b4962c0e901494b0e424883c87cb0f4c1f252c18e1a198a95fc22d006e0a6412252bd8b9217aa1f6c3d307d94aee05d81c9039a081a95cc3e90bde4ade42088b791a222da3c9c8450f261fd63f382408f1f1e3c46586628f0709d43fa8783107a0fb295ac6a902ce0cfa42ac85511ba20f2959c563007a0fb2958c0fd024d4abe2b28244a55b083c0f485270fa623b444752ab87b218cc07e8486a553049c953c7e50f7722fc3dd52a5814a11c42f552a3836e02aa950c1510d1a05dc35f87c7112e2362367c81711da234a362c6ed09f917c604680ba8bdb1b14367875a8a5b17c429685eca53f17242f7529d8a66167a94dc6f707094a66298859ca52f023415a8282a52b051c011810501e202ea082c107020a081a949c80f11ba231a943c579000e167c3f5d2870fd54a4630b846688d7147c30b846a8e5b0a44882472b8e561cfc396527b80c200a2931c2390606498a004c009000649ea947c15b06a2060a3f9c51f08cd1e5e3cb87f2a51b1fc4428c88d10a14a2e46e885490931e0c4244007800e00042bc824ea5132124943c8dd114d4a1646e87f4a507212c42b486d8f1e21b2940c009000249fe2bb8402a4fb1e1c45448118f1e2042425c787109549ee2e48432a4f32164468886aa4ef215446e88b28fdb237c3f652758ece1aea939c4a3204949c646e87ea8fef23443fb47b191861ec20b0c16102ca00a2937c16302be00a2936c15902ae00a2935c51b0872119a934c81f11da2382933c3b9079d499604f80eca4c7042432382f2a4c307b40fa81d8a4bf07bc0fb81d8a4bb0cb41af4241845a090292dc2350a8a0ba412f52598e8e1cfc0cb8386a4af47ac31191eca4ab1d1c3a2925380b6017c10343e787a60f9a7bed2531efa00b4018900e9efb494c7c880371ef9494e017803500763dfa928c21b0799) (ReplayFast.packedGroup 6 0x1fcc3a193fa994b325c5c393fd2856330c5c38c97041a31749bf8837105a329466087750e52113c9fd86d70dda4c82652cb8708da329465793710a0a50b2a1cc39b283950de3e2883307a150d62ed87f2a85f50bc540943398ba26b44d5943119821dd4394872b0e9618bc2b485a925dd50c623993e0a7431bb49d053df8eea4f7aa17ccc328564f82a16ccb908724efaa15cb87192e50a610693b3106e22542849342a84f1ddc29453cb850609fc2ed93caa84b21dc4495423881611a2a10c4a708a5507e43f8890a83b499c0e193d78f9e20da0a6d3d707d9052e0a6814b05ae20443c653a9830e4ea2a0dc193032a00a29d4c399275150660a78176a82f081c19a82c4a82b065c98f5413832604c40eb54118e821d24394540f8bde1eac45d540d8eee1bbc394540b89f612640eb46a18d421d6aa04c6f3070e192e325875aa80f180c15854058b3e500e93e87e0a8031bdc1c4530598ba140c98281d8a7ff061c1c881c2a7670e7c9d94273873209ca9fec39b17f14fee62e85050e521bb465c53f9830e4ea636f836ea7471df42944c5da7520b2c9d493a318ba32f49fbc77d26d54ee63b293f098bb2a041c6821908de32bc64b937f105e207c9dc8c5d19854ee69d186fd075e065c9dc8c97071a4fd62819332a7e70fbc22453f1a4ce1c64465883098bb4e8c5fc83a919164ea41c693eb19720b24373819118ba4fbe135836ea7cf228c43b84b4a7534ea49f353ed8eee4daa9f3ccc127ce32f29f5c6ed27d306649d053e7a74611cc2368a81195e4f9610f80b725fd4f8e05c814103a94e8e9d193e1a75232f29e6c189030e32e464586ed279922d693e88b4a7470ed49d18cc105961dd454093df88de329465793dd8b7a4b529d1d3a307694f6e3bb936ca7b3090c9ebc7e9108d4f560fe8182a7a70f349e8d36902ed4abe93783408d2b1be428046018d2e055425a42738dbe061c1dd85090ec6083c288888f1122207c3e688cb06de0db40e081c30e321c5c957807b0b9618d407d85eb11664a14407889b04e60b5c34a860111414f3e0ad833e85db1bcc0cd82ed07154f3621c93cb834613fa9e4c7cd0fa94f1e38c93c58fa223a29e1c1910dce0dba9c4c803103e4e2415853c18cda1c8a9dfc3ef08994ef60ad8340a77709fc98d80b1089d4ee665c86f927414ede3be936ca76b05440bb53b38eca499a9d8c58708c54ebe0cc84fea75b164c20e53ab83ee03ca9d4c4cf19494e9e0c48507274b1b7427953a3970e11b465793a30a0a32e4376843909fe068c1d653a3992e0e3499953a1887213fa9cfc561273b0a6495f939ba59617ba9ccc21d026e07529cbc43d01354e5621c9290a6cf2304401881f26ce0ac29c9c4392723068c37c84fea71f08349c6c76f24cd4e2e1f78452a7131cdc1b753878be60ac29c2c7b3106d4e0e93382a327031ffc41a537f8ee2499a9bec67f0e454dee97881c2a6f306240e153778942114a9bac0d326b94dce0c381c2a6e34ccc64b536f8e5e499a462c83911894db611385288f871f343e1536b844214a29b4c7c7106d4d9e0f2836ea6cb130420e53638c060aca9b0c86d10854d7e36e84f0a64332e421588dea62b149c38c88cb11214c264658718a60b066465c52f9826200a2974c1e911494b6e3058468a5b3158c9a952d7816200a296ac60b0c5d4b063b192bb8a12149a95cc1150ca20bd2957c7170aba1c6294ac04125294ab602092ba85d70f0c17552a38a224ab294bc3d3257118e6117863880db0f4c036527f80624b42932c035254549462ae92c09607157496448f584164992479c033160523c637592da91df0efc99048ed87724c22475c3d325f1239601e931491c70a4c98248df8a264ba246ec3d524fd235e01d92ae91a308b496a48c3807a4b5a44bc77325b1223611b9296847b08b411e43d187720f42158c3bf056109d6118827484e708c4139443787ae10da200c3d5080110161ea840486570ef41954251845e0942127c22f049d0936117824c85670efc15942ad877e0ab2219c3d708650c9e1de8326864b0ef4192436b87760daa157c3bf055d090e1168242847f08b411f42d984660b6216ac23305a9220e1dc9250879b0ee41e643cb87720f2a1e4c3b9079120ee01e83e6890b0f64242440387aa100a240c3d90901120e1ec848289e7144c27944ef8a2613ba3ebc83b0fad20e641d8838905320ec414481d90762072406c83b10191f2641d87c883d3225c0f447cf912e1f3a416c89711051ece44b87b28f8f225c3e34013905a004a415c82d10551fa641687e88f5720b43d547a3905a1e8a40ac82d10291e464468790911722344454865911a21923d4c88d0f5121be446886e9013230c40447ff91861ffa43bc8d710ed232e47288e290ff239443f482191ca20823fdc8e50ff5228647688a08f2b23b43ca487d91da21f2439c8ed10e5207e476881e902f23b440b48bf917e232a444c8bf1111221e468888690c32344430485991a221623d2c8d10f49181646f860490bf237c42f489b91ba226a3c0c8dd0f0121a646e88688e7b23d439e48bd91de1cf2452c8f30e79228e478873c914323ac39e4605917a181229cc8a10a71227e44f8538913b227429c489b913614e23eec8a50a711f6e451853883d31f6c0f447d98fb207a23ebc7dd03d11f4e3eb81e88f2b1f4c0f440138f2a)) (q (ReplayFast.packedGroup 6 0xf0c08482f6aa5319f436a5527894a3872a92c0fb0249548e0288070aa4300ec0b9948aaa3f152434354bb82d652eaa8ec49f1cdd4a9601f92a4aa3701440b98070aa330f041e18f2529963b52a8bc08d050d545603d80a4aa271fa412055118e9e0f043ac83c3078a54442a185dd04be007413f551187820f1414682811b81543e3ef87e70fc221243d0927d2a1b237403784710b39542e037859d01c2186c166550980621f7c468550787820f14a82c5db01320a1aa75d4eb0909540e01888d0a947528c9285501a8061672a7fc5cb113553f61318e20a9f7174421954f9806200bc70e54f78fbe090aa7ac86d109d50162ad940511a153ce2b28242a9e322a412054ef8a2e032c0f44a2d945a0d2451852a781f64a9aa76c5651ee553ae43787e6a9d31e443f354e787860f14a54c59300c6097a749c03b02e64a9a724c543003a097a710ce931c423924a5454e58dfa198aa71c56104824b2c94f4e499c924f5e01f8567254b4f641f64eb18fd2090a754c7df0fce1f8c94587a9116e4a942194ea5a7ae070274ec57708013a6604385d108693a4e7548e4900763a74758856504863a747588e931c921594752803b0fce1f943de88bf1d313a76724803b09423a742b394e30fce090aa71ce490ace00eca70c84507d93a6609386630dfa3a62a6cc1a729b5317e1cc8c0c95f7317c1a58afa9d33069c1e081b907663a62749c63529b23a4a752c0fd01f63a9474994df87820f0ca6ec1150ca20bdaa6dc6fd076553661e083c30c6218cc17b81151d49535e11e94c7a98e0292a6ad2bf0fc622dc2b085eaa9a734fc1a58cd0901b203439e54d187820f14a5f4c09984e0d1c60454cf824a4d2433054cd83a20eb2a65c64705e1532603d80a8a98f1e943f154c5878605fca61c6cd06bd53065be8b7b07262e22a5fc08d04fd52f60db8126a54f049495388d0a9771ab41af54b980a21012a5bc03b296b0494a59d2a7048552c62bb8c84a95f00fca3454ad8b0e1072588c63f02061212584cb0b1612140c58854ab98fe2c141a38c8ea953128c74e54a7917e1982a52c661294722fc3f254a18c6a1982a4fc3bb0dbe2282a4ec817105d526ea4d949d1a9211c4556549d88e611b4553549b955e352c2378d60a93300fc3c983e48c97193c32554978dbe1c62a4ac03b0479524e34681510969524604980890899523e05b81d9843e0762a46c0310aca522e03888a904855226027803300e249ee97d83e68f8f081c087927a8f831a340a88769042a05d43e087c710e6236425a86bf290f0fec2cb8428a90b068c37c84fca90703340678028a9030894a13547f91ea4e169c283d0a8fb061c36f836ca8f71a9c1a1547987de12a2a3bc69702aa0caaa3ac3a104d64fe2a39c509038551c60a8868d096551be40c8822a8db0b3ca35c65506252bb62368aeca8d3159c1f64caf873232ba44cc70d244d207640e8898a8cf49bc01482dd067d4b86046823725c151966b3846d1a99518e2368bb6a8c3083c0c4850526f74dec2934c4b8696053c5bbc68f06552dbe5b78c4b0a0a2dda5b7c5030a122dbaa2fcd5d0a0635aaa2ec167097d516e2818ae0a8b308540bb54578d1a1aeaa2ac14f02a2300a087c113021e081aa29c197074a074aa28c3c1032e081aa11c0db0c16508aa27c197071151365588d6708e23532a25c0b907f2114a9f1c46f1a514c869f19321005151263b685e30dba140c38c53fda7fa1cac34189aaa88f094c16254358506183ca1a5445a88a3674565846f1afd5116a22847308e235eaa22cac708da2ae2a21c61701ba11a29cbc0d7272d51061c7826b278550fe2398d62a87b1704133543b843e4bfaa19c36f285a499aa18c21b26ff09ac1c786e703224dfca17c36f285b20844185381a7020a82a15d2f5056150561d49414a813086c9bf53ff8dde0ea439453fd875626aa9fdc26b071e0a843fc87ff100620d4158873324cd4f866b193df956211bc6a653cb832e4c9a97cd2f903464f2c1c453d187de4f3621c84489037055434b81e910360ca29e3c12d027600a20eec1dd033a0bba9b8c04f04a107760ee937105e14f162ec8284a7331b7438c53718c9e13f20c9c19302620ebc0eb5321832604c40ea530b82120bba63bc0c1017e31da982c26b26154b5e0cb81d682af07d40ac815727324f8c96b52f98882068427f4cc38872330a3e1c7c3037941a637884f899871cfc3a18cc189fe32f60fb87f299734f140e14caf830e1b7c9e381c2992f1f143e94c5d808202ea5fcc3bb103e1e541b68149059e0cfa5c3c1f709fd2a0605287ab108d26b693e883e935726ac4d68a80935750cc66189ab17f20e7464b49ab935626b65c3821f18ba02dc92f80f293572e1c66093f7197a2a044d593df198526ae54089ab03de32e464b49ab970e33049fb8cbd150211bc6578c5d135a26ac83480b90162325c97c8cb9970e33049fb8cbd04324dfc41b889508de32bc9ae8cb90a064d0a97cc1f701b64be40eb506999822e1c9fb8cbd18ba4c1483480e91fcd3306660943115024c8465793e5170d4c8623693e0994b4f441e84c8b878250225c3d3e12856330c5c38c97041a3174652809d17f20e6c9bf88370f9e4c8466087750e524fec37793ff19154c8664b8b87285e32945fc839b013a50ac6618771041a11b465780d3279a50742828cb90872) (q (ReplayFast.packedGroup 6 0x544e9a880fb2a5a2334aa48e890c6a544aaa4c03d01f60f041e183ad2a92069c42387bf024205aca61552d8f7a54b2aa4d3071d0554b61e088c3034e0eb29a8c3c1060a0c1c70e8e8901f600f431a9513119a1ef409381a726a20ecaa89c563007a0f0433186fd0766069c9ac53519d1218d42b1803d0dfa4d443314053845e01fc02980128bd3544c2f448d989ce121a2f4ce5111b238742f495178206126473745e99c3a551c2f484a51d1117a600483190c6a17a246cce5100120c6407d803d11b239bca8b81250f6a203c16b8635092e3a22a8bc1731b7154363cb8846a9bf14cc16b48d9807a03ec00483190c7e17a616b94e11025020604095171cc254b42f48e8906060c0470e88d91c3a396c01e83ed108e1efca8648c9a9a239322f4c0811cc2545c6f6952d119254ac2f448c991923a0a7adc7810f693d0633187111ce523262a48f411c9a172ca6f8e6f0c663d6c70e82ff1cb61c3c1488663119222dc9814f5ba9be39bc3198f5b119a198c3868e72aa5b537c1e083c326160bc432384a8aa3349c4127551781023984a89c55f1d05543609381b91ce5020604085672a17158478f52a18fce1ef409381b91e25498e2e585ea9eb721149594f4587da4adc2f54081a54a020246cc0f51eb517a632a94df09510536027953a810317a40a694df1b5638047868e2b00763d14a859263048618cc07e83d9001208bc1db87df0fce1f9443487bd117e121424392b1024a1984331868d02a21b74283818904121d7c35f92a111b2013c41681e90f020204279526381c200ec9318008aa170384167803b0012546479282fd1dca498e12187e70f42372c027817300d53d1678f83c529a20b3475e861b051a172c45a45e9a9be0f041e192632a564c2c318854905f60bfc9528e011e1a3c947728ef91e820f6475e8289047e1f7c3f387e50fc61e8445f88b71b9600c47a28ef905123c941e282cd0c3617a478f4f458012013c93883c1078603840358f452a160d1c1a68bfd07261972a85c009045e0f041e18bff181a539e125827111353d1600483c5049a0d1c5f345e98e1e172c2f44eb19d62233a57cc349069a2be27a0c3c1078a545a79bc04f00e13cae35a86609e333c64423414d9e5600fc0a688d09e57537c78683d9001215e411783c107860f1479582ef26160bc40118e2b0c62152401d828711a23af43ef889b0b963c7a795ce011e56234411f803b1c56534417f952c9e57372c3f0927d0fce1e840048579078a013c018950a9e331fa44684e2185320902581c5cb160537ce27384349b9f15dc028950c916b08fc96585ea8f17014478c4009916a1e2c2ad80091be6388412087e124fa53f47a08dcf088e3d146f04e219e82373c2238df3001222d43c5855b1c42539c79b8f2b0c461724a88c5eb1d83544c45d4dcf9d8237cc00488b50f16156c12087e124fa373ca7ec5771c0b188c2ce4dcf9be622d4004878b0ab6388412087e70f521e84a738dcf1c0a4b1c074800b00dd4b460548507253d4a0e1e282cc9d8337cc00488b50f16156c71094e71c263cdc6f0805101d24b426f9c8b51c4239247608df305160a647664df39c42392445a8df3051a384a760c78b116a3d049418e211c9200242ad94fd29ce1d643a383c5088e18bc16680e11e8a0a34760950f8aee0144311950980de4c8c2ce4f458f1622d471094e71e6e54247a2857700a2115c4248402a50722d471092831b62111ca888de0a507388472488b5051637027a0c0091e824a0c6e5878b1c42539c7838577116a156c028950f04814a0e7a08009116a1e2c2ad8241116a1e2c2ad814c9e8300247a088b50f16156c1f688470fd2002445a88d10f153d067108e49116a3cce75e828d1e3d002645a8031006e00fc3c58e2129ce372c6d88dcf1bc2111c0048dd29e33115c201478ba9fa3dbc45a94fd1c421e2c14695488f1753f46ed954b0f163c6494188470fd252c445a478ba9fa399c3c5954b1c42539c7998ddb116a00c42238f4108ae55347638087051a10cc45a951310b9552e45a94fd0ac23dba3c5d4fd0f163dbaaa4ce491d8d4a0e45a803107d91e2ea7e8e0f116a376c14c92831e8201f43c588b505321584a58c03104814a0ea7e88b51c1e0a642b08ddb0062541c763824100f61e2a940c7a9258d399e2e585c91d8e541c7a048b59cce22d2004c45700124a0c9404e67a9620004a7e8e2129ce39ec73395471cc25524aa554b1916a52c4a7e8e2129ce392473d8e671cc239346dc80512a9138266f995071c11553e2bb859c916b37b474194fd1cf63884a738e672a9a393414985cb116955367248e20916b15542bb86230b3a22d42f5554b9c923932aa4c4471cd63a0c2e48457010e2374a93d283086552c6a7e8e7b0ab23884a7383ed107e49f442387a304c2399c6dc8e572962548c35a81732a4e3a22a7cc03b29f236d294bc70d252d538e38994e2aa8f00fc0198db8aa8b332c1a58d1eaa87152414355418d9617027adc0fd07820f0ca6f82f70c8e3d6aa9fc4e30c661ab4330553d80f601f475e95071e1554ee01983ed25f601baa9cc6ad26a5213e3c7884eaa6f00cc423883f0f4649f4038834b190954d61a5834d17fd39261e083c3078a0a04724827eaa671e84a915531aa62156c2ac8e60aa633c642b38e7aaa5f20643e9552d9d7a0a2477c552b8782) (ReplayFast.packedGroup 6 0xf9a7bac4a11101384622d85230e792efe02c8581080522163198b1b256122067ba874d0e8a146c4408f1d110a3d8c24a8f55088e0fbc7a195af1ee124e628d851f08ae139c5df488591023c746ef8f631c2208140f981fb094638ec0ea81b701e603a41f78a468f1b21b43c64881ab3a24e2414c6350f7e158c1e988c301f6198c3308209031218f416c82d70a0e13c41cc814f1102221440c88290fae312c02993f89cff146428e850f0a36147c6c18d7302aa51c406288770fa524e67ba856307da211c3f482431cfd215635684e280db01b47a18f710b9224e478e8f632b623d5427395b32b463dd431984870022001421a8855260d56ce2e4886b10da2164421843500064c1aad8cf7112723c7428e851b07c24bf476f84991c7600f407d8b09260d24e624a8f5509423dd40368f431ee224e43a687450a36135c7b195af8e46139c3868d5e956f1724273842e8f4f03a422b8ab680db01b47aa87a7093238ea581c293160556a62a484928f4f3dc4ad48e11006a56b4765807b0a3a146c1ef806d1eaa4bf476f80fb05263d8c0db80a90f4e1eec09055a98a3a146c1ef806d1eaa4bf476f80fb1ee2111c78e855f07d501b6ad48e111ee2111c78e855f00da38ec07e83ea80db147c28d95a91c22111c04784451e3a3dc42af854b0eae1d1431783df1272377c28c851f278e135c024949b01c201b2ad4ce7f1ee256b476595a90f521f9c95f55ad8a36147cad5c0990bb61112ad4c0371ee20a64a8a80e91bbd569e32382f4ab4b18bca2d5349807a4acc584d539108d032600e80ba818b031406487809273568c7b1934912722c22a59c371075d24e649c8e3b1ec6146428d934902862b6249ccf751ec6146428d934915b2069c49c81f303f604640eb95a505f23b7c73f80fb0076159408fd4b3023d56967b193491613146428d8b08a693568c3a687450e452d5628e851b2b1d2d2628e851b0a3e105c20c8543003a1112596c6830e4d2c6e9a4866292731d343a295a30e4624e249dc33f06820b7c12d855092733d8c28c851b16123d8c28c851b15b21d143a995a30daa3bc4100851d12722c6c49d8b590286138ca3c8b2f25fa0d2419f8b1c9637146428d8ad903e607ec28f85031692050c0ea80b708de28fa49ccf630a32146c56c87450ea6568c36a8ef10402147449c8b530286138ca3c8b2d25fa0d2419f8b1a95b32b64ad28b4f0a122d52ad2c5050a0e2d6aad1c4a50942125c71d8f1d1eaa03f41f58f710ac239faad0c0cb280d567eac784a8ab3b00fc73f559b8a3a146c2818509178d56669888120a857032c301942aab2f1e943ce4d6d8a32147428d851f1b0636142368d6cab2b1dbc1e5559384360e749f8410b8216124a6fcc51d0a3603d407e80fb1c1637e43288492ab231e3c42154d98c6a03ec1f6883d108e210c40787bf29b1563e1f092fc9c0f381c9a38df0ab1b1be40d18388a7e31d9436e93f0ab17157c7a2463d8c7a1b7c16c53ad80c64eb2a31c3a7264d516ea318bae95b32b64a2d8adaab130d541a0558787ca56164d6859ca75707ac9d555838ef64db2ac0c361050955fe02c824eaafb0b241414df380fa37caabdc29911ad55e61458fc4aaef14d424355758c7618fc1b655739d520a64ab8c56104811fd63d487f49d5301f42e48ea8aadf161c20d556d824e55ae3dd87a6aad31524142556786e24c6aab2c74b09f121be4378812aac71d4431755618dda13e2aafc55b0481530ea6182d8aabb03a4055555b80fa02920c0c18102f6081aaacc5c92aaf188c2f555558af2013c12754eb8c66040ca759502aaa301f4aa855538aee014420155518b9210ca3c5c5770f1553d624394f511b92c3e2e58293161d551e2bc9370aa731efc092545d8d525172a8ec03700623e22a8bd4c30485542e3f687e0a9b322fc16c88c30732198a950d3d70bd10ec62f493d707613d063b583cd11921aea1d8c5e9010200241e083c31daa3804715803b01f6545c18c8ee52542534475e950b1e3e0a3412087e70f7a049c09281a702d63d047928307076219d41af4f418076020476a80fb1c02534475e828d048218d47a052a19c5600eca6c8ef91daa38ac07d803b2541545e01d80fb298a3c9424b8f0d0c7e0b5c40887e529b3542c12154c58aca18d412182d72987203c3ef5499a7661e54417541d860e530a9a8c20d28393d061e087e70fca1ef445f812729b2198a5b2c10316c939462b3803f048131662b3949896cb18fc24347dd801208bc1e083c5049609243ee87810b8601dc14348f387262fba464c83911b517a60408e511cc237b42f48e5726a223245b28e1d1cb603ec73083d300120f041e183c529a239341b18c5918f6092c13295311cf636e447983eb107e05ac93e835f0d5a167a688cd111a2614145ce4b65810239445b286350c7e54747444b65a6a202047308ded0bd2395c46483c304ca551ca98817f298a0d7ca9c8e88919339445b28e1d1e82232245cc8bf11713d0672b83091d12158c72d951706c618d416c880f118e3d025b2ce5103e207e408c831303ae2d92aa6c2d92a9720543ee55498ed61aec46d883907a154b63b583d096cb396ca688e4d06c62d9434183c12a5a2e741ce8b92aa5b0f041cd83a119f92d961e08b65181a1a0ca89c39f18314d460408e511cc217a472b8ded07824d44a8994cd1c39)))) (q (q (ReplayFast.packedGroup 6 0x364e9388798895b147428f84ac9b1702341414d7783a213b26b6c7a310a52d96018804f29151e9e25284599c7e015470f855b00ae37ac6b684591c8a1e9c71995ad088e3894717828d1c7200fc94b40858e1a02123d3ce1f045a116402a855b1ada1e9c7228b6507ae227c45b86230bce1c3471c4d758a36147c04784449adb17242e58e332b5a389222cc4591c3e015c6f580550eae1d1428d851f1ada38bc71c84471c66139c31786231aea356c22b84211c6135b62ad87a7007e0fb441f927d1c092d9628e851b0c6618d471a958f1c4d2d26118855529fd1f267bd8f6d0e263c123c1cf4909ce3d622e7cb4917b914de081863f2a990fa62378c3e80af015c29b8e1e80af173c29b805700aa56b47278e7707d2128c73243e98b960a4c03d855507a600e43e48e8d093239c41f48783107a211c420836110d21eac45b8171015217bc729850716c91f463e8873c990b26b4642465b8e1a196a452c4a51e511f261e98b03256e0fa22e7ce870a6f015c02a87c9114a173c28e851f0af215dc29b45cf8a3e156cad685cf006e146412087e70fc21ea4422927d2a2a0fb42ce80e11e46186c6a9c3ef2935352e027927e977b211c3d59514914b015c45287c8969336642828d9e914b01542e595ad0b9e156caab80370ab62d223e4c0572b5a00dc2e78ecf00aa3b143e4855b0eae1d143178623114a14b45a4c8bb0fd23882452c5190a36141c2848d928f9300dc2ad851b0a3e1f243f387e30f5222dc0548077088a170caab4881859a098416247c9806e156c71045cf85320a2c76745cd8212051a2bdc457177d14de79d93471d5d13b618283b4895b15e42bb84319c964d1c734442d84361dc41e892e5268506ce1f78d4a81cf013c2bd40858c46179a02bc09d00aa14740f981fb0a1e147c04284ad1c7238cc6d281d51c8a0f5c03e8557036638bc01c83ed107a211c41f927125161e8c3d5927d0f4e015c21a85370b9a173c2168e31268e388c6db804f01ce1e04642807104a2054c35786b50d661f240ba442d9c8a38e4717855700720fb441e928b00fa02740f981fb03aa015c22b843080af1e9c2ab803907da210c45f883d10920f5c6d2851d0a1e146c27384ed1c6a0f8497e8e27046618d4a5086af0d66226c2e6842d114a21e444084af0966015c20148818a32147428f8d6f0a0a2ef23d3c51d0a3e15e42bb8e23268e38c20d9c4951c6a139c04e820503e6146c3d38db701e606ca3d3c09d040a07cc28d851f084238c46db80f30f4d06ce0748aaa81cf00e40d980e701451f263e4873c8f27147428f85790aee1e3674f93471e111a4e1fd84288c6f0f5c1fe81030f1915ee074953a8a47147428f8eb3268e3cf2085c51d0a36042a275c10905e912b6251809d0895116e75593471e6102162528e391c66021471f4459892e38d2202c55b080300dc12043ff90e2205416c43fd89ce2d92042c07d00aa15542e483fd1c6a126c717803907da20f4423884125161eac45b8435010a0a6470f43fd8b920f5c6f9928b107a0fa42508e2e82e3191c084830305e9020e1e983e90532020a042c07d25a1020e01b855b0f2501567ba8f1d1102129471d803d1ec60f9c41e88692516125c7aa80fd010601547a1806d89ce115c2438535085d01567ba8f1d1102129471d803d1ec60f9c041883f10be20f4434884700da01540a884971eaa03f41e98daf0a1e56b47658231010a05c429983ff07fa121c00984eb00fe1f5c10a821108ed05c60428f751e3a146c7b8855f2b5a3b2c2e582310eae1d143178881092e3d5402a84a51c7600f47b183e7010612b44218889107a01b40a880fd07a619546d785190a1e147c200889b0c7605c4202850d1ae608240d580c50fad1016287851b0a3e148c45088d30d6e10142368d4709aa35da202cd9709aa356a0b8c51b0a3e116c20240859eea3c7428d8f710abe56b476585cb04621d5c3a2862f1102125c7aa8055094a38ec01e8f6307ce020c256883f10be210c444883d10d203f41e98daf0a1e147c0428401113618ec0b885231c221cf4202c61f1ae905c628c850f0a36142c6c987090c3e1cf2042c4ad0a6615ec1fe848709d21cf4291862508e9020e423883d00da01540a888811ec6125c7aa851d0a3e3cd49a38ead045e021427384011e861a4c041887b0969021628f851d1e6a4d1c756822f1086222441e88692516211c036805502a23dd478e8881094a38ec01e8f63092e3d5407e83d31b5e143c24385350c7618dc25a887b10f2020c7a1842f086a031422c8085114a1f5c29182090a19020e28f851d268e3ab4117806d00aa05447ba8f1d1102129471d803d092e3d5407e83d31b5e143cad68ecb00a6377c0b8804f0fae020c009440180aa22047b184971eaa3dd478e83d309ce11f47a195ad1d963dc42e5855f113501567ba8f1d1102129471d803d1ec6125c7aa80fd07a619540368daf0eae1d1428e850f0a3e4fe47a195ad1d963dc431793071ada20f442384eb09d2212443484850a6618dc31f8edf00aa3cd49a38b491d5a13540298ddf02e605c40b68ef10fae0bf446d86bd1355015628c851d0a1e1014200805700aa116c6a984d52b3a362c6c486250d6e568e46a88a2ab3b08543eb8e109aa7146428e8d5308da35529fccf751e3a22042528e3b007a3d8c24b8f5501fa139c241886d1086) (ReplayFast.packedGroup 6 0x4e6601b87f5014d32e60c48cb92731530e31a94c2838f0dc418841c5838a077c0e35473807609023e8c5110fa251caafac819065132b66568a7f08de32eaaf9c6d509c557c61b883b2abdf347466e8347167929c64d58a2b069629c2af6c9ab19060d2c58653d384264f4aaeac08b2ba957ae0d1838aabd34bec03a55e78af25554af2c7eb0b3957463b582132ba1578e693846f1a71578610995df879a577646486beabb7018425e841cabb30dcc17a55d78d1e053c97440c9802a0322aeac1cb0175574e61a834d18355746625949d0799573e1a48ae4ab9b1d0c3a8867b0b6a1b52ae5c02f1f5157261bb8284ab8f042417955c5820a051a972d34325ca220a991d32300dd570e0878492ab8304f418a55bf84a60d02adec25329fd02ae34786be814f02ac00180a6987711bc61d55bba5f623aaadcc197070d56dead186beab6b2114a504817902e234a7adcf5b024d56ce08682f2ab63013caaa8d939b2601baad7c03d0c6a4b62003c5790b3a229c4579271108a001c1f655a58c6a03ec16c559dab0a0fb2ac4c127002202a2ac0c0fb1cfd234e46986baa8ff0254141406b806201aa29bc3d90a6d18de1198636916b158445a481b842e51fa2a6c51510350bae2a682ea9e57155c7954f55842e3d5232dc55d0cb538162aa8e04aabb00b4aae52a780764a9aa39c20f28e54be637c92f882af07b40ab4edb841e3b6a74ac5051d2955ee116957aaaef00e41f654fd8aaa53f2aacc55f253d555e2aa9558a9df0efca774f6382c63d8aa8ec39b271d546e018955ea9ff056cac4547d807e54729d9c39928f93ab610693b291af08b446b48838ee2220a036c06d1d5953c611c823729930ebca5ac3b5032e0e2aa50c55911d5522e21e80d708c950e62c185850eb50ca63478328a7f312249a953e79ab22aac2378d46a6a7066427e52fd8ea21d2c329933aa5a3111422452a980c2106294bc1f503da07527bac5d308893dc602e82069ec709641a04f5587924bd44774f43843e033c1034f3b81f6369279ac579049d01aea78806a9e5f192c17a4f2d8a3e034c1034ef1842605d276dc5050a4d3b6610682170426289a435c88710d53b0e30785509d6710e4757ccc30a5207ac0f784ff0e961fca753c20f0ee250e2751c08d05093a863a1874b0e453a560c48e949d3f2ad42368ac09d37083c0e04e95841e070a749c349068e2d62748c76928ad39fe31a82d69be7146428d8d59176614246af48d981fa23626f8c46d1855377e07e80fb1db5191628e851b0c8a124a6e8c0fd296d36fe32386869b4b00ec9548242836306c42508da51e4536a60e8932e9b4b165c3d381b1094239942ad83eb29fa22c43f48e069aeb515c439c87311a506c60d885591ba200f41f688470fd2090c74347938ed251822cdce770372397a0d8c3eb0ab2165c2528459007a06c41f643e1856a09fa0d8c83f24fa53f2036c59700da116402b8df11c961264753855b045a0fac1ea84ad03623acc31984a31d3e1e4c1f6883d11363bc475741b18b2e1e9c036ceab07c206c408c84a907d60f8474f87930ab20fb441e8869251606c47538da50b3601b4751459b83623a9c1f08e9f0f260fac2ac83ed107a4a2c43488470f5636a442088b7107e49f41ea84ad2b5a35d47488eaf0b8614f42a48b490c46179c31f859b0dfa1c4c74a86ad1d360c043434da99b4a37c40db8da91d4656b474894c90516392a6d4c4e72aee37ca1f0c1b11d4e1284755811907d607cc0fd859707c23a8c2238df103aa06dc3ab87450a32147c1f795a517690f8628d851f08ae139ca3c8d46836306c424a8e9e83630fac1ea85590f260fb442188bf108e1efc41e880f0a3a146c1f092fd1d2a08cc23d8da51b52143c24b8eab1d6618d40d84da58a3a146c07e80fb1d4e563c74a40198046006405d4793807e392a218c02f2a350fae3c984308363230c9a983eb0cc60b5c0d581b11052142473f44318a3a147c21847938b2e1e4c22c8da50932377a6d2c5970f26015c6d28dbf0062156c11684ad07b23b6429186331d263a847618f1d913653da761c5c31aea3b0c7964e938a3a147c9a38e929e0b0ea43934e939db2148c31983d90b2e1e4c02b8da50ab608b42568eaf1de2226c4538e929de3170c2e48d751d453b663c98dd09d27156c2568e051d5d1e3628e851f0f191e4e3c98dbf1d263bc41308dae8f2703f407d8ed91bbe19443c94ef19d4236fc018855b04861f8493e87e7108a52d40b584ad0a3214741f6859f1d3e1ab421084e29dd3156c749800d2a413b7ea8082429db3147428d80f501fa124c6ef4ecb83a23172761c5d1111a3b0a703c03b048536b6407823311360b642e195808f27147428f8e06895b15dc2bc85971d961e4c6df84ad0d67128c22c44ad8aee15e476c85231d961e4c6d685750ae614ac299850f005e12b412187df0fce1f9443487bd117e1acc24a8dde8d6703f42428125090e198433181510d661b749f34ed99d9612843c94ecf807a0fb441e880f01f60b5c62583ea9b5b147428f8dad268e36a2765c52b254a12b274bc675076938ee3cd87b69c6300ec0924e238eae1d143174e219082384645b85e69c0f3b649a38e949bbf147428f8ea7268e3cba6e8c5970f4d36fe28e851f1ba24d1c6df4daf8a3a147c77493471d2d369628e851f1c0d36661208005090d)) (q (ReplayFast.packedGroup 6 0x59d459e5751898a105aa7dc08729f55d3e5cd8c24ae9b013c6c9574b80f606dc0515749a4da4cfaba3c56322b15d1618a832d06255d0e2ad924eae83157c2ac9156ae7f156c2b08567246d5cf68b7828d22bd5cee31a8662ae7318cc331537f96762bac5948b2515fa4dfc59c57378ab6352ab9ac04f00d55cce340866f26755c2e1c8970a9f073e0c1468f7e962f0d2458b573185164702abccf8f2af23ecab97c04f25395cb6027972b8ac24a76018929d048518de0438636a5db117c9765729a27a46e41449216abd323ac01995e8ae4f00f496c54d780f60a2ca6b572580763e62b91c56104855c862e5829300f6503c052571f8abe48eab8ecfeb245644cc90b8f1980663c64a504cf799ee2e9ab8dcfbf051a3e928cdd19b051a445ab8cc6830e455c5e1048a3cae2b1a042b75713ae1a2e7c60d839519e15b6e0c3826b06d15a8eb6d96a2ae233024574570f903e510267bccf7072a308a66ecd6706923372b86d70d07360e44607570d96d20e3c5ca570b830e4d42666c34b1999573e60495cf15e95c261d38388ac6f58dc2715707a41e0a648904b918312061c6804ad395a62e42b82c82510125682b59c213069a5bf2b51d6b32d455c0e835829922615c0683691b1051644ca35ec76b0d7a0f4260ac68d2bbd2e6e60a8b73071e2e6a569c34d15a53a4e13595a099d7086c1098b3a963b3a4c675834d1639574eae98aeaadff084c1068ad6adfb1dbc1e856fb8d1e0c9ab7cccdd08da3352b7bc26b055d5bd611a8266ade7346c68e846d1a295bc605b96e5a756523a497c34d069224ba5ccd6e517320e3c5b856ef8ede18a2b76c6770da95bae2bc9404add310e423256e78ede18a4462938c982b0e6c1c88c14adcb0e6c1c88c12adc702bc05a926e92770d3cb2a893aaa2b0a2ca8a55f59a8e11b46ad5327a67a57d499356e183da07f407956df9a063564a208c70895f1a3425756dd8e864db2b6dd6b30426083456d56d9891a138ab6bc6dd0312141c2784b9197220d1c56f56d59072220a675ce9319d53326a328d62964f2c9c1a38cc8919311bc68a46bd91921af2b69c05904a15b460a181daa5771d7c95d5681ad024ea2b61c76b2d855b3eb198b2326755b364649456ad97084c1048a44ad9305241954cf58dba33d25d2c50317495ade0e78228ad275a4c25f568782b65ada546c13526512a1616d9687070d28f634783492bbd28b651e8a2d069a0d2c5424a3d954628f41a38a8cad8f104403256c5881601929e0c2df0ca52c8e3a5874327812b4e56a834915a52c4e59183491625339e0a78ce6ad871d7c69e5675acea2ceab04c7590eae0434b0456c1993e32843c98b7e879b1dac1e64325829e0c92b5fc58b083d5af60698464ad771da43b58d38abbf1dacaef54d3819e019258fcb1f06922cc2677ccef29a557863b595e0ad7300c494e823cad6f017cb4656b59a3a359c1a68b3cad67086cb594ce99a72574467456b3841e085456a56b19ec6519ab57cca71942140c64f56ad8ad6593ab55c58b082d5aa6010801d002a096493780649a6f2eb42828d36ad4f2cec1a68d62ad4b05440a78cd685d73d8c17549b78ed60f3441988d501561afc34689b6ad472cbc1048ba6ad430d34582569f8ab254eab4ec76b2d371dbc6b356998abe54eab46c7590e961d5c3a1968cad2f022c0448206ad2b010c05d569380ba106ab48c5d505055a3e04a8206ad1b163412f566fa4da59bc014568b826a0d642c8568985b6518cb43c1f5067d5a160fb838aad0708dc11c89df2bd6270ab40d269292d59fe0a48342acfb068c973567b8a0a062495156798baa0a02b3bc879106d59d62368b3499a30d2c1a68cd0ab730e9417195b8ace725dc4ba8550ace31b3c055566f8256060a360c3510d8159b60c2838a8c3315142a48618acd72d841c88becacd311ec43b9470a8ff0e14a3f8386abeb067c14147d3abea1f4ab33c8930a4d598eb318342accb08cc29b566383ea0e2ab30c47b28e1597e247843909f159760208146acb7065c1d282db070d596605b81daacaf1a0c7505655846a08e419e56538baa362ab28c74b0e861c9ab27c5830b813b0e3098ec2ac9b0b8c1c3564b96e60e7c62a56498e861d441ad866b0da9591e60d8347180118f631e8662981354d4604492b924e24ac2a8498192fe26042a8564585be0cfa398c34901551b0616f93ce8d7b1b0439886bcac87037c1035641841e2912b1fc091050558f60a893d28fab20843ea436b8dbe0daab1dcbef069a2b8ab1cc0fd1b4958de24a84beac6b0e7c5b856338cfe3a82ae6c35b2b9958c61a7962f85b64ad2b16c167068558ae0aa84b294bf11cc2368a5eac5335b40374cef869a0d1c67756278a120e7c9725625823212a2b11c2db28c558860fa83428653053c194478580de1e6c3c2561f841e4dce1ca9372ac3b053c0ba47c384121f0c0ba561ba68e10a2b0cc8190655585e01f83ecac2b0144991954eac270c4417083b2ac231a3c1a586be87eb0fd4b07c6850add325e64b8174ac1b1a14b05c3f70add582608882069e5b034c045808f1e5a576c23256078e261c3c90656058912138ab01c7a100dd580645392712afd57feabf950baa16090aafec167068157eea8c87deabf300c401b8f8eaaff1604abf55d982225762476c20d073e23b2afbc87f1061545601b87f52a29) (q (ReplayFast.packedGroup 6 0x10564458e630dea0a1c24084830a2e14442478a03140a13142448d7b0cb213ec27c81f5034206743a486f1097e10542c380291ea639f40158e2c891f398c143848f0fe6118c0fb84b709f5123e73182870e96122427c42878dea398c240888b0906145c28985150a22283c6c18d6f141a0a1c620874b1d86123c6ee850103ee1192620c5150a221bd414385171ade144c6c18e6308c610846f142878a2a144437a8e630a2e35bc9488c790a26360c240888b1d3a1fcc23180d701b610742a185872722343c1438c411d913a7628a8511141a145c6b785131b06283c3a58ec3091e13e237ac4cf09823dac7318eaf0982145c28a8d448de31bc437a85509d0b182c3f94e758aca1c44b9c4e639c7a10e428a8e630a2e14446b784cf0a2e14547318e3d08723512731c4c31c7a130428884390a2e352271ecf6b0982144c2888f6b1c6f130c6ac4e1981a611a26eec421084a377478d8f530066158c7ae4e15ac9e17042c3846890d703a494e44819c2a12042418e19092a3d3c4358e749c2b120c2408e151ef138662418e9d090138562ab8f4a8903120c70a85571e420f9441e884910d238642408f389c2b120c28985111c6e38547b384a3092a38f47ab81b72faa120271bc4831c6e216c4368e629c6f3d9c2238f470a2e144c21785350946125471e8f5711b221c43f492791d0931061358c408993132420f486b890221c43f4886b24f2128c71b52798076234278ac85f10ad3c3e3bc862e9cc7120424a8f5691170fdc4454dbb852e4c0a445c4831b763c54790886b1e1e398c4458f209ef3120c78a8f211d3b145c288862308ea218c4448e9c9e973d2c7bc4f399eae3ce425b8f6b1bc7112421c8de29ef3145c288862308e93dae28985150a2235442678d829bc7145c28a85111a8a133c6b74dbb89063dac6dd42d58c6a0b526ddc55311d6378c6dd803f260d3dae42188891ed63a749eb8e749ed74f5c7424f5d87da4d842404f4baf7e0f92240c6330a261454240486b8a2614543198e9d10d6120274ec5130a223a72716d4f70c66144c28a88690901222e2a985130a221264716803b04863c543f3870d1116142a793c29918b13a76386850a9d1703a4a9b44839d16120c7934e438112023c3f94e198a2e145474e4483af9a390c7b58e191ef2145c2898447092a3d2c7ae85c9085e49e42414f6baf9a390c2898511092a3dac7ae81b709065f56435850c8907144c28a80fd09055f4e3be92d4af9b3a2cbe657d190c222aabe7c83d11d53a2e9eb8e8aaf9b128c79357cb8c7e0b5a21ac5c9086954de016806e995715e4027883d2a6e49c49b847d388e611c465540f781f203dc07d87d2acf359e4a8287f28ccf199c3398ec2af930f0c34f875aaf83018cbe057c787561caabe2c69d0da95f0e3be860b0a5207bc2345253a4a6097abe0c59308354f161bc93c48c9b192c17846498c9a19243ad5269a4d20dbabdfc8611081190e32186410eb55b3610b876b2d9a0f42bdec20b0742027c0e1565f8de2597abddc6ef07155ee610b94f5873a499a9b4c131028203629b1c217071e499a31dc0cb26c513a63b8821b07a220cc46a868d0d7e05449b4834d0d1a1dc410d8511077211b4310842d07a220cc41787c510ee2284778949328e218ec27480fd00a253d29b4c34d26d15ede4198877292611bcaa7928911b95ed634d86990aa15ecea1b8174af631a3435f57af83fa11a29b4d45926d24b8abd6c2cd2f57037430b979525215ea69b496fcaf4f1dcc39157a5880e510abd1c34d25c53b3610f81d480eb0a2c766407380ea000403957a1827e02e40ed579f8b1e1d6abced4390b815e6e11a82c4af33328c53a979788e2326abcad31b05895e4e1308182af23017420c578f842e499a406c517077e180c40682b2af1b056c0c150a5a1a60a34852411f8076047abc5c2170d7950f6132818287bf08d42a3854128790f6e1ef83db08915e26bc08462af0f2fc44bbcc8f073a329a4bac97512ee00a2bc2c6df03c15e0e1489130af03107402e87f291e72fb44798bfaabbb57741e8577f84160e8404f8cb8aefb19d436a45b18e961cfc31745a78b4e16c497754338d061caa2d7c261068516962d785a525dd07861c7826b0ede17ecbbd82b103c20794a19577b900a200c410882f06de077c9c641b18b5216cc977412983620152091c129000a048abbcc22d009e53a6a74823caeef1db43b18d40aeeb2e9cba0cd3d0a0e34cab84c5672e815b0e3b496c2ad971bbcb8456bb84225b2ab22c7672d7557f6351964486530d2c19446c18d461b02adcc6f32b714f2e35495fc8f8f0ea49e543dd87ba1f1aaa6c2332a99505e1e294168297053c0a557739ac2356c2828bb6aee30a6487e576f8ed2149abb6c5e72ed74adc1f24bbd977a0fb2a6bc03729ad5c06bb49700a093412414c829322014126824828d20495da6bb59768ae63455cb98907eaed70a6c1488297203d5da67c19023051a411a7c1c2991f055d9e3119702aecb11b44fb576382ee4da41e45761812e13dc0d240a3836e049c00880a2aeb75d6cba9575f844e4bfabaec2db26794686890828d23415d6e87e8293204137c66198df118615d668db828d22755d5e14a9050aeab156c028929caea7448c831828b2345364e0168d929f070a4c14d90fe99ef3e0c14982991f452e665cc8cf6aceb) (ReplayFast.packedGroup 6 0x40cbe54969820653124b2c5ab0b6a15424b0d02d05124142494c5470a821702451c29b20411f76ae797108f971564ba3465d806e0a64ab943c78a8614f42e043b7846e5e6a1b2c69f067d0b5616e833a85a741248dc913d051641c20a9ce6102a60b5416983652a7a00dc1e38e2b076e25b476a43b780120f0c1db43c79cc20d9401b953d05aa0b4c0a9800907820f0c9858ed5076f0edc5f5822f05a209244b294e8876f0f145f0436585aa0b4c0a983c11c0202041d894d11daa3af41b194cd1df10b567308c7b1c02534479942d382a639846d58009076e0f0c1e2865d1daa0b4c5f18bff05aa38041d894d102323af41b18365054e3be418581d11e4a2d8c2b28635041a08fc0de87df0f96203c3ca80ff05ad0b567308037047a54f41e182d317fe0f145f1865d1daa054c73083c10fbe1f8c938928b116e0b54006818b01fe03ec0818e2b078e3af498d82811e163c7c2e185612aa24e7421a85eb2b420e4c36e977a878f3c341e182d317fe25a41e28be30cba3b540a98e611b5600241db836306ce0aa415382711df20c141858ee51e4a159412886390b023c1c25b8c03096621ec43b87d7078e228a16ace61006e54f41e182d312d20b52169c65d1daa054c7308dab00120edc1e282d106323b941698ef9060a0c1c71583b11e4a00eca9e88d70fbe1f744b883d712c23c2ca838ebd06b20d6c1b2836705520a9c494898704261dacaeb49719cc20b5616a80088fbb002411783c512e22f9c124878085a7054c16982d11cc20f041e283631d7a4c6ca6882811e163c7c70085c307ae158495f8037273a1f7c3f483930fba2f9a32ec1531cc2002411783c107860f14a6e80811e1a00dc1ec896d1c560bec17f952b06063b9477c86310a923c941408565047a3af43ef87e5117e2b9432e94e717cd19761c983490cb92b961e18bff07220e4c5b1865d026a54d4572496d87860f04a6e8f0d07b239840048081006e54f407e82d5aef2372a0a9ce61001208bc1e083c3078a0b540a98e2b076200eca9e8c7b17ca25b4124823d0fbe1e0407d80fd1daa5374786415385aa0f045fe8bed05aa0f045fe8c0d02a60d1c1a48ae709b2305a0a9c2d500120f141e08bfd17ca092460c953d045e398401b896d047a1f7c3c08153181a0464772835906b62b9c60b82130ed65eca60cc3c105aa2ff4004874f0e8e38040408ed506323b9471b8ef917da0c247928f130e4e1c4460c4e37878238da5fec009078239dc63d8ef91c0202040e88ed5075a0c641828ee485ab0f041e18bfd18f602041d882d51da931ee73082991e3d0b5616a83c307822ff473b8ef91cc231ec1858f25298a00c46e54c7b87860f0463d42d587860f045fe8e771df239f416a8ed49cfb03d41e083c329ba0bbc17f8f0d01fa38aa16ace61000a0f041e180fb1c5631ec1858f250aca545c16a4e779cc20a5c78f4e638af2167271cd271049938de18294cc9c1b084c10b8a389bc720cc46a88770f8a0d34239876929260544bd88e9128b2155c02897b69bbb172c2f74dd987ca4d3c7954c398af20c642cf88a724e2203c128800d05ad06ce0d98e7688b708c403d878087c355ac09241b3836601541f093d71e2e3764a8d87e3116e116c2238f3f2aae3da20d9d3d71e2e30e479881b31bb130e628e851f084628120d9c45b27ae3c5c2238f3f08ae30e428f81b308b64f5c78b84471e7e115c28c851f1bba0fbc6a44ddd9bba0f842398d4b1bc530e661c8ddd8ac23da261cc45b27ae3c5c2238f3f1ed2172430d83e10bd622ec3f494b11bb11e262388c3888b73764706845b1eda15943c48f3f2b5a3b14687c0e92a291e2622d8f6d0aca383403e803707c209043f387a92589116e3c4851d0a3e013c028845a8f1338346878f3f2b5a3b1403d8e371e2e126c7a883d90f11343e70683d700fa38dc78b87898f12343c6ee4789806e0f8411687890f4a4b1271bc03707c2159c716c8eb108e1eac9624de384c63aaa1f0c3e11c5937762538e3887c312841f08ec5051a3da21f0c3e11c1a0a647b443e19eda38dc6878de32b5a3cfc1eb8ddd0aca02347318e9d1dba3abc4078dad05b215c473e836107c23aaa757c03b0aca53da74ec08d007656b479f83d71bba15941168371050a09fc2e18543056a3aac78e8e7d8a3a147c256858100aa3cc421184169cc73c5c71b8f6d007615947b493d9260d38f62b28eb12e7138de71c95ad09461122716d3d71e2d378e77f82971ed1343e07e80fb1a1d377631a86331a1f3b745aa8f50997b18cc2434c41abf6090243fc19910eb08840eb467990fe21d2334c6790cd21542507c3c50c2a1d6a37ac20f26f50a1e37a8286940b161c20b41a183422812367ca0f0e29145e24484fa850f0a1c36785170a2214542618d6e8d9f0a1c28b85111a91140623185010fe5123e3678468850f310424782870a26144471b448f9882145428885131b060a1e1438439092e123a63cd495007603ec98c4c4189823acc7b54b8783461be41c34a0f91d220e49334a0d8c26103c2344a05833a00a2280c1f708c21402445c4090c2611a2367c1fd097d1a5623184650e962e1a247c4f909f61d2c65e448383461a52143c6f51cc6145c28a8511050e38f42418d6f1afa1224ab04483891e38f220ac1f709f50a1e37a85130a220a1c26184151ab11206b0886cf0651))))) (q (q (q (ReplayFast.packedGroup 6 0xedc1638a130c7211bc164891e940f0d3c19d46398c720b2450343b7876e001c1648a1b058e284a92cc367063e0c849744edfaf760eb272ec7652f71288e3ba862e94270edc0038639142626664cc891c94270edc0038639140711cc2388a029337243c4868391120526662368916932f278c3b88a2313a2260c11b83b312b25c042849642932b050c0ea48c5adde2314aca460d872625aa1dbc0070c1a0344b6e83b69327264c4ac8a2316c6284a4c9c76f1326257450b818926a1264e2f1894116c625f24c8c99112820e444b54991871e0e6c4a4498f842e5bf24c6c96f13ce0e5c4e1498b89460c42306c007099e18e430689e9122611c44fb460d846a08dc306877d058a257e0f78528925b027c1d08b62920f07f416248fb87265e3a31cc0dd0c2e0eda003d62d11f6001c483892d0c72250ea5883b2925b006c01289070176262c4c793db132e4b1400d8025120e02ec9ed899712860274003898b1d2a265437694b1075a1a0cac28722920f24b448393ed132d241e05b8907125a11bc4c9895f08e626624afc7750c1618bc2de8990925b02dc48388fb0c7224b44cb846f132610e49f4873f0e960b3431786950892108c4c8492da7ee3acc4cc8471132523ee4c78213043656644964639933626544c7809d1316257c31c85e3133223ec5b1894291f726544c7898b27ee4fd44cb4639931e1d9404e898b1832250c05b93f10a06265c9fb82cc8c3f15e42ad8ede800f262c11a9259226643b430f82cd0c3626442de91310aaa001c1f791268c3f187c4c5823712be02dcb80461f846e262c92c90ff2266172c11c910b046a43b472e895f2e0202744c783b911f600942a5801b128602ec7d3804f2a3a266c99393db131a265c1b387712af250244cc882f0bc2187c31c88a0aaf3262c11b895f2e02006c012956b859602eaa8ec98b131e1d945b1899529622634b85956b0a12265a92cc98b046e257cb808025003655e405d95791316257c483951d13325934146898f04724fdc4cb8771281220c4465846f1326182c4c885bd0c5e1cfc3ba925927d2266c4c689950a063c4aabcd51d05962662a8ec98b12be593411b97010c360b3405b898f0ede257c146809d1316250c106951d1062232cabc899b18322654a58898d0dbe55aca4a8996ac9b262c11b823522c246c4b26861b059a0384b968fc0ac9b08dc4c591b10ac208d48b08999132216f48d7800707de469a4c5c95f131e0e3c1ce898d133655cc4c55643813a5c2ab16d38b132116e62dc92d4abf7050c186546f8a0e41229d9c32928de4ecaae7c7610bc61c52addc14306253d1e3b08f46ab4f08e409e8310ab33134c4cb54b1834652c2ac2d3db132e1dd44cc846d1986264aabcd433131555ce11c8237074e4cf2660c439198155ae2678990aaaf1844162471d8442075238dc71d0e5e1c6a9b3c26b0bf64d9c314553d841e4aeaa9ac20927661424a99c827112a4e72a97c2e7071554ae347814f0f8a206446a817506521aec08c946caa3f159cb975517896e4eb2a88c387070617646c54873af6221cca4955078b3a0f94a7bc5311c4153a66b28bb50a0e3562a73c5790ab6167aa67c03d2b320fb2a66c20f041a082c54f54b1847208dc37c838aa9330834105890ea92b142438c545984265ea477854378ac60fb2a17d71b1fb950663b996ec99ef33dcabc53d987720624a4c53c98d3e0d029cec7630a4d3d4605f93c92f791b6e0198f508db31b6c36c889ca71f1a3c1a486baa4d31d2439341df83be49a29bdc2132df94d862de8428a6b31da476d484f8aae213c46e53578ec6518231dc2470c754c662dd8266a6170e7c5b152c58f9a20c4a044ea59d4a5e3a8dcc20d03120702824c6dd0eca1c5a7bcd42d27653db604f93509ed307ec3ad4f678d3e0cf221bc1970705004e009885d086d3d760188f578ac254425f0c2db067a0cec3a48be0995732aca5049ad8ab252844d6954e9ea7074405d4f51ab7601c27a7c4e71d313d2e2c096d29e8f178ca4b4f3f85b60c3a79cc1f503da075a396c72d1e6748a48d68f31851a44ba396cf310e5a454a798c289052e46fa796c60b08c511ae06e846a9e4b0b6c1b24f21ab4e4ae408886c49e3f1a341a6947110e61aea40ec2152576207419441c7838e0c5278ec21d28a13c6e1cc96809e2f12dc2544f138726525a786c7732ef93c2eb4b9642987714149724a6794ce30ec6264f078a7a547a641cc83161a0d1c64a4effae7e5c2489e855522753be62ec83869dcb0f942bc95849dbb0744b2e4a8180722a0276ac41f1d93150c2224ec5aed614b275ec63505b13ac62ac80069d5f15642bc959c835306a407c81269d5700f49ac4e9d88de2d1273ec60b2d7d39de0698e84987318d461c4e61a6ae048a71bc6a92c59321664294a09c57164c13092b504bd380604c85db050514fe2a2853f0b81372ea9987e69b57053ca97832899730e449c74c7b830e0e640e14c198a0e32e260bc60b082211a2606c27f01ae59e25fec34728311a8628e86a097db0b3c1884be78c960bda5f2c18706d1124631980fd299d06760ce849109f52f8e1b982f688cf089c04784670eb2184c7964b5d99de2d723ebc3bd029e1f5a5f0c1f5070d2d8e3b281890a0e4d42573c391271e061ca174ae58de659324c3c27f01225a3a32ec5610cb925c6109943692db) (ReplayFast.packedGroup 6 0x1c1358949093e027421b9409138510de11c823700264cf441b87cf1d2a273437687290eea330c4e8846d13910c8611c823700264cf4003826b12920e6c4e141df920a25fc2398982820304044bf81df020208e411b8013267a001c19080e1059625bc4a08983132217ec65c90ff105e200c15880c72d723f02190c239046e004c99e800712de25044828991030e02fca049389105d09be00382a50599077e0808239046e004c99e896a820308e411b8013267a001c11581df11fa273c4e18991020250248ca90ff01c220bc40182cb13a217ec15880c701863f04018806f0f321e8c3c0884701f6040ca5790a3235612748d341df84de077c11b839501c23f0411b90ff046a4584009951f0e5612848d3426f83be255c137838f129509be1908237000e0b2c4ac823522c217ec47c894b1f8250240f0804f105e1b94371826f1006030c15843218472004c4a28683061d09be11b90ff0472465411a9161045609948d78fc10af2156c01887db113a1e443f682d126e1077e11b8025003602ecbb4849f046e5d5c88441c5846e0e544dc90468203006c01280bb047208dc009933d13225c02009c007047200941158237003618341378437064207140ef870901765da44a387d111d224942728765127a09ac50986df105e20c48ca90ff208e200c40f88cb006e5684a3a836f0e2a23e44a981e502020634a628439056209248d485ff0025251e3068709003600940ef80bb086e09bc0038237128e09ac8238997129626e604f890e932f001c135893d105e200c40f95a1288251d44aa8eb312a5251e190898c8e130c8430680070e124edc4a3826b131b133c4e249478c1a077c190843704de08dc8d885e313a225644f193a9285a3ab2384c1df038a0c84137860d000e249413582cb0e1124964a48509139d23a64a5850913c11c260ef8321086e09bc30682372362178c4cb8a1a89e72784487846f13b9077e00382a5046e183421b9701016e0b349fb81c504de077c4f0890f0a0611bc4ef89dd033213ca0efc0070c1a077c1358237086e0a94b8080b721fe46c416693f704de071438691b30e12179411c91950dbe069ca35882f103e0dbc08084a51b4a428a279d35d087207bca0541df8c1a001c19081c5086e0a9411b9701016e243416693f7139e55e423789c927a227120e2c321086e09bc30681c503be270c27985e313a24fdc29bd333139d13ce21b922883bf10dc3068007046e09ac8d641c5864210dc137860d000e009411b801b038a252c4a4826b0dbe07844ac81df2ad65da20efc6df0eca3c4c0ef93b8838b13cc190843704de183400381c5138609ac0c39475104e209440f87cf10122384bde8f47121e278c9ba88e8838b10dc30685371e621834003826f1d5a20bc418881f28ea14dc46588370f9e10dc13783210c1a44bc14581c5133914de21b8237235913ce306826f086e0c8429b8007129625544a486dd04d651040c881e1104e209440f8959105a202441784f32b4224f42158e7712a514de190843704de183400382370a6e277c4e6876504d65a04b85829921fd14de190843704de183400386dd031214dc4e1826b28ea209c412881f0f9e20b440488e12f7a13cc7a3890f0856278c73b88e9ab42277229bc189086e09bc30682370eca08344749350864310dc137860d047208dca58838325d2065c19085371372251c106850716c623a67c193f08a6f263411c8237070a1cfc1c18197296209bc29b936d0fa3473428487d08a6f08e411b8383032e14dc04e898d064209bc3b28185070a1b5ca58843726a223a4165899291d31d949dc87190436084c4748957124a20e426f83cb0692256a4c6c60d064209bc3b28239046e0e0c0f583850e7e1b5c0cb94b1086e009400d80bb127a5da441888cb0e3214a44c691cd92aa140c4ab498d8e3252543e8c50714210c8629b8239046e0e0c0cb809d129609bca5889df0a0e4ba44d981eb030a0e1439f86d7086e001c1df82350a5247348d6917713c20c8415487630fa114de21b860d093f08dcb80443784de183411c8237073a0e844c68437129509be3068239046e279c137838f0736275421b895c84df279c1378345135e0d3c1ac835b138224fc51282130ed60f34a95883284df26bc11c80070c1a590c135826f061e19f411c830f061a275424f92e91382279c003822b046a28941a484a7238644548b591e723c2092c2b38536ac87279c11c8235046e45848ca919906322704b109339144a0d3449f55fb936258844e9546f8dae1b7436f9682a8d75024bc7891c864720bc4018837077e02fc10b88ef064607a249ec7652f1e3ab4481471b868e0d2449e460d847225bc4c4860d0e3625041068ead106e20c43e788cb28d6258c186830f02321954a37897d296225ac0c381bd013a5082a35cead106608343b28963068a0d3c1ac835b12ce249ca9589848e372624306896f0eca1c6c1a283cb1066258c1a7835906b6259c4938985042654aa38dc963047257ea306c96f047208dc306839f0706065c4a041c58472071438d811928d558b61ac830cac4308e411a83571ecd566642c94fa8c1b18344b755858d1259faabcc9d50a062732a8ec68d11414ba611c8235046e0e141c187492c414b168b090ed051a45ea509c007046a08dc135839722c118e61358984876f0e3c4824007800e)) (q (ReplayFast.packedGroup 6 0x1114a5888f9121a19d4490876909e6086c48291cf80260e34003826b2856499a4ccc999239e47462678912a39f11c426789e89d33377493b8e98a39b167ca5d807092cf09acb8294748647004c1d994b1000e02fc1df85410a9625f44a0898912f225bc28986dd0312082c75686030eca4f64417814911421a24191893b12cd280e40182932b41266650189989ee301847b851c38a0e5dfa8d9c0db005123b60c4935f2bee23b28d6c001001a04928d5c0fd090d46a62a385890b0e019401451958dba140c450888f2739414e3a887430da9168e05780f28b43168c29585a092cb162cbcf4679a51a55fa277c263058912be257867909dd0f6e1ed89648cd30f6c33446f187b61bc20d0c3db0341411e1ed93689f930f6ca0d41b187b606c22d2c3db0b493e0e1ed97b49ed30f6c957466787b6199a2d3c3db0b4d3d9e1ed97489e8f0f6cb994f3187b65b8a49dc3db12753c961ed96ce9e270f6cb544ec387b65ac273bc3db2cdd38ae1ed8ec29c1b0f6c97e4ce987b6520a668c3db28cd32e61ed93c698fb0f6c9904c1787b64b825f1c3db18f9055e1ed815696c70f6c99d4a1b87b64c02509c3db25dd278e1ed926e93a30f6c936416187b60582014c3db005115461ed855091732c0c45c865a939710e419045b98ef216e24dfc239046a0d4c7b349bd93d25d944f849bb847208d41a8933893730a3414c902e936b407414990e693371414753499781f618d4aa64991a2ca0a2c81f4983929e27b44ec930b13f925ee109976292d726ec4da846d1379256611b975a928f5cf4875492f934e140c4d2492b800e27644f8943113d9249e0fc8f68924b085c1e848fb8eca23ea47ec0631c5523e6376872285d7153c17548e9a9e2004a44ec19b2a5d20a61a98f248fdb036c60b47db82222f8a3e5c5670f951cc610d8e0c85ab057c16a471b8ee25dda384c3a72eb91b8e04693c481b30f6c152800701b118e628988288c1b0ef4aeb45ff99a233a2051c0350145052e119814a8a9b0d34af042eb8d460baa24fc3bd0a9910de10492ba876f036cb624135868e5742035c76b0e61004e003849f00d609ac11b813521fe004c39584a127ae469a035c06b086e0edc48285ff08de25e22ffc06b002614463ba92d50a82152c2a785470b7a59ca035c26f00d602dc035925f04de087c079449f800e0a941db82cd00261dd411b8239267a1ca43a58a230b7a27121dbd6f100d504d609a806b016e04d4b72806a86cf0b2c4c1432181a61fca09ac367076e127c1c785110a26064410b8007017e0efc11c823512c604d41908927130a1dac1a683d1106e07a40a7815112ce38dc4bd451186ce127c1c7801304de1dd44be93410d06258a24fc99f2866004a21bc06b27ee25fa1dbc367076e243a1b3c239046e004c99e836713a60c844ce4367847208dc009933d06ce24c409a899c86cf01ac11c823700264cf41b3876927da273a1b3c49f047208dc009933d121a0d9c21b89b0893f08e411b8013267a0d344e14437847208dc009933d046a38dc4e5806b133a270cb6686552b750d9e11c823700264cf448682110696270c1e888332a562672190c013047219dc154c35b061d09261a5952b112504d60358239026a58b20e2c92f0e3626fa035c06b00264f6c12481c5004a006c4a080bb093d092611c823700264cf40e28991129507160e28239046e004c99e802500360924482899b086d092603593db0025071612480e1047208dc009933d004a006c05d81c52e0225aa0e2c5ff038a092403583210312144c003820b017e08e411b8013267a0efc1b3879503d20aa4417880b104e259cbc783c925be1ccc18c88ee86cf08e411a836712ce38dc28845ff80d617fc3064367829e0d9a306c013047208dc99e82a7139917fe0e2832100d6004c153897c86430384012801b01760c82288c97b02a20d9e26989268643082c00380bf046e027cbb493fa8553001c05f83bf047208d43ca81e9105e202cbc783c90e661dac1a282b11ece18e44e942a78eee4baa0e2c0e1047208dc009933d1386001c012801b017625bc13581c4849309241c8839512dd092611c823700264cf44c889c283bf502497a82b28203270c0c3894a80d70c840358239046e004c99e899112dd01ae190897f1282083c11c823700264cf44b58187020201ac11c823700264cf44b5910b06ce001c11a90ed054e0aa40ef896712de144400383bf047208d43b89409106e20bc0f495851141077e00382a7055214441df86e280d70c844bf8941041e08e411b8013267a25ac0c3810103be01ac12442718a0a237a124c54f0a82152c11a85472ce631641f7917280d703842888239046e004c99e896b000e0efc15482a704e2259c124896f0ee2502492c883703d2053c18e91c304ca3f248e7855b00d509c600382a7047208d471b897b0a22001c1df854f0a82152c2a3896f281220dc0f4814902a20cec1aa892a83bf0c844bf8941041e08e411b8013267a25ac0c38101000e09c4012801b0176077c30d85ff0c1a414ca6a91d08c1b001c1548905017e14441df83670c1a259c371d2590ee225ba306c511000e0efc11c82351c6e25ec4b7877128125884417951d130917fe30d801b004a02ec11a903529aa45ea190c101047208dc009933d000e09ac19089ce886f02ecb804321864208e411b8013267a) (q (ReplayFast.packedGroup 6 0x7a207fc1c1064603fc4d7899f02021dbc3b589a91356182c2dd8a228203258c009838d047208dcbc78837105e1f3c40f8101128a0eb404f94b12f7626940f58e95284e269a080c963000e004c1d4899d28824fac4d240ff800e02fc1918013071a009400d818b2ae60eac05d810101fe25044a4826b031a5e3c4178803103e0ac4a20873712aa4fbc0c293a0831b004c1d5876b0ee213ca07fc18b01fe001c19182a50a220b3207fc013031655cc1d58025003602ec080818d064603fc1b4883704de06140c493a113990da6009838d2f1e50241e4876b139e274cafd84df068e24c2137c09f000e02fc009838d077e0a9411a87cf0f6606f447a828703d205b449883591376099c4d882cd0b2e16ec51e89d281ff027c009818b2ae60eac012801b017604040c68007017e0e341df8239046e09ac0c393fb203e410c6fa85370ac21f3c3d981e9037a23d407f816d296d04060c68007017e0efc11c8235046e25bc080894b1386027c13585371bea410c81781e9063e052450389b2831b085c105894a831707040c5821713cd062e0e08007054a004c0c589d529620e941668a1712ba06244c4809f0a26279c00380bf00260e341df818d11ea09bc41b87cf03d206f474a816d1442134c49f426f80260e3411a978f07921dac1a293191449063650b895d1312027c4f38013071a1ebc3d887cd106a3a54bc78a210ed61344512418b8382262400380bf064609ac1b48187031a06440c5895d142e279c13785410f5a1ec4401883505621ccc9b145418026279c003826b11fe02fc1c6822b0c164fdc5109409105e20c440187fb055a15049fd80ed053a00c4027898c8a83027421c88e886d3001c13580bf0a6e0a1c00383bf047208d40f4814906d2281c4e04369846a08dc1b4814f06360c7c49f835922bd14de003826b00260e344058827079f0ac439b93ee86d3004c1c68007077e08e411a823706d2457441381e9029e0c7449f83592325070629b826f1212243c191860b0dfa004c1e7809d0382150448d94b1087223a41d9454180260e349fa891c8383242448787650646004c1c6823927ee3acc3be8903127a246c106883710621b7428381890f9e232c0e0811913450f3e4878323079e24749fb8eb312064c2c48d43cf920a243c191860b079e20dc44a87d10a8224843bc89138b764b522a0c32300260e340108547266654f428189030a82246a3e8c90f0646004c1c683ef2666140c9e6891a8a6f1bf4191801304de266429b8913076652c43e849138026244ca5883a5125d244e3058013071a001c489892d12fe27844e78917042e1d949338cc3105e5c3c508492d8c16244c00986fd071a1d8c10c8503125a277c4be957924ce245c26b8779126e28546f184c3141524b62de892b8c16330c31749138042151c2a0892a91d31fcc0fb81ef13291c5e244841c8a8310e40cc84fb09121074231453784de266437e83230026255c29b94b10872330c9f483af0dae1c5c2a0896e8e2f0c8c009838d0472085c3b292671062232c22792d50e2e244c132865506211506003823713862764135910527ae0fbc8da4537800e004c1c6853712de24b44cf946f13c2277c1d289c3032254cc9f7453780260e3429b9333142114de10b876500260e34933882f103e001c2a785410a96151c47483a50a6e51044c0453780260e3429b492b804e0084012801b12ea24ac4e248e991d24b542de89a092af26641918013071a27244a5933312ad272600986fd076652c41c689c9013e27744f0935713bd277604f94b100260e3411c82370eca4c2c7b68185071627b439f93dc9393004c1c6854f0a82152c2a3896f13034ccc4c0499993320c8a4d1c7170caa4b541328310933300842a397c3099e4d924c6c7910fce5c8a4bcc239046a0d5499c49538ec6140c98a48e98e7e1dd4474492d843208444f084d31265247ea8d80310fbe1f9c3f092710f4249f4aa383172399244e009802500363d4a402c77b26d51cbe28388ec8647244c4cc8013047208dc19189a9134611bc4d393f7076a0eb4a1381eb2f750c8e1378013004a006c1919573075602ec397845307de27a2397c91308de201448f892d122611bc10b872e923f26344e74805804e0084012801b12fe133c4ba472f80260e3400391cf04d61cbc3b595a1100a20849f7818709e7255c268895a8647244c0098323074a13cc50489e713aa26242378217239e28843ae936a89e7001c48980bf00260e3427989dd139225e436f88fb04d620cc41788771006207c15893ef28821ce40f18a01123e1cfc9a9847b27f212cc4ff491f922627a44bc89dd122f001c13580bf11f620bc40182b10be616f431744f3a7ee244c23784f312fe273c10b8765239d0c8e489832312a611bc4ab84cf129d0c8e4898323141211bc51084cf13f90c8e489891708de004c1c6891f29620c8c41b893d125b13cc26789d88647082c009838d0f9e0c8c4b789df013e141c9bc43238646027c98589ed099e284248fc3b30025245e4898013076652c44bc8953141227744968a009227247c48789131246245c501821b0426247426989009407241448787650026473c48683a51211247e48789131246245c009838d000e240ca4c8905076652c449e891b105e141c9858a0327e1244e48b8999123e00942a5877523a2247448983ef0892) (ReplayFast.packedGroup 6 0x4f5c39b473b9c6203d46ef830105e51cde24b8e711c3e03f402b8e5907ce36f442381732a711b86a1e84e28bf30a346ee43699c62048c07e83688b37127c734849f27ae3c2229bce311c7610c2287cb09107508162c3841e810b37a43868de480db56a4222405784c202146de8e4b00da015c28c851d09421b342718e6502d65222042c08504ca0152042c05709424f5c28c806d0a3a015c36684e302d6125c042855b1ba23c42042c5970f4e015a036c0570d9a015c1a2826500da08bc10285370e6e07cc0fd81d708b2015425683ef0caa1d343a287291c463bfc04293d71df63c8c14b871317f502163a687450e52146428e850f0a36147c6d38e651cbe166c74383d307ca1c4c042883d17b62f345e28bd517be2f7444d876d1d221a342fc86e12b451cde25280568a6f099402a805706120bf422c84970a6d1cce1f2803d26251ace01e8e608a6f0fbc3598ddf0ab64a946d281b91df513b62ad804f123d08161f782050891094626b835e840b09941f7842907de08140478452840b0994036805500ae1e9c26b8757040a56b41628307095a0fbc28e851b0a3e3b54711804906be0b3418b80e104a213b43f888450a6d1ace1f78e1f1cca39c42cd867b81fa19ae01e812726220f9a2a0c5ad0aa113b67328f231b9a3afc2b0828d24fd10d621a80111979127e28e851f084a2812191c0311c79028e31986350cd639c2042c5c90b9639b4ad68e4e80af09943ab874d0e8a0154036831b00ae028c191811900761c8c24f84470c5e021422383ef0a32147c7a6849529363d7c05b84e71be502161f7803b04861f7c3f287e310d222fc45b84ed0a8214d431980850a3a146c770958f1eb115069288f49092a23647ac44ed8076090c3f288bf0a321474953863502d62154330449f89522d5495282431e523c8c76b87e50e1a18d43c7432380aa0c6c036805701460c8c22c874d0e8a1c8c6bb92a509463bea191c32308b10d8e9528f2886470e342a084a306463ca47bd9617052e211c3f48e5086474a947918297047e1f943f188bf116e042e33185352605028e036805700aa0c6c74680a31cca0c8c22c836303a2397c3888459021656441f2436380aa01b402b80a306461164117831b095a1d343a283631cbe1c8c27643639d1a127c3a68745071a1c9c1b1410b8c6218cc0858e7086c7010473283d31d1a19ec738817f06c6394c17d85cc86c718cc72f874d0a3207ec28d82cf070e5ce468888c706c6226c72785c31d4519ee72f874d0a3207ec28d8b550216394c1c385491a223a8c1b18e4e893f1bf438884ed1cbd0c8e7328e8d06360464254853716aa20f442388431ca6203c3df88bf01f618d446182d90cc6069c2cd836129b5028e74680550eae1d343a285190a36147c1f787230c5e3a1ca4d870d0c4602dc2e7405780aa0c6c0f981fb0646028c6f78057036e04640ea83ef0e9a1d1428c851b17662ed428187231775028e0518e1b00ae06dc24a96391ebd028e1a280a30d660fbc01d8df9048652dc3f2816b117e125428c851d2a7e382a051c055095a146428e81f303f6143c02b81b7006e04640ea8da50486003407d80f90fbe1f9c3f292710f7a1ea445f8f3504a2048c05183bf017e084424f80f71792566c332432380aa0c6c33d87331c06015c0db8119095236945aa83228e6719ec02a831b254919ee7468e651bde015c08c88e5095219ae5aa8e528a831c443e445378ab24d6a28acdc529423b5a288c63524a113ce02a8cab0251077e065860303bd12463ea93ee87d7013c1f5436983723bf2191c0fb1dad0c7e3298550863b02f465f431b8aae156c746431996aa3b5a16bc0c1280d0b4634b962a84df19dc115c77311f1070633d866b0aa106360e785f083170fbc6b2410382123b72080c173092103fe2b1870d2b224c1a061c2f705e60be4ac640bd9706141c65b40a180260e3400381c101fe248c48495730756243c4868903120a08340c380a1104e20dc9b793ee8143001c08080c3018e03fc48480130382248c1d589032ae624340c3890504d6243c1068025003602ec47b838d047208ac11a82370f9e21e40c580bd01420b44081890b1c6e26ec4df8919120251c449040bd81fe07044918909120a001cab9890d04d608e411b90fb0532465a050c22b01fe07044918013121224141d58903046e08e41c688f7004a006c05d890f041a001cab9890d04d6061c08080c7018602f40c580a10f22204c3f887810fbe08d40c6826f048614bc16b975306324592137c0ff121207044918905000e55cc486826b046e44220c6c235046e0a6487389590632537c128418ba03e410c0de803b01f61e0482887df2e4502f607f89090382248cab9890d002624141c683ab1206001c487820d068a0f24417881f2882246c08080bd06460a949ae82cc820303fc48480130382248c48283ab120655cc4868187000e09ac487820d071a0efc29b8101068a0d641a783c91202242c417814f100607a439d82b0820303fc48480130382248c1d589032ae624340c389050a6e001c135890f041a0efc11c8235046e0404485818b22ba3ad48c9831d03d1062e00383bf046a08dc0c581e9063e0c6c8af418b846a08dc74783191d71040607f89090026070449183ab120655cc4868187120a14dc487820d000e0efc11c82351c6e0cec48c81490a2a)))) (q (q (ReplayFast.packedGroup 6 0x72410347c98b7e55ba3d8c141252d1ebe04a82068f5b0d3c7614783840e3f243c147a782da06f23c8c561047d015602a8f708f1b01544b2464d80aa19323c1c0552b891d6e02a8f0a8eaf015478e45ed80aa17b20c0c05503011d4e02a89868e9b01545f3474580aa283a39dc0551e5d1cde02a979c8d230154b4b464980aa1922321c0550c85198602a92528cb70154be4464b80aa3d0a322c0552871166e02a93168b1b015432543dd80aa0f7229bc05528a1148e02a8c16821f0154087451f80aa505a28ec0551915146e02a92ac8a330154478451580aa1632287c055143513ce02a92dc820b015408244e980aa4a52259c0550eb5081e02a8206895b015432495c2814b4a44a1a401180220014052447d805e03a4ba544599c024e42202c53108650fae1a684e886d30d2c7a5436388fa1a44259431ba98e101218cd2bf006e531a100c4d5135507ee006811e83e71f8493e954e836700c4a0241298ac64d32051c03128d24bec042c0311e6d015e011828480ab06cc05184a50146021402a831b0946126402b81291cca39c474686331bb104a602b80a30932128c0428055063612b49528f291e221ad4319812880af028c251808500aa0c6c02b8e59254a3b9a094c59f010a015418d88af115a211445f83e51e563ca2051c12902d607ec0518b55010a1d4c02b87450daa07cc02a8311063626ac35a8e8d092a0d8a0fdc4a103e60214094845902e637340f9808500aa04a422c81730ab24a946de41f3810a015402b81f31dce15649528e5883e704a40b5808500ae1d1428c851d0ea60faa094c08503e61e9c02b8753040202140f98129048e0d0402a81fb0ab6381ca5b87e701ea1ef43228ddf06d2191c39d41f3810a01540fd855b03e613cc08c92a709524a9418c44f3810a1164042805503f613cc0f9875300ae1d1436a855b0a32146c9528f290d6a26ac09e814315be2d4c2828b5889e707cc042805503f6156c02b8ee71dee00fcb0b8847093f1fa4a79410385fe040a0f9c3ef010a1d4c02b87450daa07cc02a8dc91bd21ad44d5849f027a4caa1f5c3ef094257ca0fdcdbd03e707ec1f781f31cca00cc1f541f3810a07ec1f781f308b200c41f584f3009e523445244f38f1a04a4028948d1e510fae042805507d612b427994a1190a522442386b50a290fae0fd83ef010a015402b83ea83f702140f9845900aa015c25181fb07d73b9ca5080332912211c2878dae83f702140f984590a3207ec28e84e3027a128c25283ea8a2b148c287c7a32a450fae042805513561ad47948f191d1907ee04280570e8a1d4c25286d483e7021402b87450ea604640fd81f307d6143c24b86d487d704640fd81f316aa021402a805707de0fac7738ed30ab24d321f5c3ef023207ec0f98b55005e021402a83eb0f3e1e8c3dd88472a4a14521f5c02f00e210c41f5450f8232143a0f9c1f30402015c0c1808501463bbc27984a11e2107ee08c81f30402015c0c1847b03f6028a287c1f30402015c0c1849f8a32147427141fb80ae021409480ff848e099a051c08500ae1d1428c851d0ea61b54a3c84e2810b028c251805701fe02140fd8de4810b143c02b80a30942128c07f851f0c66021428c83ef0a3a07cc100818309c61ab424f865b119a1ea42cd85371c6656b42238e2511c637aa2cdc50f0c66146405183ef0a3a07cc10084a300ae060c27186ad1baa56b42238dc3117236ca29bc05702e63bb4ad684471d76238c6fe451f9dee1eb4722408581fe028c25184a100ae02140fd870d1dee05cc72241fb9c7e05cc77a40ff814612843a2874d0e46143c0f982010946015c0c1849507de14640fd851b0a3e2b640ea80b7088e14dc07f870d0f064f9a29bc0a3094607cc100805703060fbc5a0450f83e6080405184a300ae060c24a84a107de1d343a28e351dde375c0b9850f0e462d02287c0a3092a12847af870d1eb1127e05184a10e8a1d3439183ef0a36139c6af40ff8146111c25083ef093e146428d851f1e7a3d34273845727ce35cc05b85091271028e07f84a501463ca424c8f110c66015c77385190a36373428785370286399401885650646090c37e87110fca2b6477d88bf05fe198476b834b12d114de0518dcd01fe129479484991e2214dc1918e648a6f166c0518dcd00a203fc2528f290a32146c38880bd1df607447328e030aca21aa287c0a31b9a03fc2528f2909323c4428c851b026e04f473280311c7a02f605e85090a062e02051d3d701fe129474693d70a1e03fc24c859b0ac639c40518dbd00a200cc475953b25b220f44238843101e1e8c45f95230f225ce40b5896d0e22394c72f82ff020603a46f7450f80ae4f5c72c40ff8e6e080402b853709522d540f981830eae143c7228e270c6a03fc71f47918696548a287cb5500ae143c77b8ed30c6a03fc77a450f96aa146428e851b0a1e03d407d84931b8a3b8c31881730ac64acc7308843034e22fca728ad88a1f1e4428787b5107a049495987ad82e637a23c8cdc51dc605cc9a4450f901e143c31a87912b01143e6f481730a1d1e462b192b32692210c1a594a68e6f015c29b84a916aa3b9c7178f291dae03ec31a87371b9a05cc09287bd119a494479145378a6e1d5e39b803d006636da39bce2f005e373229bc7371cca1cdc71784971e2203f402b8ee70b3637340b985368e6f) (q (ReplayFast.packedGroup 6 0x39b61d983b51cd30b6c1c54d6d9ada15ea732c03f1d5d39861468299209d397e72f8fa305223e9a72fc28d052e3f0272cd783220d394e4d281971bd139460e583730765393e250842899a70c046df496185fe334a147d70112c20a3c14a91089c97067c1d94101805e0402144c2891fd5391693d806e9c7f05844f18dea9c6b45bc8fd91ff19fb174467e4e33876a0ecc17c8cee9c63439c14890ec9c5f157c386976c99fb021c22b95270af52eb68d1828923d92e768b2828922f5068603281a0972733f45ce8b93072e2eb2716c051009e45d203ac3b11c4e01d47414e2785260a647264e258bb212ca711c4571c3f554478a84789c370a648194e0b9f0a3e9414c8fdc9c0f0a548314e03852e0a6482b4dfd853247da6fcd02b0526441a4d1c0551346081a409c3c302ce204c95a4df5aea637d414997709beb408414690449be7128c18a4def99fa53026f5c5850d552e761c7839d173933f61cd83a1072a33f26f4cde91a420e5c67847258eea1c926f4c39d071e342266fccdf167e2c541a48b289bcb190c2c6831299bf55141a3834d19bd377e5a08b2915ae4c2c59c4dd9963e0cfa6ebca97156204d45434dd5812a5722324c6430c9137362ee85509b9307c40ff81829ae70ed46b983b29b8b02541424dc38f2634626dec7670d7d36de05a80af1ecd159e2b185672e3e456a5aac38b0de62d526d9c2db076536be0668c7c97a30be418281168b9f173c284850317a136b635487ac9a531bcc37b83da97ab0f042598b1189e62f521fed0e5249a491c92083fd23bd21c6099802890df58bca54463f90de2c42242c7491a510ffe24291cb2402483490383fd81f60ff431f83fe890b36b407e8633090a21c44348815118e3af48e49251238d36b690291c5240603ec31a925125263af26d3c30506bd35deb6c8116944b28943a94d7385f20e2a5d2c509174934a62ee8b1e9a2353742544cf9821a2472677c6f92bd5196e640865a8337066c103810d071533962f8808d074a09fa669c38b076532f621e87f2996f0fbc2144cab88c21d6a645c0550839094626a8250990b39240f7963f0a86198208fc55b023d32063a48375067d318e1d99657075930e634f83532831305e3b9865a86a30d449e74be7a84a51c25eec35906d92f5637985508d431a843528550978b2c2c1a58c809703140cac949d393a6350a50bcccf142e34ea5aec2151461122e329810f091605a2324c64909512d5637b855096a7510cad54b3386ee072c1d94b1f8d4e1a8c2a84b1b834213fa58cc4bb268d2c263478b1895ff0a142a482f68baf175c2594adf860e0ed20e0c1c106211b2636186c9096517fe5ab85ff1b392a46259838b0b1a1aaa512c377040d28860c0835f14371b1c36884b2942f0d2c5974a1187422cca1b6c1ef03fa0db40c14a0fa796138a505cba9072a33e2504cc63068e2bfa503cb1b024d0b861708116907720ec8f64a03813e2e7a500c17902fa081a4ffca91072e2a924f4c6b50aae30e24f3c4bd085101de03b8dac93bb0234a88827e93ab022c05d49d399a60d2c59949cfa952478a41dc83b245527361238009040e278c33049c98ee61c924e1c1f703de075a4e0c7490e7e1b524d2c9bb134a2e7a4ddc39d07362eea4d7c08d135e31724d9c08d0bb64c6ca42844493632edc1cd8d1c8a571e642959518935f023428d81cd00be148a4d4c57922e91d5e4e88756934f44ac22b9128934b0e8469049a3897a10624cfc5592b39267602785792a1126666338afd069a31ca4cac1090051263607880ef040d24f61f7893c931326248168555205526262ad856120fd261e05b897e9303284c391497f8cfa3a5a4bec6f112350b9e5438ab106922a5a13ec2e704fa00a2496cbeb125a2fba4aac95514b925be1da95f1062125a601a87e692cb025c1034933acae143a0e2c1c513ca24cc1a589b2925f24bc9ef8917069223224b1c6f109f100d601a87bd0f5256224aeccef163e2d724accd29068e33924aac9551855255e3a784fe92ab11bc61849498aca381a3cbc4a3092a42e21b4c79706d22cd249cc5610aca43923fac0370fea24e24a2cd1b0692336a49fc5bb127b1344a4d4939806e556a49bc633294924c60578028925f346c66d892d869226aa491cd1508e23472490d2e70889247e01a956d014d24762c682f29217242c48e9075051646ea48ec28d0532412a48dc5d7088924665498cff08de340a48bca8708de3352464c8c9152d062e5598d4f08de062a487c6f109fd24369c88492913f18cc46c453991f20692220d2b92722563a21ac55d0b920f5c2738633113e14e442c886d08690f8601a83e12ab5026e6748029092602bc0d084410135242e81391430526440a484d10520520a4c8a949059946326c2368ca092070a3488c49018a12140c5d9419f833e066c01448ff89fa111247bcce901e523d60f793d491e30f0c0ad820691d317ecb7b48dfa96a0e121b6c12b027203620a5c3511519014e373820f2ede223c43e88df07ae062427888910f9a207c449881907761da474a8e9b06de0db4aba807d023a046c0a58b11254621c40298815189625b2461c489290922e62109516915b036416248a5856a380243cc05f00b6081a435c46d147121560198e2c9077432c90f8feb08621e6c3f092792265204e1bd82068fab230c98894368fa3) (ReplayFast.packedGroup 6 0x43ea4e9c3a10736274a9c7ca5b14d20d3451453898dde0eb254ac2c91c0127fe4ff839d15294de62de8266a6eb26ac649834d16152a56552838f15294dbe1cb839d19e54da609881c900aa00a29b2c3ed29ee267a9afc671061e114c2c6809d0101083e10c820f144d36562838d94a6b707bc0f686650a353bd677a93d71f4e05cc8444e87806600fc7d24e07a33647da67ed11921fa43ac67e911a975b2eb47038e86a6af44549aad3d723c138862af8e21260d4d361d981b12e314c96992859ca69319b433f8550940b1074502805d08761fca9a0c5cb1eb94ceebc08a04a0a33c5478e9050a657478462c9114a64f5c1c83040d181a22e22990d7c125514c6608682f2a62f172c88153158aa237ac2e953138b0e322a13dc27b05892bc630b846b01ba5e52139c27322bd2bb65788aed15e524c605a89308e5f31446118c470e5e2dc2988c6230b414c0eb179346a6032c7c1a052a9a796105c954858f06814bf6aaa95b50fe14bee30b80dd05894bd6a008550a5df156ca8185792a014bae047891a81b309e406c52e989661e3435552a3963e0cf2703c291052e43f25d6cbad2245228e45192a31c0e448a970c0ef01e2041271dc5e31ac9380e1f980b5008d228e9518e031145199604784488cbf1994297865e824738ec09148718bc61d848e14145828a21c296ec43b08914b3607784e8a5870234960c2b92d214aee21d92af9c560c82956c2cb14e94a9e7ec870d1fb94a9608682f4a547415c88a829923d911062208e012b194a567158462a52740b40da9090a50f5bf41e896451b3949ee94396eaa4ef0a5483f526fadce1ce4aef4e9dae0648aa6bed06f22760a6491b491f836e247a6a0cd410a0634d2566cd211a36140c68c4035836e00d2564ce9d165d036606c955695772b3455d8ac908e235f255dc46d08e62aea936cb0b08da2c1a92fc565249d0a3ebb4828ea4b30de41d75253865e0dcc10352078c4644ea60cc75f183147fe204843b0aa147ae2378c1c9d3b28c42378b2a9b3f21ac2398e9c9b03073c0e5820697371d442424b4f8a764d52566cacd1b3e11bc6c0410d821a2d3a505cb9b14165d3a8f1c71322a9477e99884488c8b1bbc3224e9b8222043474d82f0a0a71dcc36a4cad96562cc42368b2e8baf46eca5745d38ba6175a53bce2b1c311f4e65687d314ee11b453e46698cd2414a540ca812aed47461a689aaa39f0e841cd8c988ce719cc287486b947621ac51a51cd8bb2175436451cb9e5e306a17bc37b2a860bda6d9c3151b660c428e4c6770e55471e38792cca38b1d443a586531c5546ee9618bbea36b541422651a99c0211328cbd45b1769342e23984711a152f0e5e18a4f08de2f5a8c9ce2b08d145763b5915c9c932c7c7b445cf8a42173a4d7ce49135d4596018824284fb08dc13e515d869a58f267cc20d22b92dee5bd966a990b07fc67c42c1858232123eac03d0fa917e62b085f8a2c31dac9c744ef8c2e13ba2d1c0cd0b453c7e3b58f1e95b71bcc56d515f841e4b020a5c15b02950dfe327837e902b0b2c0504515848e145231cc8150c713d461058f509d4b082c752515d8a264f626d5c3bd1b5503de1de80f69edb0e6c7b6510385325352668d65519a1311662b8c26983f311460f50fb9c02112285cd58d2b1d373616580a11b99414645a91168fb70c443ed8314a0970cfcb2a89e29bb3376411a833a9ed359547b450459ad62d041a68d20963b447c9eb91f2942f2c7450b448d8b0a161c2718161097e12348d44b4f8222081a56dc2e3070923b65ad8adb169e2b6447650438cfe2d8a819cd11062540be2a485d91bd612ca6e6cb631b9940a661a8c1b069230027e2d63b135530f61a68c3c84e3507c1384c4f95e2313c1a68c2280a7141402946a18d4212ca7bdc68f2d913d265fd8f4917dd3dc622384a89ecf58241774f439e86308a490c9210aa13d7e271849928b93cde79b8ae89eb308341e84f5385b64c9a62bcb75073e315a7a6c3912a253d261cf8b608e4b1bbc3924f43ac6a3142609c393182531165b6839f18893cf6097813f005132960a88ca49e6f2bdc1cf8ad09e6b087c05b80f29e5f30dc1cf8b689e573e9c62c8fe082731dac1e5412b827204ac0144f2989461284ba248f191e2576499c4edf9dbe0ed2791ce6906813c762af976b0bd53c568fb8c5922453c4617f833a863700dc18d4f0ba5ca1bd45b34e4b9f92392a28ac0090a293c265b8930b188d383624a8e0c9dfb30dc60d8b69261630ba77dd3ab089e38041c54ef78aae267277acfe123c205cc8614eefa9d224045dd85051abd2e2611380f292af07e44ab4b7d96fa0e745c44eed872a2df2773c2db2a213b8e16d838286ff0dfc08882f69dc3478c7e791152eaa47aa5bdc38f07362dea76ec4a507613b5e1e189e30052081c0888342901b032c4064dafadc24cfa325c0b7043e4bccb7093ab01e6192c6d74ed3816e3b0e9d58ecc9d7f053c4bd4ebb876a0ecc1a8c2db06a13ae63b5970a9cd33cc4b704c81876a0ecc6408e689d6b4db427146a58d4a165274dc3c1040d3a5e33a97a69cb3396414b8e59051a46ba74ac7750c5e3a463a5872885130a247d9496183a225841da4e8f8e8e1d643174b9d973a43da746c5792bca551a718ce31051a0a5c8b0428985123f12743d199222a0a348f64991932243da738c7412ac5))) (q (ReplayFast.packedGroup 6 0x531602b84b28e4f1ddc393420f842a083a776c25305992dee5bd8c871dda2fba161c2c32c7d530615f82cca97722b416654b784a64f2aa5ac2632c351a863a086a0a96309640b183b6a94f0864b20493b963e24eaa52c25b068152662d6825b04cd525621494a904cd231608682ee8e731ce4462548d84061d643f954898fe61194309841ca907194408a9478a69b4d34651547981ae51be71587f2a8d757640ea5315948e2edc2388bae9aeb118c232805b2d1912d634681511aea12d23e5d3150f9644fc2ab913aa8d3484c9eb912e86eb0cc41ba84b2a8cf035c2344cbd87820bba5d1c02901ae32f254cca9915412e2e5c58601174506860d084fc9daf3c4c76b5369839a4da205ec0bd15052a6654c8a9e970b02445c1c05d01bd048e091807094872e0c5218473170936566ca8da0a8a340cc9c89406a88354ec8934ce78f8a21dc0ba949319cd375e6eb8a32a8730c5c1af4f91806600f47c8542d994e323c650962716fd507ea869546a83707d41b983428df734746b4839f176d13ee27d86fa953311b42398a98a83335a46b2846d1a9d34962388d2490d721ac5a1847116ad173e23985cea367142456740d781ae46caa0bc05b08d1501eacf83128b2b1d0c2ca52698e8249a2524c1b5211d1a962368a48881f103c352534d94ea11cc650501fa03e03a47d153298c9e513a992c1b520f54c563e585650ab648e2989c0e920454bd6b3b9492a51b44bc62c921289f7066427d50b982265d8274dc6191bc933b69468f4a97830c4c25490b920650b4667682d11b191d565e18a4d08e22f02350c7490ea21d543504c3f9d360bca583d443275a4bea3a6d12f211206dc811467b826e4ca22eccc3f183a0e4c608437d93562c1c1a68c9080af17641be80570e9901d603a84d90cf525164a28d62a59719441884f439a9a0d2466a4e11976a11bc5d74dcd809e15e49924dc981d22672642cc851e8537065c68349177132166428d3d07422e9a642c39d07362f6a03ac07504cd1ade3b486b699032c7c9de40758cf6134c03a492f87660bfc67747af9b823782324c9d12651121604887ae82bb32044d54075890a19ec16580a1280e19ec2de848500ea18ac165815d08a60b2c332415d83064cb447a8dc902ba4c4c234895480eb19ec24282cb0142501c22980750cf618ac2de84850c5a0b2c05080c90c9219940c1932d2f1a32142d985a9125e2d541d646658cca3172497d78d11ea24ba324c4850c5a18ac33d82cb29a24cbc0c1978d1b9901d633d82cb014201d40ab8a8c80eb114c242867b1c2216a42d9862d0c560b2c05084c7027a01d494784490c924c521b6c36d05893cce95081529c230b2c316862b29a24cbc0c1928f1b9b05748178a058592362a242c67b043a121450283b5075a1bbc2d985a90c5616f4164862d0596028487d81f103d62d542c68dcd0aa210ec1658a75193611bc6504a05890a16f45f882cb014218ac31681eb0b6616a49db8a050cf6121410e81f103de16f414780c900321cec99c892f925e2eb2640cc7f0692323a497c5a90c560b2c263841d08d224ba502c51d25e91e4629692cb0f2112169db84850b5216cc33d821d03e207b40f5862d0c560b2c0508a0526992cb670887e2940b0b2c05083a717aa32043a484c71521121622985a90b660b2c05081f10c5618b433d817d1bca1544186821d03de07ac2de93b7280200643a693bd140a1d242428469165a10fc4aa8b931dde3ccaa05c0b901622742a03c13702ae060a0bcc17927bb1a4462e448399de38042414a1194224f7456a4a1187362842662c34b198950161b9833aa7f71074645801d03494f1e31786070c1219a29afcde91836303c1c98c36a39726948e5535b8e1a388233dc67b04cd37069e38dc08cf716ec33d4ef5842e28f24bec1b1259d19ee2d485b312fa19ec3be852903e207b40f584530892023c26084cf27ee0b2c050861b01924d6c05d841d005618ac16497c30c92380449093150b8610fc19d958f095236fc37e937917e2381c71093d7224525f62d485b30cf61df429481f103da07ac2298449011e027426084cf27ee0b2c050862b059203249ad8e01083a1924be18551262a25f421f833b05b65c64736935f2e263bd46ef4def9bde23ca33dc67b04cd280e5018a96a7eb1fcc94a80db083926a62bb89a8a7df581c908871124154fae6908b41068e3382367c7650d9d344e6288d3d071e344a9efcd4f156611bc6b253dd873a2b829ecd64715d54f565b88a4108de2daa144ce5f051146a66c591a8a5a70594969467b8b7619ea9cec21927394f1e2e58f56a6f3323cb5089aaa5a7036cb6346798cf22efa0d0c1f503ee0682712d4d11c4a3a8a954d6a71a354686558834d14652b4e5698b8b15aa0d2c5d54a0f8b96562a33dc67b26f2283c66f4e499192346a502d3cb01424aa420e8e43002a2814724467b8cf6099a828d1a1241d19ee33d84529e2b0a347ae467ba6f218ac31682c90b6616a49e382cb2d6e43ec27182cb0142186c33d89551e2a414472185c30b963b2c2a88eb70c9119ee25582cb0142186ca178e0700664f5c1f38e5721d6448c87e883d0b96212471092d30dfa4464aed84b709761a4488e8bd51d960ecc84381a70cf54f1e2d485b30c5a18ac9bc93b7175a2fc49afcbad0596028430d90510b864d7c2a853b78592) (q (ReplayFast.packedGroup 6 0x56c1aa933f027604b467484f70d2232e47898055027a0bac12c933909d6068c25288f11ec649a426b84d303ba05ac5be8eef0145280694d8bce8bdf15742f792b7256506066118f0918a1028e89791772426028c7f3417f8cea1caa0bdc17b027a333c1ac817b830205ec0ee84d709b205740bf8c8f17e22dfc1cd935682f713dc0c080131b6e077427b84d709a605ec04e83b1059626340c2809d06ba4f34482418189ae13dc0778181027a0eb41e084d3140206140d1809d06b906060c08ccf89b2135c27b82cb07be36da0c0c4f701de06021aecca1191e327c5f8899b16fd06061ac83ad0782134c1ae84f709ae06041d681a3071a0274b6089aa882f3b2420b4b7d96fa3d2230cd3190c32247227bd3ab09ee088c6d7813b025a23dc2528cce9b5f13dc6d74d878a0a30ba6c1d3490add34de9d682c525f65aaa655c5632b2130861638e0089ef0d6461041138952501c27b9450812f044c04b84f700d9308626984d7184107760ee80b71955315e09b929718ad339e90490bd036e41820eeccab0086088c0ee8c5703ea128466780af13a1333e11b82390026569c76f4cab84460774b708c578946060a5efcc57073a0e6c5ef41dd83ba02dc0ee8c69826e3b0a623c56524fd104e18f91570aba456218fc55b0aae15548ad41dd8596135c1ac849502f6134c26384a106aa0b1c610809d01de111c623872b063e2414a46898d03ba06145f88c8f16fe5abc7538ca0863f004c22382cb120a522419096bd08261d443a5860f07ee0c7a623c0ef05960ed475087f31209308611182cb25fe24125edc2cb12092f669ac95f483bb4be40ee4bcf95b615425e6c29b20552f26b988df91cc25cc25e3c2432e46497a5e0c3b5075a1bbcbd34b5d840e043417b4b2b96de311a349c8770d26524a46fc73116b9169e3988b2b04222a7a220c1fd022e035a1eed1b3158d0b462de842905a2094474783dd09ae02842208109065e114c020965d039a1a449b444418b7a15bc21482d104a209842d88e7107ba126426180a10ca60d0c0fa816309fa114c22491ff011e3b521eec0a107ba1dd439185a70b610f7616880a10b7a09841648e711d1e09442148441076a0ebca0d938b289602c42548449039e278c1ee80551955110616884c3099e16f413082c904a20c5c3e585b11ce2186c2548449088238041a188df1e7237bca34971d16c2397c9628e8d1cb12e969df8b8b9c020a3a220d58f08824ae2168c0a109860b440a18453289602c422484a90b7a0d3c74794c7059223b40e581cf00aa3d441ee4b2b8e622d745974aa5953a2a7c2818aa491db2cac7008bc085a339f431682d08eab330427b843f12411cbe29392e5111e21f431ccc2118524e9c5b342d188a619949db834f068a133c73e875d0eea114c04e9033071a38cc39f8d73030a1cbc2618f6b01160be426b84d508521f2c00c83fb2d46186c16484a9089211ec03684550c722b64569875505a22e9c5e492f507910b46ba083c9106621dc16894930a0e360a3aac6f5079220cc43b94930eaa2f342818bc68eab14243c98d868deb2e9469b4639ad461bd45c5847507720f249a888ed10ce218c4198831179e3cec5ed8bd9117e339c3aa88cb0c7241225c5cccf174e31a454f8b2f1a7a053c79746f5885a149c37a889310ee2e2a397cf0b095211ec5b7872e9e173c2c611935116e140ce261831320660b6c16490cf280d40ce1a79032a34f0a348d34c0597fe10b46024e7d8b7a39f28cace5f1fd52c263468b089cfb130c31784291cfa032422950cfa5f240ca3dbc84b0f6d3d46a48846101bd29aeb6195dc87d331441f48a6a9b2f15c420f4b7da39e2df2692c5031b2d2a6654c95e308e6349279dd0cf22723cec8e94c1f983e296a6c8c6011b213b667a8883296bb08645ae4d75873a4ee265ec0a1005235d405d491d997a247260fd1eb18451f063e08c1e9657130ca2847458d4e1d1256aced915a92c5e58b8b2a8a2b145412f5165884211922cac7410b29432610b938501d9428e2049192a02b432484490a31f2e40542ad8d0e9b2b156c6d24d759f92045a532c4211b292566532895888d711ac6ba42f7812a0bda817c56522c9103e309840e84f71d94a7a40d581aa09ea160c1f7058113be06e84ee858717541614995847226524fbc0a1059627da1b3c3670141122e0fe848a891b151c2464639807a18e2548c3c115213d4e2ac95069ea30d2ca9545138a264652797c3bf1ea13afe2ea902e9b2b161cba8493f8b7e24fa4e6c235139933361d38f52937726ec79745f7868e3afa2fac5f50bee226a623cc51188e141c5b84c6ba52a119417280d697a74b04a624bc38c2e2e3e2058ba295a736545ec8bdf0a062f4a533c7dd13a7274c569490785be2c7c1a08be3120d29961a68ccc94132824635440b8816519a52fca670f13297c3c48a64841f083cbb74755903221dca498329171d1a965e1875508e61a92a74d329037606e480946a597861a943aa54e5aeaa3f9a6c9c0e91b25537e50b8a2d08e62572a6dd5bf03fa511aa6ac25311592d865fd8b610a122fd22e7c26125f60b320a0d2c1096504c60a0813100510c7600c965c817b0c742e780bc9b37094c1334d959b2a14242828d9aa08f411c16654d197ee29542398bf4a65342c48f481b720ad0bbe08495c726520bbaa63c2650851) (ReplayFast.packedGroup 6 0x1b40898239013a0b2c05780b502ca0d5c36886c704c20b1c07780f117a630fc08688c502761bcc014958d071206140fa83b709a20d720b2c0b5015e014c03681130472028c1af925d065e0cc44c680ef01e23b5c0bd8b7d02ca068c11187cb05960384b8e83fd17ee188c0c04223813a10846478b7f194e4c2c64f4165822202bc95c82f5034a193c7b884f88227014c05180e100da004c089835716fa09841638e371e620d0c3a08eb507de1f2c267822321f60ff2089c053068a028c1af958309aa50b2036c3b500a701b402982f90e55030e68d839b176901b602982f92cb201b4163805305f20d3c1f784c311d901b608982c704c2014c17c835b069e030c036412da2e65cbc7f0406d868a472c22782cb1c020a3c6f8843900d9030e05184e305961dfc17c8239013a03bc07880af016a04340b08029131a2d7496981851d36030c8e582cb2de6465c0968eef26a1044e163826100a60d6c1a784cf05f2044c5c4975f019e106411c822708a64db41fc844f092a1cfc47b8e01034203d41478ce901c22f3c77e891f2029044e11382f904720d1407780af016a0434014816500aa0dfc17b8239016a02bc014816507f60274260936d02261d74223849509f233a405182cb01c23bf496282891e5e377c79d8f0b063e188cb97913282cb534c0fa816501463ad42ca87430e7e02bcb06841b0952501c3aa94508837028cb068eb50b2a0274223890f19d20b2c0708efd18d23cbc2f0862322f23fa4b97913083a7087c0e943a197be350c1d08baa87fb4654962804f2e5e51020e9d3ab03a506068bc8fe91a9644c20aac4c9083501b60c08c311b0e2da2029c06d04c20b1c1ad834507fa114c9d596e127b6595c18983a707560e3405183f907de12542718d770d8a12ac25c815525a62e8c4e289f1126a253c4fd805313d905569d586c501460eac9ed96a3074e0e3416591972de633240aa83c889734eac25692d3181a4e5c4ba44ad859637c21fec31300da0ff407880ef27b60e9c1d580a30952043c256898d21721122256c35b069e12e42718f09298d0ff6189806d074e0b1c1d593db2cae0e341ad83450596111c19083ef092a37c4ab091972de6332409c8155906e20bc44a881f17b25b7a036c35b058e01b4130815508a5060661892e51835055676183130766055424a848282ab0c4c1d993ab2dc20e341a280a305960fe41f7849517a20554b5184e309563bec1bc844f0856060477783fd1792398448443fd9dde30c438d872e8303028cb5182cb01c226240c08cf71bf23bbc027903a8303060438d8b6f0e5d05569d5822726da23dc39f823719e501b61a7835b058e09840aa80b7015e03c4077809d06260e341a282cb07fa38042548e33021e01b43bf84eb298e130c25685818b164bb2275c345069e0d6c189838d04c2027407880af016e0b1c0aa83fd1c0212a471980ef021e01b405a89831cf901b63e5936d099e13043ae8743092601b42a28e19083a0fec02484eb014603846ef8f3b1daa3c2c9eb969f1f6513ae05182cb1bbe3cbc79d86231e150ff61a7835b058e09842248155862603c40778155088e02dc05a80af01e203bc18980a307de125427183fd046e058451243fd8146138c25582cb06260ecc9c8809d1dfa3bbc7978b610c4613aa0aac0b70766111c9c88361016a02bc04e838d068a055411b82691b162ccc51285c302c24db43a187f30eba028c16580e1099e12544d18efd1bbe3cbc79d83fd0c460a843ff88352b2a34845cf8d190a0e2bfa1fec0a301c23c2c1fe8bbb19c25c5c69043fd8bc63a3c1fe91dd248a160432c966482ab4db439f80b7068a35cc1f781f5016e0ecc9b6873f0336111c3ae9391016a02bc04e838d01460b2c07084c1092a377c0aa8983005225e402483fb1e5e3cec785831f0c4618dc77c4f3b9772347c6ae930b1ad518de18f86230c6d3cbe68e8bb71ab64c2c6b446378c6e4a744bd8ffb1ffe139c68c4f0b90e6345c66b96ff14792d865b092489e1301840b44ef9a00a454cb97918a9dab460c89e972f1fe93b26311899c9d1f3eec8c690f72eaa461a73ec35b0146138c25484b7097225e2730c29909d537e6777929d121137be197817b040d116622c8cee92f325e41034cf39d9a35ca31bcfb322a642448a49109229e444c0178636972f592c61244eba2a64934921900529d6476a1cac46d09d60e545cb838f17410e561ca839b19e510662608418995300bc77b489d913a0d7a62fc46d19220fac6544aed81460b2c576478598be30a21eac3d500a21e1258ac22f08690556b528b3702aa2c526e2c8f912361c8a2cfd3230b3d36de6e282c498d331a48994dafac7e3be43a94ce9ae26472c3778726999f1e3420e4cb9809e3f3a634cfeb24565d5490f492785960f1c1638d8a8703249c1c08e2498a335ac690834919c1159e2b3923a984708d4031802898230b1ca4a4bcfa436489ca72912e96d7467c88f828d24152d868a8828d23792bfe8029153247a5d549244979a9a6392a478c44722c91a46b2495cd1c55198631192168c330a6c7d344f7848e0024bc6932d0cc113ae60e8b6b0722304225fccf72bd20b4a111cb7d17ea2d849998bee83bb0254086837b15fd05ee04a837b2ad24a9209ec6a1097d04ee08686188147028c05b8c69014504b6b22969a814705ec1e1822312f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x475491c95a521a12f0e0748ef69437492c84081b721c5254e36e89528ccb07dc0f781d48883110479d451b83b60fca202d28b1092014422b840508050bbe9d692fb2f2234da168c4a30cca286c5fa81cd03920284058813110f201049b4813702861294251849905de01d4168844918d21de436992d5178618ba177ca1b17ea073405080b100824da40e894130286129425184990a3610a417787d297871d2c9a98f7485df2fd40e681c9014202c409888790286074402083b7171e2f0c0b1965305de16dc8e2451b8946112450d8bf5039a0284058813100824da40e894130286129424c8c872936510ca338c3f1c021d2c28d944f02c63d9c8e285b50add321e50d8bf5039a072405080b1026221e409b84e325a6526a50dcbf5039a072405080b1026221e4020936903a2504c251849909a2133c9b593f70e7e1d0c9a9946714360f1c9684a1b9436099a640d62f275a0cf2634cf5f06bd286e09b81430142411c50d4c3f81422fd40f781fd0112036c09893dc98774d1c19e4c1d9c6a468a60cc16306752f1654c8abb073a297a538ca712bda26ac2398bc497eb128c5f9c153013a4a825efc7cb25052f4e7338f6e93474fbc8f791e90e1a47b2479c25b1901119607d81b91d550e5e1cb8c9917f60e3c64643978dfa23cc1cb839d190d024604889a28587118c1618464979f0ad413341f983ea07e451249e59a9645b24f0ccb922d5277e13394a9196d252e2b186628f27004c1c689e513be27843c9894a8137043c04d4bab97560a6414b9034975745ec14a903e9733188c8904b6d841208345744979a3ee188c8fa4965861a129c1874335846a043419a8965005123864d58bf512f22fca37ac19f263d1ac637a97748c530a1c2f187670bf60e5c36f86290d624d9a460c2ff06791c565b6827705b61d443a596628c531b7c3b3949f1182238431486b50e292dd605182cb19592dce2b0828b006e01ec3f1824096e3348468c8c19173d2dbe9d6944308192db6011801704ee22b247ec8fd27592da63f4950280e749e40b98072915315a4aa04817836a0fca039c8a900e506ce027855b2a4215e4a818b6503661f7c3f0927124fa4dc42ce83290d1e189c40b4479afa211e25b3c0e92a3d2cce1528e0082fb188c7ab417982fa05e2587c55b03e6546a18ec14706391fde34f905282f3028c0bc439986a60d92054c0e91d9101ee03d87f70f4a22dc58780a90732377257fc55f0c463b12481d19d120647ea571d46b03b52b4612b82c494033a8c5004a4184aa0b3250dcf1306bd281e8b1828d230527b616682bb8576099a374c72313da1bac37483da940337540ea45af8b5e0d7a4f8c38f191127b64e08722938b4c84a2e49a3a78a0b0c2594983985629742388c3292f32b8c4bc8bf707d62fba4bcc2cb14aa2b8c3e08bee92eb1d0c0fb81971b6d1f2e13287ca929f188c7a24719aece188c38c8bcc92830b2c1684673848e002411a867292475c4c98f91ca91db248c54b43f387e62b4426b8b688f97098c03a44dd84d2091c156440784a65eb21f9c7cb16e223b43e582cb09ba25045b4840727aa0fcca118ba300324e2a4a1c02f0aae247e31a80fb140d247637486eb07b630e2487c2130d1a0d34aa447cb899e2da226ecb690f96243c05184dd27a91f2e56884cf16e21f2c48e8b72921f182c5b984cf16e211cc52080a3121e2b4248ec2cb0c164f52487c2cb11db2dcc3e5cb6916ce1f2c5ba83eb09862db23e5c4d516d1101e5b4840709ae2b42203cb6905964f549b0840716da0b2c5b38b71148213545ba87c19bc65e8a3aacd61085a3472397c2831dbd1c6614b97668de7445c6fe90588d8f595419e86470aa105069e281408cb3152c012844484eb172c13a464d889a19167008df48c6f404480c828d201d17867bc8eac8b2b034c22384c52911162e05182cb2cea5bcc1a396f901460b2cb3a834719b513ae4a1801289d3447c62c91f289931d9438c44bd8e863a42248c3bb017e124225cc4b306621932220cab1013e2ee220dc5510c8a3a8a20cc4bd1e111036a54941704bd0ff66198a5d08e630c21cac1eb09fd048e017812286ff07dc2204181a63611420b2cc1d08da30920a3c0a32599014e029818102ca0d6c02980a3008202dc0a343439c5a54ea0a3d2e1028d074e9ed83b482cb099402981650303128c2294165816e02bc0298119068a028c0708261058e03bc274960d060a0bec009872b028a01240c081d30f9605941a18b932a2207d4a6991cb081a43ec5004343990a028c79b8c452396130c3e041d38946014a0c0c0b701c2133c25187cb19d20592036ca0b072a2e62029c26503021cac0368ec300da4e2c029806d03024f6c1c693ab068a0b2c48293a119422dfc6478c3b193d0606036805303020d0c0e98b7d04c203841bf83ef0f9604b40b293d721da013c7d3437f83a60d14a1643438302014c03682c7099e0bde5f8828f04473804227418180da014c76183b480db02dc036413b93ba065ca5f406d82761cac0364165825a54ec9eb8fa6825b04b4893413b80da014c09d83570ee60b1c07780f102ca043461f8b23123905961d686ef013a286cb2997bb19de06149ed825106b904ee03680530146098416380ef01e20eb41af925301460d7c71b83ad0dde4f6c27183ef266a1124700966282270234a1a406d80a6) (ReplayFast.packedGroup 6 0x126c74487230e1a062a1ebc11b00f6080c3ac83b1088e1fcc0408bf503fe0f040f883c504ca50f449f94bf12aa0f0c75b828d1de50f0e1d883c319bd046e03d82030eb2111c3f9808117ea0f041e28f35297e09942f494f901460b2c1d880090786162c8cb96751c523adc7798eeb1b8e046c14683d7010e5de22f4c3b10786162c72b459f92b22c5c5a343b187de01ea0a9ca8f147a2b3a041cc572d762b52040c74703e214a203dcf3300f6054c6dc8f271bc101ee0a9803300f6187400483c32a62020c0408edd0bd20ec45fa8e0f1c2e37dc4f48b652dd637ec0b586ad1b4d020e30e95310012013c0a9803300f6091c1e1859f0dfe0384051808300de1ab43d1884704ce0d7c1828307253a38749598e888dff054c30e859f25060024019861b1d5d167e0048b671cf5020e02780330ab215e42cf407b80f6020c47386ff1d05239e14d82991cb5020e2f483b117ea37fc14b8e1280f7002403d857902a60f4c04180811dba17a41d8803f2abe2fd43ef87e31c2e37fc6fb8e13116e1c3c31a955916923822041c153007201ec0418e832abe1f9c42285592aed020e03d815307820f1447385c30b960a040418e4c91cf054c01c807b0faf15644a7407b8c3a054c1e083c51e023dbc5e9855f1cf600fc14b82410fc622dc6dd8f731dba027403d91b51d8d1c1e02780e12d311bfe14a8f028c3b2fcc9798bde8c1b1dbc7ac429185225ca2302d34b22f50aae2b194d884670ef434795b68097157431a802f19564accb9387070dfe20f4025883e818b25444fc93f713e501fe01e8caa80971f540948209101e56940c395810c6a03ec119803d07a603141b785cb1136012c3eb85730c19012e025807f0f01031634783bd029e03ec119803d07a6208c4138821103223540f488bd1d9e584406285730c3a1714155860488b7061ca4b8caf1e36239c22d804b03d1399e913924b0e1e4922730ce61037206dc8354e61a64a489a720c3ef12811f5e3eb88db2c2138d6106952c82171c3c2ae810a8bdf14d42f74cab995650da70ac5591dc92e1e2ab8b869bfb156431a8b878e2237f25a9d31b1c022e1c5a94dfd8cc64d3ca50429185220a5c8d34291a2020a448934cb999723412403d619100d311e5758afd166a2d0456b8967164918667bf86191f65305e2fd82b2923b247460b49e19f9e44544f08c4723dd33a65098728937f028c75a48df937e33a237ac0130de90246101809083f307dc0fc417997ea05e20cdc3c10335184635193c08817008420540578e7e015a291cbf50a45169e2d3852111bd035630880d48fa307345fa87d0863b2fd418e4df984361484b5180a3294d122e0ff848a920f08e44834ddd8aaa4d926dbce2b27e931ae9719286925f08e46354763925e0ed2289c7630a25102e00a840a9b0f08e4a414d4b97ea4f7269bc5872675015e3a5805695932dd45644a1194223cda676c60b0b6618ba5dfcced177d33ce8108c5920b133a634f87ac98ff244c63f89aa92271de448989059942326c482846f255931fe6508769160a08541658a750d5a4de464783d10f8210b42378833193a326c46a860b19d218bc2cb826504c601ac9e58c7e99d31dd466196ae8507121414146b9ab461ae2243c48717e115062db8540997333fc2368d0298d31304ac74c578412082c1068a3097170e6c7704b0f99925bcc1a6967494cb59c41944939a9d24ca482f81b521751a863508f8309c521b65c5844c90bb188c7ae485b967628cc2398b3c90af215c3b4876b1a35215e6b187711a3d214e68d84731a39212e892828d234918c614690a8890f29d404f8b7e86d3087462b418d991255fa002d093000a4f5c86a4005961e109c5878f9f000a111c80d80e921be43940c68e4106d2435c532845f0bda10f48498939053254549cc90ad03764f148664005831a4364587856b06d2435c53284550b0e439486f8495098a436ca56933b09ce2adc0108e2b10ba216c31887e910da121c00290932e4643921b4cb0f06d2436422b90e521be125486d8ab710ae212c2bd8c6886d33e7c223901b01d243940288852831b33a48608cb9161e3e7c2b5818d0b82593c2c3858921ae427c02890e506d2111c80d80e910a754dc3cd87e1257e424a1b4d0d721b2118c2bd845710a60da46a64ce984ca2c3a65ccb0f04ca063458788f5014615ac26984d91c2a526a5b4c4e71d312c3e7cf90e521c61554587901b005a063407486232c2a435c2108cb921252c3e8718b0f0c464392587d0e3161e2da40c6909321ca0a348568bcf297e071ca818ca30fc2108493e94fd21ad2da61308ce8961f06346198b0f0842435a587d0e3161e424a0c6c18d0f96438c7cf90931e3243520c6c18d203633cc85690e50c360b2470090d90b92440c849418da12643941658cf3215a010c22390d90b9202349608f9f0c363d7414b90cd031a57541648283297e150c1b88d3721c639c43178b6924aa0984825825e9a6f43941658cf3215a010c22390d90b923e7c30d8f5d052e433416494bf06e2023405d83a5050615249e280a11c82099413185bb0b36430471f867b06762c02679d0e50b963e7c30d8f15212533a65b490929973188c14c8c32995b156c311929922053266263841c84eb4a1413a4b69a13e15e48728e0516d222c2646c55b19131fc4643c84511d531a6131909e987f)) (q (ReplayFast.packedGroup 6 0xeac1d482f505e2057c01187210e3e19d411c84510ada2fe49df8337173609fc164873704cd325e250807497f3191c11c84b306822d8c62b47578cfe1d5a5f3c60b01bd1d5e3ab877527fe2f9ca1994ca97cf1d5c3ba93ff02e23ce43238239282233a45b194a504ca288a3abcbe7059a1d5c223929127da354a3abd43308920b3405c80b1097a19d49f6864704722fe4a0a82b726621d5c3e99443141a10242714bf98c8e05c498d82f11386511a5f3c4a503b5298e16580a116c50a1e70c8cce83ab07dc0ea4233850e08ca35cc2870d71012e143804a88b70a1c22d4491850e1242530c287192d296e1438daa81ef0a1c07b4a59850e527a4e4c28717f11f6614387d883d30a1c0f44795850e1e5239ec2870e7922f614388bc91430a1c45044b38e421c7c25949c187560c52466c3ab2d15220e10e932d03a921ee3778f048dd31dcc3744663938227221a5d20b0c464822195d61307690666514868f0696053c3b4821514b6066443d87c5103223543ac817506520cac8b09611009e00bc31a85570cc6580c466487b94b620ccbd141998696589c1f98a5502860664531850325ca4d0c1c688930cbf206446a865e83330d2cb1383f30332220c27e93f910f611ec5308be72685220e143868f0696053c1de8769042a1b5c37c8a590726220c9e98a3d1e8204d4419882f0f8a22840ba8621195121eeb1383f3033213f49fc847b14c23c7ca3887112daa21ea256c4ad12a9190e2b486430aa125a60b98dd08d6715640b981b90d651e1e0db89692af5158e2b194370f0e4b62695c039260d201e40388ee99eb1b7c67a4b498a6e2c4202fc05f04b22d22686cfd118b23e92667d443059932be21c8f2c995b554c028962899572eac80e4c8b8ac24e6c1204be381420b345f1888098af0af41664bfda636113a49cc8a312720fca5f9c4a103612f1e5f9872a852718dc149829921092b464688bc68837446c88e84e7223d06c63bb852903de06c45fa8ad107ee4f6c050872b0e4626041d386eb0c2a0a143718099089d06c69ed80a10eee06c421384d127b60fdc05087770b8214fc2c3841b12bf257c8c9441b87ee17042c487772c9e14fc1e393db01424fb45fe80190836010ca5d4bfd87ee17042c487770e6e1bb4377964f27b6113c98d891b002e008ca5d46158c2a0b320d8c1b10e452fd67508a2297e74e243914ad18eee1c8c377872b27da0eb230ac61515a12f7e166834f29b52f4ea8180311b952f0e3058cc0937f1d0425d89be9493423c01e913a813740ac52491308013002404d433580120cd2242c009090905060048140828f00240a3441b8012106a25cc00909712e4e0048cce972300246f74b678012494a5aec0091b5d077600481dc82f700240bd48c5801223121bac00906e92d260048b5c968f00249fd40578012015a58bc00925d12c4600492a4821b00240864b038012473256ac0091b0124ce00489328ba700242e94a2580123afa510c009144927ce0048de493d30024645499b80122882364c0090d9121e60048878931b00244c6478380121e0a02ac00900a91e36004878c8eb700243ad45ed801217b23a9c0090ea51cee004873a8e6f002439b46438012190a2cdc0090b351636004858c821f0024087450f8012143a082c009020912ce00484b2840f002410349718312266a28cc009059602849678519269125669b78d0d071e34aa4abc421089125461a48b8c929f48cc9eb915291cf06143628b908f5f1ebc61948e39d4606023f9c1fd2d251ebe04f8bb68f5729bc04f8b788f0b028c166474f97261d3a3acc21317f91d3e1f98f4d0f091d1e3a48b108dff0824b0e465f865251b48b043cd869a0f3232ec2cf19dd187620e8547005113c68ff946e8587510c70082c286473e5c865908909e2430c2508495218e0014862870d064517a66569403257d1736250800489e34f5c84444c989864d1a029c00900a50f865f88c8f07362dfa1ebc0450b990a0e0048282878b0d3435e43c38c1634dc79643c18a0e1b740c4820d106e20c43e7882d119646e40e193a509e2132407e85e307c1080e167966c83e3011402084528237272c21c9564810307d4a02407ba4f21f9445f86b50e1a197a004c009094201ea004c3c1078a046c0f880091eee0a641468e17297e3b42004cde71eee02047b9951b0fc249f400481ff8af238120f8c11b03e202040ff8ddb00623dbc5e983c3040609021e1c08107820f1414c828d1c1e52fc76342038fc622dc0f8808125923d820ffc11b03fe080c6d88de1006e0f041e28623053219743d795051ba50ec64b88ef083ff046c0f881ff04070024027811b03e2540c94e87e101c249f4731861b250507fe5fa80091b6a37844a487e124fa188c731411b823601ec74180811cf600242bc8e89045e39cc24a8e6f086a111c735411b9bda3a240408e7b001236e4741802d023507c6040855b29d9046e3118bc28103046c979928303e2080c040811b03fe0f041e2861b089e541413285bb287a0f0c7798dc71bea4d0475b4203894601ea040ce830102080c3ac83b10fe6046c1e283c12a0a37b46dc8e4d11c61eac45d8ded00f639cc58184a11d110ec674183d7078a0f04a8283b1023637b4713895487af113c08dc07b07621d3c3ac82030e8e111c04089570fe6046c1eb8e831ce639ac9f384e71cde) (q (ReplayFast.packedGroup 6 0xf8c3759086885f17244308859116e11d421785030bcd10d622390bb086a42da37ac0a3014214ec2a188f28de3024445446eba7ae42ca32cc78b08ae566442645d18ba20a3442e464f807200cc01f8f7e8c87109445444a781d21584200927f0fce002c940441f842e084457442f5a56a107c2c78c3a84b72c4c1a68cc483e32c9c67d41d585960284338868516c506560c884908303060433a8773068a23e40ca80b727ca075432c844e83ab060433a83450dd1065605086e883030d143218181017202c405b80a113c606543a0875128224cd40af833b04c618bc7764195817202c405b8f692096098c77680df17e906061a286430dd60ea40ca8751266a057c0ea8253067607f494b84a70302511a0eac195266a07c4166821f1e6a50840ea41f1812239c20cac3450c8659542d983450c86065437583a9059a3bb419e815f1d422ff4a6d419583e20d1432186eb032a07b42d14195832a008c00b8f632caa0ea4378833f2b7e057c17a864f259e0b3410f80cd0f063b320f8c3450c863d8c12d86f5067e3b0c0f889948deb0d14321825b043e3d8cb2a81f518f9096e1a2864304b60b3477695bf0f623da212dcf630dd6024413380912caa096c37a81f503da31f237ac7752caa0cfc0af960b13011bae009941124c2076c7b1834102620654a4786eb1dd91bc61d597a128223d8c66880b12da11bae05087750e521caca0886eb0eae4d2412d833c8c93096460c4643868a2c043418143138118b61d594328c57282457c8afa879f061c13583ce8b7b053c0da83b08b77514c1d28ee68b673c940488a2280b351dc30085791cc6016494484028b531884450459b8bc635d22cac93d289916362b286331cea139c46388cf10d21fa46cc456d85961654b56435d993e0d740c48b7e8a3b2fc465385e3194513ee1d283ab09f5140616884a889e72d3c20f44bb8e921a745c944b99f1e3dfc14b8f868333066452b43c38ac225243868b2c870f0b2c0508ba2812302443e5432f8fca14d43c7427d8e1a1c4c90c418b80625c920a9c60b0872140425b8f2c81230244164862d0c56098c13284a30b6616ec2de82cb014212540a989c504fa12844be818a84fb0b2c05093f706d2138a0c5c0a11b660ed448284d30a5207b41a0930106761d240c5873b0046006413f828f1f8a0f0a0c5d321120a14a40f581ed03de50041c3806507f209f20a9c091059218b43158265094616cc2dd85bd0b520b2c050815309724cb426984a112fa0da40c5832f09750da61b4940b0cf512ee1d98315120912e60a982c90c5a18ac13284a30b6616ec2de85a90596028427184a127ee14a44be81eb03160cbc1d9831516022eb41e1c9a317f50cbe16580a10e8e2a420c5ca2512de154428e828082a7131c26082cb014216a42de85b30c5618b404882c904ca128c2dd8597094225f41658cdf12aa054c223864482a70b2c0c585a712aa39241ce84a119be268c0508495089e258c0a98bd50d12577c9f04153a97e0ebc5f6815281230b24316862b04c6099425185b30b7616f42d482cb0142165c24a84b90942010c2238e4312fa02ec1e18e851e5a4fdc32489c30fda05849e584bb071a024465e8bd5059e0cbc3ee8aeb186a300442b8a64865f02844b181538b4e337c5b584f3154a054c19786bd147a1c345448953151513ce566885707a220bc40f96df09e63bd4a2f44f3998e4b7c66c44b9859218b4315826304ca128c2d985bb0b520b2c0508597089e10ec70085510c8616344be92a3062212e40ed828f17d626ac5be8a551dea2fba25cc2cb01420ebc3a394c887bb21a444f42f380760bca197c0a107ba2b1c528850315861bc49a942f392921f9c3de87df10d238f495585072561017e5be944f072d016e02d805e82f70bf433a80a306be0cbc9bb817b01de03c4250826505e50dd6a9d804f066f38c45ce42f381460bf41978647162214dc086965d01c2057c37e80b50dea012417983f31dfe0cdc1ba8c591f662bfc7d843759fc23fc40dc8f98866f54ec93f9139211606e489342f39dfe0a44a9d828885e34eac1c4417b81e203bc0bd898c82bf191c18095d90e421c7c0af82f101464db4179833102ce26349bb43319d2e138a179c2f102be191c18095d904720bcc798898c85e70bcc213845285e7393c210845282bf4ddc32383012b6657644c6815e85e312840af8452857f110c227415f82be191c18080df00320bcc0b88eed06e20b3497d87210e3e1d1411c93492aae07bc29487d282e3057c390823902e212cc279860926910af67088a4682e3037c38f872102be0064738864706020bcc1b882390ad218ac2cd8375066e2e6c223807482bf191c18080df00320bd206fc6470eae0eac1d482f505e2008c00f815f01be05c456a8447057a12cc19b82bf2f5a4fb43e942bf8f9639c20b8c7570752037c98d864707560bd401182f102e23c84390871f15c607bc15f84b309720cdc1628c9705990afe323823908a63dd42b68e2a81bf1d5c32383ab07520bd4178801f00461c8438f80df066212e40a082bd057e19fc5f142bf8c8e08e482142bd857e2f9ca6040df8c8e1d5c1d583a905e20bd40af801f00461c846678ad519d212cc1a08bf9057a530467680de99d31d5c1d4864707560bd401182f102be333c56a8ce9047219fc5cd4ce9856e09fa667c7570c8e) (ReplayFast.packedGroup 6 0xb6c64045458a8a428a292c9590bb107760f581dc8a2f0b6c19d419d8dfe2ac206bc0a108724d740ce852501ad13e6050949b08721a54461853b07ee112c28b874b27d213e406487168a2f10e4935978903ee145a461c439033a597ca3c852587f2112200ac26f0a4a10e4661965f1396046c34a819d0e9612245c98015004251e41fb84488a4b0b2c29094190a12465c0a18ed284df1bb434192cf0a4223cc0519657139659d4b79852504de1ab44de8df10c960d348cb92e3073620dc3e780a30dda138cb0288c309fa558447393ab013a111cb1281bc91e71bb4050949b1986597c660937d1c5509beb2b89cb04de33220f1cb99224506fe44988910f8a1f340ba81e3037d2396215809d089d23663118ce68e4b1f1c16580df0e49233e1cd809f0541231e67b8df502e60a4a455c61f206922a697b9446913f12840294619811a5a5225cc4b90c320a6414a8fea9133008c04688ac910f0b2c2d9c0a10b6521ae341814307560c4a42ecc9523a22c322b6d267271a15b2145d07d051646fa12ec53b0a86097495148598c9e51f47d4802d20491f565e383b488b735942168d20879f200c40f83ce87a7285c2cf846d12b906be019855f02db53843f841298c6a00e41e988e501f601fc95987d52b5e04a441e81af0ebe05b4407845b2b4919ce05c804689771dcc9d684bb0ce65f12425c6750dd1209e3b587671849205632a80528a3704640db851a8fe747bc8f491e705e644523e5c013265e02340e481cd132a00a44ee82b702091ee621d92948f6b226491647b1926e25223cbc4a306451e3e74e87878f0649dc8ab4783852e2f322f6c5870bd91d5ea0f94a08e8f161c0f847458fb2202415847378b7e1fda37fd43f1acd19466fc94cd174d10be217884c89bf137ca4d40a9805a1554054463781ee1e0230ac8a111a518466cf886a8bdb1094aed45cd807e3e422e0c03d0076572a2cac5430a7a07c22b6c76b0eca368a149c2930c6e424414590aa8a1b528c4a44395872a4e8a27dd05f20ba4194179902089b34cd41d9441b88364812056c0ad13c62b5220dd0bf0b9a484220cd22f24521e0c19143c780760a5ca7143a180a6099a1b4c2990f0d096e1d08c44836745f47f69135036648b20f8c0910b8106c612d81f0822b429c846828d21b90176213805c81130244166405d8ad6111c02e80910a5e16ac1ad808906425af42b68ea12bb60084251898d0e8a394418a408980ba111c048852f06b6010c2b580a10bda1d2c715874509461364328861105ca1314497831501ae1064a448ad5003a5a5202ec26506d21bfc3c7875700ba15ac22380430b2e02441ef82630e6e17041e3853f0eba1d042c380890f5a045407080a3124e06c466f942f19fa3074b96973c836315ac2cb844700ba1d5c3c786ff06d2024413183c70a7e1cdc3ae85c10112010c1ef87410f5a045405b809d1be206c41d993911df90456021859529360b34b4a8ecb0a42134c26081a7039e0e945008311022a22b416780f519be106c5758a651801106ea17843516d600bc09387b90f76221c3f2850d1292106a1b4c56b0dfe1cfc02180910b820da405180af26da03bc24643698ad61bfc3ab844706d2024404485c086d3028439f874900865a549b58369092a138c27d81610fe62b52044c0af011a022430a46ff86b613443ab838d0086024449f80a3015e02dcb3a88df232e5a8cb79858b079220cc3e287970e8e25ac08c86fe8f2f1d5c3c7893f016e0d6c374812507651e3e2c18ea10ad6111c021809d0122593c1ad84d1094612543a38963127e506405780b711be465cb79858b2616589c6ac4783a2660bcc9124115a9ba0454486475784ca37ca2f6c5ed08c51d1624a91c48bdb131469b452f8ad65ab49d885c0824b34a42f640fd803217c4456405d84ca03f43a284a3000a111c2b5809100ba17042c48587024a44948a5914521f235b42184125805e1584b9187df0fce21243de8125240247f42bd9170824b05cc8d6952080bb0244251826506220c542b5874701fa111c02184d10dd2017476980af0766237c0e382e3255e162c4258df080bb16ac04884a304ca0c4418a856b088e010c49e892f098a576ca56801d00ba2b54b4a40fd81fa099490840fd888e4904926915b094600143a2802f02e614bc09280fd0ead14be01787b50f7621a43f282430a5e23643abc495248d1d16251900d088e401c3a2856b0086098c7de82651f6a1584002803b04821f7c94592711ffa17247ab861b1fbe0c443ab8df109a613443ee831726423d2c7fc47579ffa11546c38ab720011d162518005201a3ed42b0828d052e3f1c7f6808d0dc64b0424a85ed2002249c07e9695034e369239dd3211e2518fe31f896c86df061c0f4882706dd1a5e5848b210d2e2d32375c9b91321173690582f3224510d637590b30e76404c21a8447216d10d637590b30f2e1bac85985cd2176139c23d842b0dd642cc3a2856b0caa109c85f870d086a1d1c4b180910b821ba46af47478472004c050881512520c447698bc0886b1d1439d90130dd642cc2b88589086a08bc84b4745a17e1bac859873b2026111c85b85c9217642f49f990870c463e5413385d11eba428414b8bcf297e42c41b8874529fa23f485a47458aaa188c45388ab109210bc3c584552f8242d239dcf95217e421c14c84a68dd7)))) (q (q (ReplayFast.packedGroup 6 0x16c1334483884a0b0a1e2c5db2aad0ede48b8b4086ff076c49c40238046005c16688ad0b0e0264226416586ce11b40b28c3d15d90686333850e83170c0c6df40bd9f520a5c7fa408984c60eda032c0bd0ad201940508091031602240d08671078902f6252808909ae15a403280a10122062c04481a1078a191ca45849709421b2c05e867306fe11a43a1936b29a20b0c22a809104ca0bac1318a711206120c8b791230bae47da241c4350b82240c8cd9307237617341f388470f46123424193d721e11236841909d051a4252241d3d721d610c47d040bd84ca02242678065012253440d080910316022416186cb099e15a403280a1078a191c2a484a104c64a8c538844916d610e433680bc878b1ee42a041a18112133c044809100ca1b2c32a8597288a135c54c85a7078a1842044c497094202440c586cb0ad21bc42ca964f0b120684044944308a611242c3844503ee26cc16241f783ee07bc98684fc8113019404441a18de2161424b809103161b2c2528065014215a4b27853f2936464c24781ef03fa1b82099c5c12115019624681330cda125c25093db00ca0994165818b01461b2c2b4848303425174271938b016a02bc275941104c63da2275c56908160eb476f8263010112362528ed28907120c2ca82c72351120e2d691de8343128413281330d96028c0328b01094a10d49ed81a107e613a40dc892d0b06130c47041a1826619b424b84a104ca1b2c0518065160228042528435005e4f6cb5182cb031603842b48597175a37d448182c7071a160c20583ad0e4202740578051089216b4261848300de2434222879d0aa211544308793136e11dc50a816992e2256a099c06504ca0b2c0c580a30d9615a425086871b7e153c325844908a60ed40478b53016a2df4175892d16022eb2032c1a1084e114c0d085ad084e0994165818b0d9615a42cb80b7016a02bc131867100ca263434184cf098611243bf81330aa238fc2e941338146152c010802709d605a4363844480cb03bc05780b5016e027405181f500ca1a0c0fa84cf098612340148e4b02651236b518239002613ac19d838d0f2607144db8ad3163906869bb80af016a1284165818b0ad21b2cb278e190de216244948595014603bc224848d088a4db424b873f0341282609588f48d8f38643a8860f0d8d28062508fd101223e9462c94af285e20f40c592711fa6098c7db957f166611224fecad50e55277633384b291bb1f1443b88d50bfb13d49da80510bf91b661e7882e8bfb1d941dc97b12926243c34685572a9e15dc32b88a724fa212444d86d911ba17f439e49d5a42a4f5c89849c58c3e45ca273c96b2dae139c9f848aba04622ac83549c1a7224ebc1d643559c6e0d524dcc6d10efd268e05b89091d85245e59485e1164921ee9eb8fe08e8f2e7c5dd93f1176506660cc8a688b4b245c66d44bbade6465c1cf9418884715ac211874684ab4fb433a87730b4a526c43d82cd2f5a185ca21825704aa098c13084ba8b4b02842d249439b16594c2ca862e925b24b49954463888e118a497c033260d1de63bc93c68fdb053c53042738416457c97882728c7f140c9ce42498ebe0824124843689eb084c97a952c882b347c1cf8bb8822f3594b028117156624bc2378d4f087210549ae41178596046ca0c40d7994e069c6908d652f4620bc40f8837105a20cc46a88190f8a0d340b587690d5a035c6708759029e4584035832912860ec206bc1431da60c5c0a18c3709c612ac6908d6513fa2acc239846f1ad2353c06b860b0fda357c4d18117074a34240c886e728624b7c63a863f252210ac27a411782ce050c4e197a108d22e8c7e484b705ba045a4d1c4e302ce0e347298de92f420b6c6bb8ba28b3f28b44ae84710b3d0d5e2b0974286ab0d541ab84e2932b4f5c7d2496f8e9e3b8c5be413382660444186450185963252225c501089514266b3834d1a391386051937886cf30944b78c4d06ce1da44d18af3132a310c1a697a3186620cc1f788d50d26165cbd8436798a625bc27083670c9613541fe44e192de31341f98bf709c214242828c551892135413744e1984a4ccc270842c9347134c4d144f189e2464a4d1c0a309ae0ff24cac4c3186525f61a6814f00d645843ac8c4b19523bc24b7c4cf186525b6341872689c330945fb8a0b172e30cc4b69623180e0d1c1a48af309c2314a4b6c1f512da135c579496d869a0d1c6298829180d00160028173201925ae75695f7274d09ce2848273013e31ea2c1c6cb0de22d3c2c285830965258e021861913aa0e2a4aac08d0281254e05181eb03ea352c996493f8602344249ec4d3127a028c050940b0e4a324a2d2c675259e16945fa493d89a6220c1ac8c92910704dc441493785a22426252805289db15e4276428b92120a2c1468299209924be5598d6508e635a2486c5491bd6174a47cc43d089923ce700907691cf12842518312902f0a6c40b48c389423fb244ccf6319a11e0e3c197028a37027428d473786ae1cda1c3c60b070d1c961ac8a8c82b305640c1464380663aba2a2c53b0a89161e00b88988a8f0ea4392425d8a8e0972115c6750455102e0af8cd28317161c321403f807e062a1e6c213079907e60f581f883bb07dc0ee401f803e102a38bcbf308a51bd61aa86f4891707b424546ff92fe2f022acc5592b0d1a565ae82068bb3) (ReplayFast.packedGroup 6 0xb3c30d89f714462e8c690953528962e7a0a9c159068a059c04882cb099a215c0718d1b1192182c2d88a230cf62e7c0b791cb02a6086ea308d1882df0b2c44140db81460284305948b08d2036c504414ba75a10742c793bc81c705640ae815b0146038c1a286f502de526c9a6814b06a258bc16d85170e921d449d682532f1211a470096848297038c0ae80a302de06749a6815902b6215c1a2835d0436052c549826f15660e4c9338837112a457c3928a4684df028c55786c129361bd405088cd148e0ff413786d70dce2aac21c8cc3098e4df46db426f83c22b9c5378269296e2c1a0a5c0a3269a11cc682814b11f65e3c6b48391119a2eda0a5c47301464d3441b889504de35a48af814b176d09be23980a307fa23345db87af12e23ae41378d5a86bb028c42b8d611a062ab4a4d83fd26c620bc4019305080e31c20b7c15d02b2056c05180e310ae0d1404882c91ce24ef49e78247059e19ec0b7970d06d62ab46818bb5186231c41ae978e86d75c34a04882f103e0dac5498a6f148e5b6c52e436bae1a11bc1b583f31856303c2f0860b144630da1b5d409105e200c41b87cf112a0dac62d8b7918ca1eac2f089712c3e31d41378c6e86d723bc05f85f3055a288c1358d0922be2e521aec0bf0db105be0ae815902b60d1433d8e7106a216c405180e3120a121c3058cc106b905760718159068a4de4954816f05b60edc1a6815d2342216c237809106d62cd20aec3b702b24de41a2816f2c5e0d3459b868d05b619240ae899901c633ac1658b3d2cea574c069841529122d0421d8ccc876f05641a2937902de0b6c32480e32c5e057495483b70596359c66495d301a6522470084390e1235746b585e317010ede16d819d27c202441b5c60b1ce21764bd7833e82df05744cc80e325524de40ac834502de0d34683836b033a4f84048860b0b62574ca188cc11ab90dae1658cc906d63574a188c3486d7034cb7489cb0ea21d0c3a596571ec62e4c9f48d6b256a2ee416785e082df05740718ceb26f22cfc592836b059605bcb3a8b412cae272c9bf436b82ba038c9548ceb2342216c2378091166a16c45e1937e82bb038c95482c7234211cc16496b481c70ee40ac834502ba134c071834d0ed62d042dd8a330c762c941c986df11f620bc40f85b315fa52dc4948b37059e1a341db836b14b22b5c13485f326d61d04a6d45b3900605641a280bf0b662cf42fd8c171142091c34693cb166d16ce2d98b351d26574a31dc4d301c60d340ae85bb14662d049bc8159068a58bc16d8b370d1a24a44cc863b2ba524a6129833b067a07b4339c7410a5118ee72e882f1006085c1a68345082a2cf404885b31ce22cd431d833c882b0a941ce85fb082916ee1a68b4126f205641a282cb044e0b1c59e89990bf605bc592962f05b62cdcae9868d073a1054b7f8197028616ea20ac76b069a0ee4933882f11421b7422c8b3882df0d341658b3d058e2664bc295d281c7134c0ae8d6b01c62ac49bc8159058e26641658d670eca2cfc109816f082a2ee49338837105e20b43398d0705b6574c2f184e708b23572339c81f28ea30d20b7d379058e26641658d67044e02dc33995d32f0a341a071c15d1ad6038c1ce8c3481c7134c59f80e102ba35ac3b2821326f205641a29267105e207c494944d1d66357436e80e326d64c3c3a087432cb6341c9e1819104d22724a6d80bf1331038e6ae8d6b0eca084c933882f07722ee479d81890a0e038c752816f0f2924a640f880301c235ac0ac809105921df49fb85b30b6218bc4cc8bb92ba631dc9c39475088209a468381a31cda0e222d9c0912fa505760ae84d327b646820aec15d0b66134c07093790eee05641a28bf3284e3acc0f6892918d24de4050815908a6112421d893b0d020b447b84929867e1d24b8c45b381c25134a40834d05cf2cf42388b3482bb03842d9415999be028c173815d02b224a4a408944925311cc2378cdd1e8602443ba92d482b3314466f892902ba0564a148dc09253134c4a248839406306a0aec159125234740488cdf014605743ba8883128a247696a88c89107134c66f415d99be05742698d1a82bb24a468e809119be028c0ae8d19125623220aecb9f18a2337c05182e71a3e1d7c81491cb123a51820acccdf068a220c66f8345043a04dc0ac80a30142057405c80b11ced24a666f8929127a337c051847305cd24a660d8b9f19be028c173892918a211c443884731a2a34647598d1a9253337c05182e7290211cc4a2491d9406027c4a8491784a64c020efcaad154e077c537490d817e03046364075884201d4264c4c92f81209e2608d568f9705cc63c47b9950629f42818a7a8f6315943d843578aca0d5a3c0c8df1b5a138a378c18703d100e601c8bbc8dd7588448e46e184d20a82365ce3b18611b1e18380528d0f344c1ce8c128ce70e9498e413d8b2a108c09e466781460b2caf785e327d5197e03280528c8f028c1658b3b1a3631c46b08d4928564dea2ebc0a30fb9174e3b78827184d17062b380651dfd16264c886eb1369161609b81808b0715ac2c481f080ef03ec31a80770f01153e0328e4e8a9704e441988d522c113aebe0929111f909de13b812b00ca071a08bc09d01d233da06bc34d02d61ab46b2842d01ae045c777448f9852302ca2a937b28b220cc08c865e891b0244133405b8f96)) (q (ReplayFast.packedGroup 6 0x2a487684a306460904895912f114a062a120c1dd010e3e9c05490ed0c4602749898e2322521084be084551c3d0776032913509460c8c04e8fa722664c4c89781db0e9a1cac3868a5301462b8413281732229040603291350d5a1b4c080911483170a3c28d4087a45644c47f48561010e41ac3c1818a810f275422391310ac23fa4018808704821f8c45b89d524424a7c25087b4810f275404391310ac209cc72c861902a6069c191963904dd062e0ee80e904ba4e62043c18b04e6021c12c8e58810f062c139808704b30ad41664087a26215847f4803104821f7c17389d5235e4a2c7f484472442021ca7d840504b2108490e42e7a26241ac3c184a6831727540c58fe92456186c89882c905ce46bc72c934085cf48ac30d913104e6380491085c91eba1e3c09d8618831748ac7f482c9031617242e592211c0246ba0c5c273245644c42b0861b00623d7472c878f0c324b0c046957d1d2a069c1218f0f0a7a1f8c45b92270bce1c34916818b09360c8cb1c9222850b0c5c71c427384361e5c898821b0942489c91682f304df1254911425d9cc20c8a10dd21504363fa48bc804f00660384722425988aa115cbe0921c84370964915821b1fd1096690a88a52262316472c922a8437038490a969900a24874005855f11d620f494592210b9210cc22a97c103c3132421441dda45641ac89892bf0fce21142b084a3242a23ac7f441c990f2099a0d7ccbf196211bc54141a39a5a2a6c2378d22832b07746ea831282df1284228416d871a1d3c5be8a11150a274c604415b81422c6c9d780c882a724dc133405b839a016a06ad58b0a62267a065c1af2aa9025632084b3075d001e0038152811739245e18acc802f001c07f8785000e05641a289992ba6052c2fd815b002e41140c080950116038c18b8b29173e0824678826b030e032c1678be51046209443b8809055e56841238bbf2796524c68b40cb84d64ad43248d1702a2032c68a80d5017e2a5cb2b8e19275a10742c7833c81ab0efc3a240cb877e032c74988090fb1025600b904502b20d141d394112d11005e0a580072ba6056c3b389990bf60efc00b8159068a1bf431485e301c633c4b1782db2cb6345c5cf91cb0d1a025468c86dd0a0e4c2445e4095834633bc70084fe802f001c0ac83450e921b5c3a5801713320254b1782db0dde176419f833d208a07f412380d502b7038c68f414b81fe5ad206ac75f01c6345c346880d08d2345204ac999077e574c36b80ff02b20d1404a808b01aa14241a685fb0ece33c41358629208a1bb468c93c3104a208440488bd11d21a3412393cb1a2d035668f8d6718e60784683409596522cf40f08b2481175c4c0c08de8804701044c680f101de022c0e481071b5a226401487510d4e0964789873b1396145c5a34017800e03fc3c2400781aa16540ac8253054a00741a2801702964aa4003802302b602543a888c0800f0564129834501aa165400b814b054a0074954800705b62f8432481450129056e152801d068a056406a8595002e052c9548253050a008ca23809503fa3c420a5c25302b656f45ee85170ea20a14a23401782b2094c152801d01fe1c5400b92a906ba346a011c34502b20a9400b80070296574ca5b82530b2a0194142830f062a0bbc48385530ad60a3c01180410e921eb20b3c2e7146502561528017012a03561a28d9b02b102561a281590b2a019418882db050a0c4416d809503da088426c95be812b025433995be812b07d40fe851f0e8614a200bc34502b2001c00e8153002e1d443a195bf03da14a2011d5d302b20c5c1a2833705221c9c144803302ce38b40b6824c802f05641298345058e035407f801703da245c133856b0045005e0ac8253068a0b1c38a801705aa53542c380d5090a05bc0ac8345067a065404a826700ca509c38e8db2832b4c6c18184990946112a0b7c7410e920ce458f82670ad20c4418781430e460eca0a5c25305aa056cade82250ea2052c00b848529a9052eade875104a6056c28b814b06d9054e9bc84d31941007607f8153003a4de405180e30a42214c54b415d803a056407f852126f2028cade86a304a60d1499c815b043a2d2406e87d2803b05641a282530a4203fc163801d02ba05bcbd6949a82df0e945f04167871a2f846f4415d8a4205641638229068a52dc129816705b62f84040825d067a27a43a880ff02ba0a1c72441678a4203fc0ae97ad1c9100760ac8253068a056cade85170ea20db400e814b850a1654133401d82b2094c1a2852102b6145c07f82c7296e00740a58af12935054e0718c6681ff06540b7816710ae056407f86f502b6054c04882cb068a038c7248e711a36182cbc493bd1446229433d81170872472c10d8b9e832b038c60d416f8596038c54b416789a603fe9bc815301220b2c0ac834501c62a5c5948d170422054407f8857255211bc68a82c90c1626642d88e7114460efc05f95d31a42059c5cf93e92cb6346467a8cf11bd206520b3c2cb152e275c4ed861b04e659ec6788d190bb232ba07fc1531a2e2ca40a882cb152e08449bc809102b20d1416497d30b62266468a860302ce53bc40580ff11dd059e9fb8b9f030a06240c38d1919e20b6c1c58e010729054e07181530596059c46484c12551059e0a980912fa64aa4305815926f258c46788b29068a4ad416e93cb04b2) (q (ReplayFast.packedGroup 6 0xa2a07bc1711a4207641658a97036a4fdc60d82c918ce02fc04885b127d2346436e808b1ce2182c0d38c8f0302347c07f861b13ee390c05c87ad1996050c102838d074a3394678811516c20644248826b01ee053c08f9104840b1cb44e1943483b30b2c9fb8e48836b08641088d1b09a62ca20b8c2cb0eea02440da82cb0eea0b240c080910c3627dc9f6871717ea3a54a13862f02e2250c0f58f471dbd06d648e8d1a830313440c0835b12250606048861b13ee1de20b7c5fd07b251c20aec22d04620a7a0a5ce011dbd033e1a281810b0a1642060c14b1a3a03046b081b502de095461982cd02ba4b8c417881f019e06ec68240cf819e356c1c792df059e21ac65141bb8f8e0ea406f872a836b03046b080cf1ab635a42818d1d18660e74999416f82962abc0608d611a3a1dc40678d5b176e5dcc0c48f6d06cd052e68e80c11ac2033c0a59773186626c4999414b93ee192a060c16f1ad21ddc9b68aaf09a2359c0da8bb71a3a05bc269814b1c6a20cc46a88770f8a20bc59e820d019e356c0c4969d077213046aa8151121e13d49da83632f621e5403380c1109d06b610981bb2a59033e0d6820503b235a437d80ce83b3076410281ad098235543768bf309a625b444b83e104e507660d684c11aaa0e340ec8d6917e6134c2688273967a054468e8d6702965a7448783cd0762195441981192cd212a20ecc38d035a033e26980cf035a13046aa84d103b108160da81ac83b3359c3af8b3d042227d44fc8d1d02965e3c0ddc833107223720dad3ed1ad205be2698b3d02de34720d6c1ad019f2abc68e80cf1ad24f6c0da40cf955e028c59e89f70c96033a0dacd610dda34740dd838d112e038c0da8754837734746b09333036b005465141ad81c213e2067c2130eca1bf437d9267106e22545db81ad0dfa084c3b286fb019e499a0d6d15f1ac105be619821304f6033e41988d510ee1f1441c89f513f213046aa84d11ace14242fe40398136034401c831500fb0194133403981a2033c01c84a30b8201f20b2c297052a41c203ec4b901c201f4b978baa80fb12e4070807d02de43da03ec4b9053632ac38390248073033c04d80d101c205941338065062a128c2e081ad1f523dfc540803900fa3e8c6108fac835b06b462c8ff4835b2164ab887e7108a4c1c2b08f891d522dcc7f782c71c023f0a0b2c0d1013603840b28031047a5ae413387e70016013c0328845062a06b42539307094640da0d6d191207e159442a84a32305059606793ab03b20fcc0b2902d0376454a0b7c14d22790596068809b05960d9c31181652056407403283150e0e49ca0b2c0d10136033c9d581d907e603840dd802d02ca013c037879f0f3a22fc45b826700ca042c8aa416585960d9c31180e121ea019487c855d0e1e09ccb9090f31842439a067c09b01a25b8405180e102de099c0328315061e0424067816501a6099c00989e1035a4f649e48016835b16fc2db87dd2bfa13c20b2c267059603846f885bf13c204b605182cb02ca313a067c2670146038400982272ebe2e2447b80cf008a170409682050f924f2c3ee932a825b3cac1a1812c82df0a3c16382228137026c14782c700a638040b7409b8cbe4eac0ec83f305960d9c1a7834501a2028c07082c700a60c6c18482fd07060f740da862301364cdc2b08e61202e426c0dd81ad06325cd46028079073106d67be9293047a1f9c3d081b5213a10147ce41b5836a18147c78405809e01ba1eec0870646188c3028feb2e6e44ca1c1c2cb06ce4eacb7080e1044e1a541c183dd27b61d3a1eec0870c4646c489994d720d90e661de87ec81a303440798f2908a503ce16394a881a3098c65b80f301a209849d581d905960384009826307320efc6f891972de6162c5c543bf8d2238621ccd3ab03b203841cc82c304ba10121ccc2cb1be20f748cb40f381a209841df96e12756076416580132bfa29dc07982631be2465c1cc83dd87ba0e6cb7943dd81c20f721ccc2cb232e0e6461c88292de60b3ca0c85e1197103ce1318f290851034613093ab2dc2089c0688263080e107420a8f2901e5107634a82db0ea51056b7093ab03b2028c16580e1080a062c1cc877b18721a7c36a896f051e0c0c043883b0c460d9a203c26104c64eac5c481d901c20b042038405051e13442eb440781a2277a202c9231dc10f7600b8ee0877f1a141df82630add0efe2b5960c876f43ac0739116872b028c165835d0b150e461f98aef15d24c2c57b436d8cce4f621b5c35123ed0d7626a83d286a303847ee814d22dd0cf628593728673028ca4a94aa85e702d4179431b96da0fca179c10d18450b9e734833a856b002c18d4273aab61724a07415580e60c8a079c22701e6033c97f96e12dea10a40aa853b0a86164c980426f8c463aba12ec0a303150966322844e81675d34aa340ad816602b2120c2d5016e02bc05a8e691ed2081c19d85170e8214e472841f18a424f3400a890483bb291c2398bb68317005c9bc41019f4e062c8118447226644bc0808421084e0774043410189460c8c0c59023088e44ac89791331f4e128489a855d0482021c2b58495225a04040f885830ae22c5487642418316408c89784a30646128489a91330e1a1574223912b0b92188c2f3849511660f7489641dd8c4615548959129134e10bc3c5418ba2660774043809d1f4e) (ReplayFast.packedGroup 6 0x1d9406d839d079620bc40f883311aa39c42d8861b13ee4f5c062826716d610d470388790086111c05887ad163600a406480f51b2903169eb802b27ee024416483a5297e072c0c0807701fe022c3b280db073a0f2c417881f106623542d8861b069e0d64130830715a21f8493e80c50c3e2d84064960509f90326b6f850319b201ac6ae40c580564fdc16580770e62024416483a5297e060407f808b0eca036c1ce83cb1066206441785b1140e010c223815b26fe03148c4918f0e1a4632062c61b063e16742d085750ae6312c52c8cc68057060403b80ff01161d9406d839d079620c43fd809105921bf4165861b01920984062826901ee027499785f1297e186414e802b06c23bfc9eb82430fbe203c07c8adf05f230fc30f909922ce56948c240f98122186c4e2808681ef0b2411180c58122032413080c5059601dc07b8731030203fc045876501b60e741e588370f9e22542d886fd0c36047c1478bc919ee162456f830501f20c7c7be8dc8823f02440648261018a0b2c03b80f70e62060407f808b0eca036c1ce83cb106e1f3c44a85b10dfa186c04e80f9010e0a2419b864305224bbc08040f99c6635cc2208eef030a070c1078bb4819303dc062818100ee03fc045876501b60e741e588331032024416486fd0596186c27182670956091c07c8df5175a50bc04e80c9076658c4a54968d04be240c2b894b9109a218408f845508d6118c23a843912022c7208fc2bd27c21694985868f064e19749f340f98122036c133818100ee03fc06280f709c60b2c114808b0eca0e741e5883310320b2437e8e0101f2047c45140f9848e0ecc1bb83712c6213ac16082c3040e4f847bd85a481ef0314045807701b60e740488e7105921bf40c080ff059605ac1ac8267048e03dc07c88a3264e382c75d94a905860af40ef809f20422f4c82d40f99c020b2c30c844881ef024406d835904ce091c062818100ee03fc0458765073a0f2c41988191ce216c416486fd059637d45d680c912a625841d98ebb11ea0e2ca54968d08d20b3c9f096fb0b49031606d80910592060407f877d0c5e182430380c506b20894133968709ee0a0c0bc8df4818b01dc1658083030203fc045876501b60e741e5883311aa21dc3e288390c3603144888ab1146605bc2608aa8818b01dc165808301221df431785f32fa6060407f808b0eca036c1ce83cb105e200c16486fd01ee031463984411a9a3a4c683960d2cfa298a07bc90d15fa2b5c62382b10566027c13482471bbe099c719958c818b0244be982c9121a1df431786070a42060403b80ff01161d9406d839d079620cc3e288370772186c4fb960d09824e8c53181eb03da4b9c49d96a527a607a40ba80e9005e019c07c80f72616063c062894d1eb503de4f789eb035a354206dc07701161d940c080ff0596186c4b98a5d186a085c4928833106e20e43e2887711aa225406d8aeb02de30b407b83f3086e130461840f780ee0b2c52e8765030203fc0488925106e22542d893f714ba30c4256863f27d230ba06dc09105920d6406d84d3026e087425688f5251e099c30594a908d1036e03b82cb14ba022c3b2818101fe249441b889507e6134c8af8c308117022c06bc0911446186c4fb8f248117022c9fb82c901225f4c0c0807701fe0ee416589bb156630dc6b58bbb18ea353c09c8217121a180c4198837105e3d5440c8803079e091c16b8d090b62099c134834f06b233845a0814f0652080c0f4408b80ee0244165808b01ae2acc61b8d651776027c9ef89710b62182c6608d5e81af1dd404885b12e31022e316818100ee03fc0488d6b1aca022c9718359026e0874419928f030620641338ce10292091c5bb408b9ad6035c5a04077983605c40458b9f05962a5c0da8c8f1a42060468f80910b620b2463380f7017e01dc16780db069e0d6417c8ccb165209249d98a5b1a3633c40c2877d12860e2206dc077059e0b2c045809102e2060407f82c901ee03242d889a5173e323c6908d1f04ce047c1d982db199652a428a877d1a36392440e80db1651047e1658bad222a18649aa407781220b2407b85b1191e01dc0ea8965023d07560b88181011602442d882c901ee01dc5cf8c8f1a42347c165834f06b2332c59482491a361df431782d103aa0c4a03bc17118ce022c4d28c8f1a42060468f82cb152e276c4eb80ff01220ecc1b089631dfe047c182834f06b209841838ccb16521a3c03b820d247248dc8c091d521a2195cad285df0496552a106d3d722b2455c7d8908f0323012c8884077829e186c03b8e150ab215cc403407780ee44f484590ef221a44fc2ef824b132d01de0a7861b007e187c1218fb9140e201c84c918522ce1f7c033857300ed047e045818101fe024430d826711fa076410291170322047a102d3d71f4a26b488c41d9a2424f5c8fa41918596186c2ad954f11621fa44689503005617c4a17411f8596240c30c91f081ef060407f825902e2022c1658a030122262407b8181134a2e7c6478d1f0c360c14130830705f23df4b06811f10ce21943f488af15a240ac731901c823f186c4fb82cb0b62047c724877d08a63834317411f8c36115430584751982370a07bc17101160b2c50189a5030203fc048861b20ae098481184b9006222aa045c1710596323c04893f703b20b242d8808b01ee5b4460d83a5181a))))) (q (q (q (ReplayFast.packedGroup 6 0x2eb492b8113297e03dc01b410f81de03c416382cb00020e345d68269022652fc07b96f30c8e0e6c05b945a81ef0b1c1339495102652d206dc2c70c9a036c165836701ee078c62c91f681b7098c032856706d6036c3798e0b0e0e386c87540ff81460b2c9368b0c81f3034cb7440ed8b46380c01440d1816a03c419a400f9d4617547124009a926509476d40018012034411382c701de000426797c111fa119c179400b81c2086c1918073226500062678037099e13440048263014603840c580ed01f2188c007800b000200347ed83d523f103e607080ed0c462e64b958fda81ef0b2c1b38b990c4641842538fda81a313449ed8009046a089c0518453089e229432583f90946128447b832b01a20a3c7e2837e81db03849078fdd22465d548fd40db9a1a33cc25383b6819b0b4c2c4814d19ed002600480a309a2133c0c5400984ce165c06684d127b6089c05182cb099e13049b680b5016e02bc03285950a7e0f7c3ae87410e7e0b1c6c58f6901de036c2b3836b01da12a421a810f0012124c02480f709d20c6c1f981b926ae0ecc22c82cf186a03e457486972bbd03e62408bff182a300a076c0af016e028c1658147028a012407b836709d203b41c6871304b6123c50840ed823202749ab89610ec6061407640f781c2466cb4c942e81db0fcc1c894550f85036e03280b727b6017424a84a303a6035e5be87f308690336268975f17124eac0668267099e4db42ca873f08a6113c24a88fe81930eec37840c795aa0eb437783b4814b183c309866880f72a1c2388cd4806f00ac06040359f4e21ec7f5803700ca00d47f6405b8146192c1eb403580b63e1c14c84a30646235c3f380351fcd016e01b8feb00b6397c04680651fda017403d8619088e1cac7f384a30e1a270c0528a83035e32c41f793f708e2030203dc2cb006e3fac032805d0e560fbc28e405b806e01947f68561088e3f9c7f1870d01924a7a01bc05b1f0e00dc06b84b900f63fac043855b018e3aa41648e011fc5016e06b887b00b6036c0438feb0c46156c30c8447126e069c7f183231fce17241e18fed093658e47f2407b80b6021c43d8feb0c460d9c25c8447126e3f8c1918fe70b920f0c461405b9f9e036c04380d710f63fac3118267179e22947f185c922063e1c02186191fce04ec02d807a81b7021c06b887b1fd6188c1658367010e3fac31184b901de036c13084a10741036e078808d0086028c16580131f9e0b1c1338d8b297e150c4e6819f06f619244ae8c830cfa0aa206bcfeb010e3f042e586231cbe22d2064c8bb0fd2235c3cb40c78ab6546c2008f8680f7021c191807b27ae3fb42508fe0806b12e401a8f86817f2504271408ba1ce441c7d186432201016622492eb08a500ae164802b0116016405f407783ce03944bd4059859629d49fb8c7f00ee4fdc06380911ce20b2c0c080ff071a03dc41988d5103221dc30d89f7026e087406480d727be11540ab9793098e53fc64e8ce12d9a01ac2ab805881934fdc65080770dfa0ebc9fb818101fe0e3423792e519364e4cb5740c783020e349fe83af03024ff46b582cb156201dc07f80f7106e22549fb93e11ac64e4c31f8d5c817f022c01580910b6239c41da8a230c121462045c02b00ee022cbc383e117e2151c4f8408b819200ac0c080ff0122186c04380db017e2eb449b826105120c8c19b802f011603162ad8555226502fe165818100ee03fc07b88310ff6036c0488087019202740158269018e0a8414e8555255a09a4165818100ee03fc07b882f100620dc3d98091010e027430d821718b602fc07680c50559031e13482cb030201dc07f80f7105e200c04880870056186c88a82671f9e156c018824718b60ab415780bf018e15cca8440f782720f2410b8ab081b7024404380c9013a00ac0c0807701fe0b2c52e8c3517d2085c3b5952d017e20bc864880301ee099c26e80da81ef0244043861b126e0984191802f01ee44cc08090ed04de449a07bc55b2a3613b43f082b324fa15cc2ce40db8c3644548f691990b96174478e91e5088e4782064c02b05ed0316018808b9b9a3a340b59438805700ac04596d10122031413082c9011600ac06d818101fe186c1d28305060e3df49dd8bc919ee1624149831f009e08bc30f8dcd2bce398c4ce8e8d203e0844136826b017e229c68389c70c6d0316045802b01b60b240c080ff1bea228c1d28281057e09fa045c02b011601dc06d839d012216c4164818101fe031404380c904ce3f3c5d691152a063804a5f87df23ca596c424878b139d0326045807701b60e7404880c5010e0274015818101fe1d941e588310ff60b2430d8261126e0c8c064826902760a8414e82cf05fa00ec0d9861f0e1a45da064c61b05120cdc017861f226604041378290818b00ac06d82c90116060407f83a503a252fc07b80c5047600c401d843501923e4a07bc08b01b600ac04882c9074a52fc04e818100ee03fc3b2839d079620c43fd861b05460a742f280c904ce2daca1791210e1a449418088fd1206081432c9117088e446a064d3f7030201dc07f8765073a0f2c41b8895106623543e2809105920b2c30d834f06b2032407b826b1a062a4c48c92d50c7e330c68040f798e6318409a87592bce01aa064cafd04d62c92062c02b27ee024416483a5297e073c0e881cb034e060403b80ff0116) (ReplayFast.packedGroup 6 0x1240518e030315009e7b180231cd20cfc16e893100160bfc0108001014603b447b92ff264258dc02340238042012400080a305964dd442e846d06fa012401084e101462c0400593e5075a009c2db8023046e08d411c80811dbd008e03980230d463c8a013c00b27ca0eb41da80490146008458084e129325bd413380230a7a0fc46c140239cd252c416380730a92496c6ec40218092008c01084d501a1008626a84c5005208e400596f500ca0c4400089d9004e008401282370036008c024858b27ca034ca44861d087238643a5965718c6128c1c593ab013a3bbc005838d0596264c4a7402980460004024858b00521d4434e86990d360c845b780f680530b1c0058023000201242c5805b05fe0c2c9f280290b6a16ac49983b31a5200e424c865280b70b1c9f28023001600a42da85ab12660ecc01c854905c6070201cce2b081a03dc957402984ce52a41df4023ac42192c01196211cd20d94005800100520ed45ed815f0e6d00a641483b318c61baa011d6211cd20d9400593e5004620a418080a5076616d43fb402386ca588434f83b5075a1dcc4ee82e90cb61fdc30783da80175bc401c805b0016008c0098e692bfa01cc2db80f28017016c01c800b0092504405184d51f8a004c734833f2b7e3d8c1f7886d016a02bc01481111319016e01c800b0092000402d8bdb09c21a7c78680130b6a16ac28781a12ca1016e01c800b0092028cb2b86eb031500e600580490072016c12e80d10cee198a02dc0490146016c26a8b0080e7034c278405ba866002a01cc0490002028c16580390b7e0f4c5809657084a386201cc25d23920342005c04901ae002c02d80730b7e034401c80a306d900e601c803501c244cc131806522f60174a8f921681a3028ca55407380b61ab4005807308aa035c0098049010e0b1c13380db2952188c1df8339094620ea02dc00b00e6035c02480d10092097400980d30b6e13c416380a3160200e43ee80d3006a0384315811300b62b6c0d8826304d60cdcb9690fe81a3097416580a312ba1f7458080d30026021c31182c70c5600e4089805b09e20fc4a4a405b960246c456d826b0361002e03980490146002c02d80d1031603ce00983f5014903460098049014602942db818a80b7002c039801300b616d4052ce692bfa4aec49d405b8d5a035c039800b08aa004c043869101b60c843118039088e5c72005c073058e034c22a80d70026012400584e10d5a1a7c7b180f30206021c06d8bf10c460294734832106ca034402d40f38092138434f801304c63c8a005c07301a6004c00585b71cd213c42a482632601002e06b80350092028c165808709aa217431189ab0d6a48bc25284a10015036e07084790b4101ce06b80490002036c01180f300e613545ed405b806a004c070886d2266016c0aa4073810e000405182cb025a4dd442e818b0e36188c1638ba5006a028c00096a301c2027418e832300e605cc9c18b7481e7000400980a30596098c086937510ba11b41be402381e60b1c009826300ca2f8416a8039061e0c54a5f82df1cd23c8c057898d004606942db8541087e2e6a086c69f1e4503ce02480f3007202d405788de82071a7c0098f2281e7028c0c58267002600e405a80af0f5a2c6465b40db809200041ca40d78092000405182cb16fa1d3c06b80db09760d749818be081b71d3c5be80490146036c079816d0ea20c8453382c705b638041c240f3814628440008c8504b60d34165871b0e9e2df4b5180130e921d2c37c83210d6210ac293888f10fa18e401c8e43016a1eb44e940db8e9e2df400980db0e921cfc694952881b72df43a780f30092035c06d832100263084163838505b652a407bc43b07b6099a079c54905c60b1ca3f40db80261d2c22f860f0c2e5734a3f82e3255d035e3a78b7d0026028c06b8e1905861d443a58adb02da573453b40d781ae1d3c5be800101460b2c25d842900ca16fc79f83d281af1d3c06b96bd1c320b0c223874b05e1035e00082cb07de12ea036c2cb00d9012602480db01ae1ab49d582c7092a128c25084351d9a13ec07981b704b20fca079d11f24061ec490640db80920fdc06d82cb07be192c051800109c6035cb7082c70942128c24a813d0596106c12c836711b20fca06bc0db01ae012400080a301de03cc27184ab1e6a111c07b84a1094612541888435075a0d841ff40f781e203bc08680a302060b2c1ef800109c6010c79a80af088e0fdc0b0840b131a0dcc1d681a50f021f6cb02906881e703bc07880490086035c79a80af01e608e4086802910961bfc4bf8e5100ba0722079c0ef1e6a1bfc4bf898a81af004c02484a10c961254251872b062a035a06dc3ef0093012407080db23ee445c7e882632e5a45b206dce8701b6012407982c704c617041a8810f1c0203dc1f6883d1092047c38393d721d5047e7db8fd50af610947e9410fa85e1c1c4a340f7858e08dc96194bf024a249a079c0491a1a03cc62c91230e0e098c87540f381c2445c13185c113c90126165804906ce078c62c89788093036c07780f1058e099c77f80e101ee043ca178e072a760124028890301e6047c056d6f5015a164c05a80af00522734175810d033e392c17a83ad2e2a13c208fc2cb01824f5c0f1410f81de03c416382672dea07e44468a2110f2150c734825e81ef043c07780f1058e)) (q (ReplayFast.packedGroup 6 0x14e0008aca808f0004518403980022a6a014c001153d009e0008aa2804b00045254023800229ea010c001146d006e0008ac2802b000454e400b81420006010800100a600e4051800b060e0eb413080150036506c4c3835e80370004029803900162b7c0bd8307075a0b1c22c80a3004a5a8c32a809d068a1a24361801b0f2655244c28a1502d2287a00dc0010016028c02983070d860d7c1308adf02f600540fa947b2692000400580a300a60c1c3618689004a5a8c32a83450036008caa489aa804700040058053060e140200dc0010ea2002c163801503f2014c56f871f0bba10ec05183070d860d7c3548689004a5a8c32a8345135603fcaa48c5f19250056163800100a6002c01c8adf0e4205ec18380af016a3b7c4c6872f046e255400d81610a86152458186aa8017002c48480008017000402980a3058e0984366802308923804005835f062e0054000805316fa2dec0bd933c802b000432f80e1006a021c191802f016643b48b98013866e3162005c2c700020984011805308923804165865f005216042e086cd00260094051834f2c1a50cc338877f0016138c58b807300b2009c37c8367008e0052005c4c3001501261468ec10bf1006e00d8000808f009403640398046114a014c4290015009e070828906ea0a42012c4cf0015008e44f800080170b2c00580c0803702340a083331319005604386232e39002e00083450016008400a801b17763484306883311aa560c6b580530caa4584670834f194d006e00d800b09a200041a28023004e5bf441b882d004a27ec61a8d5d0c96178c1ce84e71771009600083450046009cb7e883311aa20bc1dc801b001613043b08025185e30b436e868d0b525ec2013c0a304265bfc49a864a804b0e742f18001068a49bc0008345073a565441988d51072178c1dc801b001613043b08621004a1b7436786af0e7900960008345004a3542011c01b002a00044ec8c1b1a32192c2f189a5173e141c91486c7191d006e00580150002006c05b80232396099402984a115be5c72012c81528ad008e05b800b0982134400a8001068a028c31185e3183626ec6168c352dfe305200dcb8908a612540fb4015a7b6002e000834501460b2c00596752de6084c3b796fd106e225400a846d003650640108baf0046351476d83eb1a8e08ac66440238596006ca0c8021175e0004b798345098a51942168bd909121b14ab093ab088e07c200dc2cb00025bcc4de83450c96589c5d740158596002c6f880150002006c65040219346000200ac00b00020d1416596f3014659d410996fd10621fec41b882d0d960b2c00096f328320e746a480a32cea084c4de864b232e139c6ac8015013a0a841348e332b1a340c4b382c718e1005665080210001002e0058001002a0086363809a802b002ca1d800101c20f8400a803500a6197c13080870c4603148bd814d0942485a00ad43b00020ed49d58053058e05ec0a5844e8017000400580130d8e2682005c0b700161db400a8b9f004214140118d188043000460d80a316522e7cb51809d068a149c449888f112206fc43b887d0f9a0464647937319e2008470c96bd01f2595c2158d19274e116a010c001015e02d40518b2907f6008468b8161082224c40cf84b705c10086a4986011a3e0d4c665401580020d1400592e3106e22543b6802107e610b476d9627185e30dc00a843913961bb44e084bc80430084011c43902361254224402180020d140058021085a3bbc0118e192c662c8c7154023801600041a292e3106621dc06983fb0046283402984a125ba4d22011c00101462ec419884e30c021bbc369817f171a30e41d6402180020d1404e8971193e10b40008eef00371a0c029400b813a00041a280a31676346c9f2821326f630c45da80c3106e20bc3e7881f0016356498581891aca06f408c8ca12cae386419086832866111c21d8f17074e238c17796de80171154070847710c6222461893e5176a346c0518b3b042613949ca8c712726340ca3a833c8003028c024800b0042008c000801b046e08d401282392dea07140328f6906760c443a0874903ea5b84b8c896080030084024800101460b2c070802707a609743ee80d300520b1c01c88f918221704a1a8263019900e6010804907de0972014c049059600840518001004e0f4c069825d11e20084024802704ba30441638049059600840518001004e0f4c12e85b700e6034c2a293e50046002c089802918c60b8c1768b55126207d4044402980920b2c01080a30002009c1e9825d0b6e01cc05a80d300462e3c03282e501e2041418840278042009c3a880291c3226fc014804703d600e401387510642111c70c8023014a034c05a82c700162e3ca5885b7015a0b52014c0210092000401483ef007201240008021005203bc01386a90046002c07894b504ce01941204039a75600e4023c0270ea21d243a08023058e002c9f283211c025c647364039858e0084024800101c204b402385c1089a00e470084be808f0004024802107de00a201cc00100920084014812d004e1aa401182c7001652d422682e71c020bfc463402981460b2c58740279cd2008c16380210016012400080a305963d8c19f82dd05fe0b6c4988027043e318c229844f1c0200a43d68ba3088604b449d88c707e259d2014c0231cd20cfc00582ff0042) (q (ReplayFast.packedGroup 6 0x186c83f8f8d20563d742e585c911e6413a0dec17f16f9061e7d882991f1905d60488bc88233024421080e722750346068834d04265bf441b87cf106621dc30d81751a9e05c49f68baf0736027c0c381e5037a0464161868317e6130425496611a89061e0ba8d4f0c3605c49f68baf07361ddc1a68213030e2fcc31184530892023c35e86551b89061e30d876f04265bf441887fb106e1f3c9f6821f1036027c4678269284e07acbcb96cb19fe03260c387a7019105d61a682132dfa20cc43b88370c36075c0b88175043e21c46a384c11a8a0544a3880c908f6521467f41758c3605d40b841d7873a0d3403b4175a7da353c1ce85e3069a084cb7e883310ee1f143b781a7098235140a8915d28e25b340ba80e905624e0a060c0c1053e0d1c000417d871a05f44d24093812609ca0bec221284e394c0eb4049859626547e8843500924a9c0be404980923e944ca8fd11fba3f6c31182410b923f542238e0b0f2109060248fa5132a3f447ee8fdb0c4615542f388bb0fd225240bec4a11fbd01267d282bf1fbe4a9c7ee8049055a3e12024c9951fa20afc7ef92a71fba157402482c70482096421a81a70076221416640499fb226547e88fdd1f7e3e94a17856105a23e140248435088e3f540be82bf1fbe12749538b691fad05f6a178fa51fba3efc2e58fdb0c4622d2024d42f1f4a3f747df85cb0076012415f817d1fb501267d2803b1fba15847df8fdf254e0122168cfa51fba3efc2e582d1057e3f7c953939e85a33e947ee8fbf0b963f6c3119102859b12547eb42c7859a3f7c4ca8fd11fba0b1c7ea8fd9006a3e941e38297086a163424e8fd6859b26542508fd0858f0b1c21a82cb932a128c7e842c7806a04644ca8fd11fba111c7c281db102d07c630b80dd04a6511c948888b03020f140f885b7179d07c608682e903e104ee09d84cf191d04ee6498c8f027611bc2398c9101ea3252162c089174e11bc2398b9f174203d45d442c3993611c4096404b807a012a160c61b0ba50aae1a684f4807b00f41554137826e16420dac21703690afe1328a00857b0e7c1e042b387760dba158c5652c710abe0289520855b158495f832f273d092e318908e833f2e4419682c480b7067c6fc805b04950aa623980ec8523368c6928d9c851305b41a681c8843b214c077419b8202449a0c9c3490a9503d626b8091271608741448449043a0a241648e010852118477f81a70b62182c51181770b72007c30d82a901720e1c07a8193039e513c1cb80350646021c0cd8fc5265609841af83171d1a45cc62c90ec8337186c1488643299e0cdc0b982611759064e0cd8192851305dc21092db1e5a111c332421d87de182c51197d3043a0ab42d885b90c3610a42298bc325ba0aa47218ad90d6255f41da8b7d23a20a441448087175a09843218336855b4f44595421d843a0b241f784290c16288c22992dd0552362c1da872c843b182c511938b1c86087421482a9076a2df494642a9889205dc1fa82a90386390496584a8855319c434281c31c9d05de1f781338446114a055cc59226901ee40c83290f8a053c109876b11b61a3c1de817502ee02ac35d897d01f6013c01785790aae18d40378799101e17d444d8ebd0dca1cf202dc21700b500fe2e6803f02650006000807a853f000447641bb800206ea0eec00103b9068e00081a2850700043dc42818002216a13fc0012f3109ee00084de84ef00041f441678002059a0ccc00103310676000819c8017002c13b427380022e0a12ac00104a909b6005898084d700042cf425f800213e212ec0011789096600086188497000432842498002307a07ec00101f909060008da881bf000406f423b8002315a11cc00117c508de005895e846b00045ef423180161ba2117c001170908b600083fc8457002c27840838002020a114c00b1e79089e00586a0844b0004776422380020b4210fc001262908760009694843700044f6412b801604aa10cc0011481083e0008982841b00046eb420780022202102c0010b9d080e00085a683f300045524131801604c20fbc001153107c600592a283cf00043c441df8002537a0eac0011485074e000934c8393000430841458016051200cc001003107160008a028387002c8ff41c180024e3a0dfc00b269106e60008aba836700043e941b180021a920d7c00b1241069600089ae834300044ff419f800253320c7c0010eb506160008a5e8307002c1ed418180025eb20bdc0012ba905e60008e9e82e30004a4d416f800231720b6c001288905a6000932e82c3002c509415b800217c20abc00b13c5055600589d08177000405d414d80020b320a5c001045105260008a3a828f000448a41418002244209ec001150504ee0008a72825b000453a4125800229e208fc00114f9046e0008a2a8227000452a4111800228a2087c001145d043600585508207000453640ff80022ad207cc001157103de0008a3481e7000451f40f180022b1a077c001152d03b60008ab281c3000451940db80022a1a06bc00114b9034e0008aaa81a3000455340cd80022ab2061c001157d02de0008ac0816b000456240b380022a82057c00114fd02b60008a8a814b000455e40a380022ac2050c0011471026e0008a8e811b0004567408980022912040c001149d01ce0008a2680db0004528405b8002293202cc001148d) (ReplayFast.packedGroup 6 0x4a4410782ad17e61284269849504ce08941358289083501761f78447029a4a44250805d04fd05f615683ef0942111c0be84a309a2099415882da82fb111c0dc817c85bf0b7c733417d89460ab45f983ef0942125401b817d010e188c20c417d82fa083a16fc0870e221c4c92742dda6d621d40a6826112e90b6e18a827e855b0fbc223817103734a440a641af831a099465b418d8a9e088c0d7814d28860a941f784290ace165c2df8263055a01240c684cf0986080c0dc825d03ee05b42f18a6b0d7a1a343869333043d06368b791f7031a47ea156c3ef085216fc0a69443099e08420d7c3ef012f0534a2184290b2e16dc2df85ad02c20b6c108843502c20b6c10186fd03ee05b4156876b0d7a20cc46a86bf0d16112404784c30952025c0d785db00fe381a16dc7770e450b5617c94b2801f5044a06800e8057157401542a9ac0253f2144c0670bc600da108c28903ed046e585811b08e6075a076c2a50299019e0338b410552134c6b2406780ce05ac1548d6509a24112033c06701da08441548d65006e34843b78ca5104d019e69080ed00ce00dc3b7898f106621dc46a82d51ad60b6c6ab890f055651c4bd8863308e2213a16dc2a90982359216bc34f27950b5615484d11ac90aa6154803685a300cc06a41dd83ba2ed2166c623006d0b2e2f48ff281833ec43118fb28007000c060429180060a4210ec00304390a26001828883e3000c0f8429f80060a7a0eec00303b90a06001828084ff000c13f427b800609ea164c0030bfd059e0018166833b000c0ce42c7800626e2135c00304d5097e001825e8587000c1b3425d8006097215fc0030ad90ac6001852e850f000c143423b800608ea11cc003047108d60018234845b000c11642258006089210dc003043508660018218841f000c10742078006081a102c003040907de00181f683bf000c0ef41d5800607520e9c00303a5072600181c8855b000c6354277800635020dcc003037106ce00181b28363000c0d84275800625720c2c00303090606001818082f3000c0bc4171800605c20b6c00302d90536001814c84e7000c3bf41498006052212cc0031a4d09260018d7e8483000c6bc422f80062d1210fc0031b1107ce0018bd683cb000c5ab41e1800635c205bc003016d02d600180b48167000c05940af800602ba040c0030101075e0018b0c839f000c65a41cb800634fa0dec003197506960018d388347000c56e41a1800634d2029c00300a506660018b508323000c50e418f800628620b1c0031b3904a60018b308233000c69740f580062f2a05fc00316bd02c60018d8e814f000c6c2409387460d84a6e40918d060c4a045c22125ad01d600183ef0501017eacb80a6807b00f40944055871a06f2015c1b70e1a247a009c1652049000e0018091005603d424680b103c1000e0c8805f00060984015808b0c36004c06280551cc622bc45888450fd2540c899892f0335015604580c50c3645ec87680312a061f9c3f0884524fa4c1c2ce9173084226a2009c02b00260c1c720401380aa02fc02f809100060984015888705920d7c49b83170026024c0b140138116186c06283231d1a43b403a917d09423c1c8b98d8b002501d6876894903e6063a02fc02b09aa04640158e410122221c01580f5017e01d40cc838d0b620b241f784a503420bf45be805f1e0e362c0ed41a1871a51fc1c285db089106661cb85250d0e0d3c23781a10331063e876917527ae10848b9409381ea0ebc1da81cf06be063c65b809316cd06469c5802a831f255c65b416380aa024413080bf005603d44438e7106be16bc71b816307de25042798428817f135c01540758056221c058809108520fec07a84d509ae130c03a818f1592068c1a280bf2d86195425a418f9a764f8c013400380560fbc0014119899e00aa001c02b099e000a02ac4d50055000e015811900063ecc048842901ea022c30d8e6509923eea001c1190056024421480f50592022c9eb8003045e015413784c91f41015632785cd034a054a001c0911dfe00ac07a88870592022c30d8fa30b96063c02a80351cbe09dc12485eb2b160e4c459800304e9063e42c8cf70fad0156214805504460ed41d9803f04de3e84130886f2969015621481cb03a2073c01f8055031e267c4f38d968233186c7fa8fa902324edc7e14119851a0462045c091005632dc015808b01ea01d20bad3d7246d04662e588b48117022c058c3ef0055022e048808b03ae455a045c08b02ea316408c8937011605d40488a490122186cac58a0f0b862814883408b82ea024408c88870c36075c13082c91f6200cc0f28191075e0ed48a880b1260e20f4945821f1b16022c2e5935b22b2125c8a694851e9e451c22280f50055087e30d85c30c0e1bdc10f935b22b107960ba811903ae02447d880330592186c0438e591b16170c8a887131c4106461c68937060e0be4847819122b1075e9eb81758232221c0489237227605d414b828d010e46dc16492c3126e1b8ca5f8ff31b1643441b0837123aa03ec0f29239060e087a0bac119012244ec77f817511761fa4a39893721a105d604892371dfe186c93192bd236e2a549184119889a024413082c91dfe38040ba81d7048200ac62c84291f62046487a42418122186c91b91b7262e44ea0ebc2c903ad087e3648f0683cb530c81741d78122)))) (q (q (ReplayFast.packedGroup 6 0x3ba489e4063888e2294bac88a5088e188c031828d1dd23f0a031c4471f5200dc0b9804d89ae011a006c0450082111c1318eff000600fc45283ed107e49f442f800d022a013412584470c464c4401b8f530986135c37e94b5008e115421c834d04ee11d2026c0030082211c3f4844704c63bfc01f824321210036020844704c63bfc001803f07da211c3df8045013a4f5c03191571f66454c74081730d6657a436d82a301d60394006804d100204840d581e880c7010422382631dfe0114031844727ae000c01f83ed108e1efc7d88173235a1b6a031c041088e098c02293d71dfe000c01f83ed107e217c93e8623262200dc7a984c309ae1bf4a5a804708aa10e40b9834d08ea09dc7d740458082111c1318261000600fc4528e0716d60f9c41f927d20a2011472a90fd2246078c2e58e0526223d4c71785730aea1d7c3818614808b22941308041088e4f5c70340418006229405f8cf7052601041318bc9008a242c229859300c6108464c4045886215dc3ce87a30f361e9445887e11c0a49e4884902d08fa0a2a020c8a5000602fc1a288c70042011c08b8cf70526098c5e489890c4640b406393d705a622e44b49078800722940208003087a088c05f8345051e053410c815b057604c402281050212041c0a5812b1dbd0116001843d04460534a218c23008a114a020c223099e229405f8041275a132c11284cd19bd010607e8003843222940bb8003011e010409880ba8007089405f8159000609ec0b340bf84c237d2050c43902e1027e66d847301b501d618a802280e711cc01040478142011c0f2807303320b0c04f81a3050201d422480b9017e140c21681288143011c14081c9068a05340f884d504e9027e0f28021013e25c40944073808e07940a6802108de4e541174047899e00da010c11b01e6003c0508047021e03dc03980e1004206240888ea7013a01d4229411b8292011c07b80e1004201cc15e8eac821f038401080f700e6141428380a1001e03ca070c0e103924f4414040f78046052431680f302361b5c36e86df0042043c9f483a501ee11b40a1887f0141046e02381110c5a03cc0a6814901c20284101846d0b3603dc28193950041044e35795ce81c3133c0704103926e074418740af842e0f4441988d510ee1f140a893b52f620aaca38945900a201a42cc84030f6e4ac2011c0af099e008c01b40af8226053409d8023015e040c0e981b32f4a073c3e082008227008c0eb84d703a5040e0de8023804626ac26a8023135613440e9402382be04b426781d30986057c0e981b327a2008c1f7811f02061124089850501720752089c1d302061bf40af81250d1a06cc9e88023023e1d9c08986230236224c46a86b70caa1cac1c693330275046e0e9935902c20752089c68d03a60fbc0d984552466135c08d900502a20854019852707ce224c41e884310ee235442488bf29260d8caa9894b0d6d040e0af81250d1a074c0d993d10046047c09e82830dba05ec089817d0be617ec00f810328864a441fd842b087a12bc23f819f03aa09c48af419f834e04c433590dc82fb074c0d993d1050604f4011811f1eca135c28982150235044e0af8113027905ee0af813d02f6044e2f1811282f7074c0d993d102be0a0c1f7923282bf057c0e984c3027611cc0af8cb303a606cc0a6944307f60aac26b811a82c302e49f9415f82c2133c0af4161899e5e5a0afceb3193e04ec007806702be2dfc98588e512d5057e40284cf1356134c3b783b9001e2c1413f80e300ce5acc7598833105e327c46a86dd02c21884450868d02bd05864d597b102bf130464e40c7a0ea418c8168f8f055e406200cc75721ed003e3bb800f17e6509c0f681ef0032114c06384c1099e2fcc2298449011e0064a1381eb0eee125c38f86c502be1e3420b843b037d057e3bb801917e61124a1381eb092e1b14336867f02be4fb400782372b563b7a063c0c70e45006626084cf17e61ddc2248453054e1ca4a06808f12360534a2193ad0301003e5f9844908a6509c0f7800f00320584337868104710586750820680332fcc22484530eee4fb41118019001e1a0c0b0400f8eee4c6c1d3800e82c33a8499a8723062208d49a24157838611220aad143226e34ac81341378cc2021a06fd207227902e606f97c70171037e06f80cf094a02e41d586810cde270c11c830c81734fb405c81b2819f06ec98d40b9829a185c143842108a602560a697a5088e02e42db9715026e037c04a87c70e3e4c6c10280ce826f111c2b740b9829a185c143840902c2025421280b8812b023c0a68617050e1024bd2801f0cea037c3e3931b040a22a40aa80cf0e42025458b40cf8cea4fb40678137175a23820aac3ab04520c3205cd7c7029a03744fe81ed0c2e0a1c2048161017205540cf81f082ab07b40fa80dd0c2e23144cd8bcf282902e60a68617050e1024136874101ba27f40b0808f003e02e40ab8155091608aa0adc4ef029903f6a21814c80bb091414b91c680771c3401d850d0a6a322a021c17d07de111c0a69291041e0ab45f9804302f60e34250809d00ba0d140dc80fd26d6134c39f874302b609a401b829f0512059c9c0937a82b709840a688ad040e07f40ad889d075d056e24a8bd081fb09840a6817b02b635cc3a580fc83731b44402835b0fa9017611182ad09a201741f78447029a) (q (ReplayFast.packedGroup 6 0x1bc43b88d50f321e7ca3897b110d222fc3dd86330aae32b48d597392562117467c400b809a016c0a68001054a0d1400f800b00520f243b784d5098620cc01180f101861f1446a834f02a2457477897b1015a0474ad88134803f05ac0d284d50986058c10f915d121e1a34011854d069e155caf382c8801701340a68001054a002c26a84c300460d3c0fb84711af635bc67182ab0cf204d2005c14d00064bec94880990bb64c6c0058023029a037430b800325f60994000834f07ea4e541158d33003e19c41718871028a0654a318d3c8017053400192fb00024a4498d8269068a01340b5805b00d60f2441880230ff60a7415093d709860d6c1328345029a0004a2183ef026e0fec1d3800a809b016c035814d0002022c1a2807309ae0534000804d00da000c04092fb04d20a8459797a509aa2d2c5ac868d0c46577a039c14d00020134039814d09ae0002045c14d0002013403d808109ae01ca040c4d7004211c45a1407b829a000400192fb09062f3a036c7ff106a4e34036847309ae2cba036c4d700410096040808900da0fac012406b813a05349c5800080d34f5c7d9405584de3e82023d3d721ed011631195e6803b000410881f103bd002e0058b5b1a7a36341558da08017178c0238191043e058c0c781ad0349001e0f0825904821f041244001800a1ab4003801d008a00dc31180050d5a001c00e800b053e003c034806700aa001401b876700060ee41ce8139106620c441c88d50ff6232c0ae809f0e7a49d4011870109a6059c057834b231611c41a7814700f60002034c621006d01562cb8045853e00dc0028171001e0a24033839d00d5007606e800325f600dc948944303020074077821d001e019c7598d1910e22e7c11085370bda028c045401d800a1ab4003801d0b2e019413285ed008a0e3403a80551145011600280370ece000c1e5806b10660a2446a800f019e36f402d8689068201a200ec0050d5a001c01b876701160e341e58831119600742908473085a02840698505289207740678066803b00745e7400b8b2e000c022817125f6185c06e808b071a087494881810016559c1bc837706aa266a057c037000a059c0688d14813f1cd4089406b8ece0f2c41988d50e7236f2005c0050d5a001c01b8767079620cc46a8003013e0d64022859700d636f40b886890d1a06049de8cd725a6002a04fc0050d5a001c01b8767079620e4419800309c6080c16b80690b2e011400e84730502051c0a080ae80d300dc51e809e803b008c00286ad000e00dc3b3808b071a0a941348359069e007468d80cd04062cec66d83cb026a28f42a5814f0bee20cc4178557076201a4aaa8819103e1fc43f783290f7a22fc40880fb2e7656949d48126803b022c1a78359000a1ab400380370ece0e34134800f0512019c00e80bb05421ff43fc87ff11aa20d409c8b29199633c434796110c42296205dc09d17f900760078289071a0e9404180bb0982007205dc289006e001407781c516e211c49ca8d14803b001401b87670d5a0f2c419883110721fec0ae801d028e0084057c0db00f6083200ec005006e1d9c467847115ae02bc5d84007854a0074003408b81160114048c3590045022e045878f09720a9405d80d9018e024206cc08b26ee1caa063c067073a087205dc2a50046024400796d123950246048955524e21f7ca8192fd033502460018bab21d9022e02280bb017e09e4021804505720014356800306be022c271960f044e0244572810d081e05c2048c93706f60e0404882c68117011405f8937001e010c045828923965c7205fc0432636112205dc34f0045028e1d28022810b128c00640638942018a009c16500260a6c89e4055856e01540b44063894601d2030c1cb0bc6350a02ac1cd0fa201842914049830e402200bc19b20ce0a6490b400580aa00140078289006e018c00b838d09a2028c68f81b5057e11c44188d4d01c6012407487fb0dc2056a00bc06300ca0154002800f051201d404291ed002e008a042c14d000a003c033800323960e749af89771a3e56e409f812f01b2060a031c00304ce0156002800f0512000c132805520123eec7d9855b029a0a9493d405580aa028c002800f00ce0a2401b8d1f036a0e7415f8471106235343fd820504d203a4150405589a200160ce8063033a015412a814d054a0a240d38003008a019405d800d00ea008c1d280bf000a01248b784352422013c3d88949240a1f7c14294dc800b01540d3819d04aa0a240228065017602fc0a682a50006031c8069191000a013c5b2852b0109031e02a81a7033a095414480bb017e031c7ce93d70f623fd424a8ffe818f15940a682a5000640bc3ef9271018e42740b981fb2a41031e01b804f2e5e2d94126834708e6346a05fc0031f6643dc8919091009e05cc09140bb8286008a031c35b004501560ce800300c6099c1ad814d00aa0a9437f800302fe021c01a8289226645eca7387eb2aa9018e032826504620a2403191cb2452097c7774063871a00dc03387610512000c02d83b300c63bbc3a39153200a462c926804f0aca4a7423991c31ab1018e0509390802f134400b40458006099a020c4a10019000e0018041089d004e00990668083010c0018448801b0c4401140038082111c00188a5001a0114852908a808b0104223800d008a098c03192371fea) (ReplayFast.packedGroup 6 0x2c24aa4401798b20b0c00b897880a7188c8fb40178cfa3022009c013002d011e119809a805300a402383010045011e035802300be098c0298047099e001c0c2405380a6053202fc45304ce000c161856f0046089410d823b029a095c03984cf0852079c02f82e3127d01ce04e820f045a11a4935800f2bb62b5477e406f9fea01b63118ff280d70be401140699f120b2c7fa406189a6007a02fc1c32521014e0c081c725f5014631182c2809b00a403a4049884e0014211814d0002510c1074047803a083a022c0450e1a1c4c055827c808b4a34387915518b248d201cc2c318364f64a2c8aea803344f400c9156805b03a402f8e8a800b13443568005045900a62518132803f00741164015802a0002005c2c3189e11cc0e04009a8860612003c00309ae00549c580430446001c03e8267084a025a003c4d5002a001c1c694330045001e007801f009a007c0078007001607cc0048ba6802b135c014814d054a000c00a8045007240b48ab90f71f6600b4024403987de011400a95f90072011c0ba4039802a00e2023ceff029a0a94023955500a21fc46439070808f000c0234051829a0a94024c0e92b610116001814d054a00540218027008a011e9eb9182808b010c0018267126e00fc0a682a5002a009c77f8175005e00e69eb8ff4805f05341528052804f3bfc8ab90f7227a01447d94015800605341528027002a011401780431f5200e487740459dfe1284209402f804e0054017814d054a011401c8fa8808b009c00a802f029a0a9421080451f6240ac8a0804f1b2655fa022c04505523eaa017c00321de3e8487a901d0842155401690f101d2543a00ac02700060a6400a802f206e3e0481e8421094200c481c904129fa127c458402f829a009c14c8561002a0a940178f89008a35f2017c0150ac20a640a682a5084200bc0249073006257fa017c6232bce398cb008f8a802b0a342b08015004e000c133814d054a010c49b803f005e011c8db80451f85011e0a682d5008624dc01f82a50046090c18387df24e2203c05f8361187e55547cc8fcb2b4a3fda017c0430ac2000c50382d522ce008c12183070fca461445f863524a245fa00ac027002a000c0cd8299005e40d40219172805f005401a8087018a05341528044804f00540a682a50006009c9eb802f010e032c876402fa7ae009cb84800304ce0534152802f009e032c02382b70572016c1da83af24b2065c4cd83171c725f3a02dc307060a0be48ac908f00964442023c14d054a009c26b800304ce4f5c01780cb009e5c245e48937211e23ac41e9271049a0c5ca0e91590096444417c8250805f000c01789372106008c18382f921f2012c874402f800601ac80e4027a7ae000c1338fa11f62009c327826e804f000c7d083e3126e00fc1374015829a0a94001802f004e010c00a80bd00d20a5c7d08fb101823ac200ac02f004e010c77f814d054a000c00a8047227a460c91b803100a7542caaa4047802a00bc01380431dfe0534152804727ae455c028cc892aa9011e0018046802b00bc01380430006099c1a28297002a43d472390ef0c4600cc9838ddd133e20fc387870b0e0a15d42b9927d1142234c9884015852e00bc01380431dfe0534152804f00725a6436d8033052e00bc01384d7035e0fec0218eff0006099c1a2838d029a0a9413793071cb239e441e884102a649c445b908f049a093c29885330afe15f402885e70c4a11cc238801504f2014cbd2805b1a7a34c416e84db10e6096a02dc345131e008c03f883306b65e2c43b8d9080a7133c12e4015829a00544ac4051868a0e74387870b0e0a008c35c835b00c100e677f913b01be579a013c14d054a0e340138003195612e43c3955524e2229c3f887a110a22624af38719205a57e46468dcf0026108483a402f89ae00a6212842704ca06342294027871a05341528003013a0a5414d84b921ee00b402780e91d1656c43cc87a30f0e49c44238427084a55fc0aa402584160824010401f82c20076000814c8013002401183a728650026004801d26f620dc3e7876f02d6080c0a68001002a01dc6858161036201ac064881a802b000cbd54007801211cc0a680010986001c0e58119029a00041f781f70ed205ac101814d0002000c97d848325224e540d086931126149c76d82c5017209da003c009029a00040018015003a4b8c2168833106e11bc1f78877112a001c97d80dd2522510c2ed888b07f64e542298223003e05446f184b1052211ec0df84a8803f029c282863f01ea02e4058401d82d6006e1a2801d029900260a68001001202d4059877109aa014cbd1834d106621dc46a84c300a602dca4997b107de521a004c009029a007c00040098046053400084d5003600240a68001098600a40138024805305e41f5816c804f0534000800325f6120c948931b2b720fbca21960f02ad006e0a6800109aa009c00d8039001202243b6816b0406000c0fb83ef25f6120c2299291272a1a4c04a81f92ccd006e0a6801589860002004c009029a0004014806b12e211b4011835b002a130c07f9395014900561f580f927a2006a004c76d029a000426a84c3004e00e40fb9443272a0fec004801480530534000846d00f6135426180f907d605e200fc16b040600a43b784d5098603c4061834d02a23294155890f26f651640288833005e))) (q (ReplayFast.packedGroup 6 0x300461a82132dfa52746254011800a062a006c011001a1c34009400980120532001c00303c5004e001911e8023000c891400d80064492000c023002e0c2417e800d06b600540d3800103b6010c77f80110026008c18482fd00a200ca00bc00300460d6c00a834f001a069c13080010032455c7d990f722b644cc8a9804f002e44f4021802d20590066011835b002a00340008019028600fc023803100910066011835b002a003402196d0802f000c5c38711294218d431988472226453c4158092801b008c1ad801504c200041d2800d0302083a00ac00100460d14048834f002a017c0018017008600540118091069e0984000838d05f200a40a682c3186e0a9401c8c01186a306c01380df018200bc0c940178046005c183801501220d3c000834500bd005e001801504c2104c00c8025006e005c31180348033000c00a802301220d3c1a28019020200ac8ab902d1f6603a401b802100b203bc06d86270b7900ae00180190202005401540198006005401182f9060a00648168fb3212203a402c81b722a500667be82cd003100ce001803d227500be001870d0096443a015c72b00ce000c38791e28033000c815908f22b244440159150802b000c04880010046003401d80431dfe005417e8309003200bc0099132805f00fc0008031007900660018043008100560018043010609840008023008e00548ab91331f66456c017800321ee013c019915b22663bfc011831321220b3c9598847003254ec2b187bf0f4603940d48a5b00e1005600180230002098402180471dfe013417d83e51086210402288bf116e2bfc00a810b22b101360018001007e012402a80010c460b42024c003211e456416f85ef00fd011e001804181be0b0a017c2fb005e444a01ec003211e021c888846522a100ee130800107de3bfc42c8025002e00c401ac00320563ec407390f4804b000c8168fb3004a43da017cdfd22a50056001910b226a1444897400d800609840008023002a010c0a682c3054a009c0608623001900560118307060a0be4130800107de00bc001902d1f663a0400a402f860a3df400b802f0063188c06a402f8006016c7d8402581ce44f200bc0031f5243bc89d80a920490056848915b222600f489e4013800644f4889909108ca454a008c00303360c8c399910a801b000c8ab805b2275000e001801300224f5c7fa856127ae000c003800d047e01943f08ff324fa188c94c88b480230034009806500064f5c0378036801b005c00880150446003200bc0170092114a00bc01300064f5c03440138942004400a80848007000c11184530946000e9eb8011002a003403e8003002e004c8eb90d30f9647da00bd3d70026004400a800d00ca00c403e8003047a1f8493e87e70f7a014c0ec91d521a205cca924013802200540204011a7ae00440098ff5006209941308eff246e00bc8c14013a7ae009449b80110026008c0128305006a0c247fb947d00ba09940364013a7ae008c0128309002a004c08180110892023c0b7401384ca008c01283050022004c01897230fc249f41848053002e41ba012d3d7004a008c008803b04ca0c1c7f98623002200d405e82c28077005400880251f9600fcb9187e5117e3fdc31a92511fe100969eb826500220004012826100a246040278011002a475407d8261230200fcb9187df101e15840a682c3054a310429982d906c2060410784cf03cd0096008826521a200fcb9187df24e209840269098802f1cac0188023047a1f8c45b834f06b60d1416f852d273e17142e380e90c4a011c04640118046004400a88e68023010c0088023060e012418280171f3640247c6900b06d2400a00bc02300220c1c02483051efa2b443f387bd002a005c7c78f9d1f9a03eca5e9004802f000402840118092000400b801100460c1c1828f7d15a21f9c3d087df101e49c41ab802521c241fc92780e91a1e56943fa91c106c24c6c91f4025804a03a415a8e8a804b0984026903e8023005c000803b00460c1c02483051efa2b443f387a906ae0e341ac85e901d2343c963955d0022008403c802514361f9445f87df101e18d475e8e7f029e18f4159403b804600041838049060a3df456887e124fa01240299017210200ec83d40538c46381429888b4802f008c000830700920c147be8ad10fbe49c41308015002e47748b4804d81da555200bc26100460c1c02483051efa2b443f0927d0fce1ea400b8049002a17a407490af24ca476200bc049002a41540ff9030802b008c00b804d00a605341a7835906b60d14a19801507de017a029c01700c6013600b804905f2099c0a68225009a133c17c80170092099c0018247059e134c029404d802e01241338003009a1084004404d8092099c001822c8053003c11640178052005c032826500990006000814c802f008c0a680170003001c0004017829a00a400b834506b20d3c1ad82fb00be133c261806b0572015ca19827313e62c5c214406b840a061202fc2c30582035c6008c1b186a2bac20f8ed9131d005e00b802280a70b0c06b8c0118362bac9ec898f293a0c9200bc14d0052005c18195c104ce000c62c825300be47d402982c28073300401c814f15d5017e9ec84d50fb9005e0a682670006094c0148075002e135c269822c802f19541338003002e2bac574802109aa130c20f87dd15ea) (q (ReplayFast.packedGroup 1 0x1400380050006109400440038586000c006801b0016003626a8005803e003c002801d002230dc00980650019004e00e82c304ce091c1128c1b15d6) (ReplayFast.packedGroup 0 0x109ae0184000c00304ca0002001c005099e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36374 : (runProg 6 (evenMask 217) (s36374,get4 s36374 0) p36374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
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
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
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
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h40 h68 h82 h84 h86 h88 h96 h102 h104 h106 h108 h110 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36374 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3533,(R Z6873 u68 68),(R u1 Z3 1)⟩,⟨(R u79 Z753 79),Z4630,Z7666,(R u79 Z753 79)⟩,⟨(R Z1786 u36 36),(R (R Z5342 u36 36) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2824 63),Z6062,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3737,Z7035,(R u1 Z207 1)⟩,⟨(R Z1071 u86 86),(R Z4824 u26 26),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2104 u42 42),(R Z5517 u26 26),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3009,(R (R Z6225 u82 82) u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z423 1),Z3974,(R Z7192 u82 82),(R u1 Z423 1)⟩,⟨Z1321,(R Z4966 u26 26),Z1321,Z1321⟩,⟨Z2347,(R Z5667 u36 36),Z2347,Z2347⟩,⟨Z3183,Z6522,Z3183,Z3183⟩⟩,⟨⟨(R u108 Z610 108),(R Z4300 u86 86),Z7359,(R u108 Z610 108)⟩,⟨Z1493,(R Z5110 u26 26),Z1493,Z1493⟩,⟨(R u49 Z2610 49),Z5836,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3317,(R Z6715 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,(R Z6905 u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z788 79),Z4718,Z7709,(R u79 Z788 79)⟩,⟨(R u108 Z1846 108),(R (R Z5368 u86 86) u96 96),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u40 Z2865 40),Z6106,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z264,Z3771,Z7070,Z264⟩,⟨(R Z1100 u24 24),(R Z4856 u96 96),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z5547 u26 26) u36 36),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3056 127),Z6260,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4042,(R Z7235 u82 82),(R Z481 u42 42)⟩,⟨Z1356,Z4989,Z1356,Z1356⟩,⟨Z2454,(R (R Z5716 u36 36) u96 96),Z2454,Z2454⟩,⟨Z3216,(R Z6563 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4382 u26 26) u36 36),Z7431,(R u79 Z659 79)⟩,⟨Z1520,(R Z5140 u96 96),Z1520,Z1520⟩,⟨(R (R Z2672 u20 20) u36 36),Z5871,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3357,(R (R Z6748 u68 68) u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,Z6931,(R u65 Z66 65)⟩,⟨(R Z887 u20 20),(R Z4752 u86 86),(R Z7817 u118 118),(R Z887 u20 20)⟩,⟨(R u102 Z1906 102),(R Z5404 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2940 113),Z6166,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3826,Z7117,(R u15 Z309 15)⟩,⟨Z1167,Z4891,Z1167,Z1167⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5584 u26 26),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R Z3097 u44 44),Z6314,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4126 u86 86),(R Z7262 u82 82),(R u106 Z503 106)⟩,⟨Z1392,(R Z5020 u36 36),Z1392,Z1392⟩,⟨(R u113 Z2529 113),(R Z5751 u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3249 127),Z6618,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z694,Z4466,(R Z7486 u118 118),Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5168,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2694,(R Z5970 u68 68),Z2694,Z2694⟩,⟨Z3432,(R Z6782 u68 68),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,Z6979,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4793 u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2016,(R Z5433 u36 36),Z2016,Z2016⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6194 u82 82),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z353,Z3873,(R Z7170 u118 118),Z353⟩,⟨Z1267,Z4920,Z1267,Z1267⟩,⟨(R u108 Z2288 108),(R Z5616 u36 36),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u63 Z3136 63),(R Z6444 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4255 u86 86),Z7296,(R u79 Z551 79)⟩,⟨Z1447,(R (R Z5074 u26 26) u86 86),Z1447,Z1447⟩,⟨(R u49 Z2548 49),(R Z5783 u36 36),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3266 63),(R Z6690 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4538 u96 96),Z7633,(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5313 u26 26) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2766,(R (R Z6022 u68 68) u118 118),Z2766,Z2766⟩,⟨Z3489,(R Z6829 u68 68),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3540,(R (R Z6881 u68 68) u118 118),(R u1 Z7 1)⟩,⟨(R u15 Z759 15),Z4646,(R Z7682 u110 110),(R u15 Z759 15)⟩,⟨Z1797,(R Z5350 u86 86),Z1797,Z1797⟩,⟨(R u127 Z2837 127),Z6070,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3746,(R Z7042 u82 82),(R u65 Z221 65)⟩,⟨Z1081,Z4833,Z1081,Z1081⟩,⟨(R u106 Z2110 106),(R (R Z5522 u26 26) u36 36),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3018,(R Z6230 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),(R Z3994 u26 26),(R (R Z7200 u82 82) u118 118),(R u65 Z440 65)⟩,⟨Z1330,(R Z4974 u26 26),Z1330,Z1330⟩,⟨Z2364,(R Z5671 u36 36),Z2364,Z2364⟩,⟨Z3191,Z6536,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z622 15),(R Z4310 u86 86),(R Z7392 u110 110),(R u15 Z622 15)⟩,⟨Z1497,(R Z5114 u26 26),Z1497,Z1497⟩,⟨(R u113 Z2624 113),Z5857,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3321,(R Z6721 u68 68),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R (R Z6913 u82 82) u110 110),(R u65 Z34 65)⟩,⟨(R Z810 u96 96),(R Z4735 u86 86),(R (R Z7728 u110 110) u118 118),(R Z810 u96 96)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z5372 u86 86) u96 96),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R Z2881 u24 24),Z6122,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z272 u38 38),Z3794,Z7079,(R Z272 u38 38)⟩,⟨Z1142,(R Z4862 u36 36),Z1142,Z1142⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5560 u26 26),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3063 127),(R Z6278 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4059 u86 86),(R Z7239 u82 82),(R (R Z485 u26 26) u42 42)⟩,⟨Z1364,(R (R Z5002 u36 36) u96 96),Z1364,Z1364⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z5730 u96 96),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R (R Z3227 u110 110) u118 118),Z6568,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨Z677,(R Z4410 u26 26),Z7436,Z677⟩,⟨Z1536,(R Z5145 u96 96),Z1536,Z1536⟩,⟨(R u84 Z2680 84),Z5890,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3378,(R (R Z6754 u68 68) u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z6936,Z88⟩,⟨Z934,Z4760,(R (R Z7849 u110 110) u118 118),Z934⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z5409 u86 86),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u113 Z2952 113),(R Z6170 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3845,Z7125,(R u15 Z318 15)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4900,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u108 Z2273 108),Z5596,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3110,Z6339,Z3110,Z3110⟩⟩,⟨⟨Z512,Z4142,(R (R Z7270 u82 82) u118 118),Z512⟩,⟨Z1401,Z5035,Z1401,Z1401⟩,⟨(R u113 Z2534 113),(R Z5764 u36 36),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3253 127),(R Z6624 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z702,Z4482,(R Z7576 u118 118),Z702⟩,⟨(R Z1627 u24 24),Z5179,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2706 49),(R Z5984 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3439,(R Z6807 u68 68),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z152,Z3697,(R Z6988 u110 110),Z152⟩,⟨Z1023,(R Z4797 u86 86),Z1023,Z1023⟩,⟨(R Z2028 u104 104),(R Z5460 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z2994 106),(R Z6200 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u40 Z366 40),Z3879,(R Z7175 u82 82),(R u40 Z366 40)⟩,⟨Z1274,(R (R Z4941 u86 86) u96 96),Z1274,Z1274⟩,⟨Z2301,Z5647,Z2301,Z2301⟩,⟨(R u127 Z3151 127),Z6460,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z562,(R Z4263 u86 86),(R Z7330 u118 118),Z562⟩,⟨Z1468,(R (R Z5078 u36 36) u86 86),Z1468,Z1468⟩,⟨(R u113 Z2569 113),(R Z5787 u36 36),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3270 63),(R (R Z6696 u110 110) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4558 u36 36),(R Z7639 u110 110),(R u15 Z741 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5317 u36 36) u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2775,(R Z6028 u68 68),Z2775,Z2775⟩,⟨Z3496,(R Z6836 u68 68),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3559,Z6886,(R u1 Z12 1)⟩,⟨(R u15 Z763 15),Z4694,(R Z7687 u118 118),(R u15 Z763 15)⟩,⟨Z1809,(R Z5355 u86 86),Z1809,Z1809⟩,⟨(R u127 Z2847 127),Z6092,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R (R Z7051 u82 82) u118 118),(R u65 Z232 65)⟩,⟨Z1085,(R Z4838 u96 96),Z1085,Z1085⟩,⟨(R u106 Z2116 106),(R (R Z5534 u26 26) u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3030 63),Z6236,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4009 u36 36),(R Z7224 u82 82),(R u65 Z449 65)⟩,⟨(R Z1338 u82 82),(R Z4978 u26 26),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5701,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3196,Z6548,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z634 15),(R Z4330 u36 36),(R Z7397 u118 118),(R u15 Z634 15)⟩,⟨Z1503,Z5125,Z1503,Z1503⟩,⟨(R u113 Z2635 113),Z5862,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3325,(R (R Z6731 u68 68) u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,Z6919,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4740 u96 96),Z7745,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1893 u38 38),(R (R Z5378 u36 36) u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2912,Z6136,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z282 102),Z3800,Z7107,(R u102 Z282 102)⟩,⟨(R Z1153 u24 24),(R Z4866 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2211 u44 44),(R Z5565 u26 26),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3080,Z6290,Z3080,Z3080⟩⟩,⟨⟨(R u106 Z492 106),Z4074,(R Z7245 u82 82),(R u106 Z492 106)⟩,⟨Z1371,(R Z5009 u96 96),Z1371,Z1371⟩,⟨(R u49 Z2514 49),(R Z5742 u96 96),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3233 63),(R Z6588 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z684,Z4422,(R Z7442 u118 118),Z684⟩,⟨(R Z1549 u96 96),(R Z5151 u36 36),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2685,(R Z5954 u68 68),Z2685,Z2685⟩,⟨Z3395,(R (R Z6761 u68 68) u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R Z6944 u118 118),(R u1 Z92 1)⟩,⟨(R Z941 u20 20),Z4766,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5414 u86 86),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u113 Z2958 113),(R Z6182 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3854,Z7134,(R u79 Z334 79)⟩,⟨Z1247,(R Z4905 u86 86),Z1247,Z1247⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5605 u96 96),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3116 108),Z6346,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4151 u36 36),(R (R Z7287 u82 82) u110 110),(R u15 Z519 15)⟩,⟨Z1423,Z5048,Z1423,Z1423⟩,⟨(R u113 Z2540 113),(R Z5774 u36 36),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3257 127),(R Z6660 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z714,Z4502,(R Z7586 u118 118),Z714⟩,⟨(R Z1631 u24 24),Z5184,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2719 49),(R Z5996 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3458,(R Z6819 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3706,(R Z6999 u118 118),(R (R Z165 u20 20) u36 36)⟩,⟨Z1038,(R Z4813 u26 26),Z1038,Z1038⟩,⟨(R u40 Z2040 40),(R Z5469 u36 36),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u106 Z3001 106),(R Z6212 u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u88 Z393 88),Z3883,(R Z7179 u82 82),(R u88 Z393 88)⟩,⟨Z1283,(R Z4948 u86 86),Z1283,Z1283⟩,⟨Z2318,(R (R Z5653 u36 36) u96 96),Z2318,Z2318⟩,⟨(R u127 Z3162 127),Z6484,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z576,(R (R Z4271 u86 86) u96 96),Z7342,Z576⟩,⟨Z1478,(R Z5084 u86 86),Z1478,Z1478⟩,⟨Z2594,Z5825,Z2594,Z2594⟩,⟨(R u63 Z3274 63),(R Z6704 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4574 u36 36),Z7643,(R u79 Z745 79)⟩,⟨(R u102 Z1750 102),(R (R (R Z5330 u26 26) u36 36) u86 86),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2779 u38 38),Z6040,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3505,(R (R Z6844 u68 68) u110 110),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R Z6899 u118 118),(R u65 Z21 65)⟩,⟨(R u15 Z767 15),Z4709,Z7696,(R u15 Z767 15)⟩,⟨Z1813,(R Z5362 u86 86),Z1813,Z1813⟩,⟨Z2855,Z6099,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),Z3764,Z7058,(R u65 Z239 65)⟩,⟨Z1095,(R Z4851 u96 96),Z1095,Z1095⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5541 u26 26) u96 96),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3045 127),Z6250,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z459,Z4026,(R Z7229 u82 82),Z459⟩,⟨Z1343,Z4985,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5712 u36 36) u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3201,Z6558,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),Z4358,Z7423,(R u79 Z648 79)⟩,⟨Z1510,Z5134,Z1510,Z1510⟩,⟨Z2652,Z5867,Z2652,Z2652⟩,⟨Z3351,(R Z6738 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z6923,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4747,Z7767,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1899 102),(R Z5393 u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2927 49),(R Z6156 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3814,Z7112,(R u102 Z291 102)⟩,⟨(R u88 Z1159 88),Z4881,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2219 108),(R Z5579 u26 26),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3093,Z6303,Z3093,Z3093⟩⟩,⟨⟨Z499,Z4104,(R (R Z7253 u82 82) u110 110),Z499⟩,⟨Z1383,(R Z5016 u36 36),Z1383,Z1383⟩,⟨(R u49 Z2524 49),(R Z5747 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3241 63),(R Z6595 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z690,Z4450,(R Z7451 u118 118),Z690⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5155 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2690,(R (R Z5962 u68 68) u82 82),Z2690,Z2690⟩,⟨Z3415,(R Z6769 u68 68),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,Z6972,(R u1 Z104 1)⟩,⟨(R u84 Z951 84),(R Z4787 u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 Z1980 40),(R Z5419 u26 26),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2976,(R Z6188 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z343 79),Z3863,Z7151,(R u79 Z343 79)⟩,⟨(R Z1260 u26 26),Z4916,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5612 u36 36),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3125 63),Z6416,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4178,(R Z7291 u82 82),(R u79 Z543 79)⟩,⟨(R u84 Z1434 84),Z5052,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u49 Z2544 49),(R Z5779 u36 36),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3261 127),(R Z6668 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4514 u36 36) u96 96),(R Z7627 u110 110),(R Z721 u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5188,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z6016 u68 68) u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3464,(R (R Z6825 u68 68) u110 110),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3722,(R Z7025 u118 118),(R u1 Z195 1)⟩,⟨Z1064,(R Z4820 u26 26),Z1064,Z1064⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z5495,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u106 Z3005 106),(R Z6221 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z411 1),Z3903,(R Z7187 u82 82),(R u1 Z411 1)⟩,⟨Z1315,Z4953,Z1315,Z1315⟩,⟨(R Z2342 u110 110),(R Z5660 u96 96),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3166 127),Z6494,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4282 u86 86),Z7350,(R u108 Z595 108)⟩,⟨Z1482,(R Z5092 u36 36),Z1482,Z1482⟩,⟨(R u49 Z2598 49),Z5832,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3295 127),(R Z6711 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4579 u36 36),Z7657,(R u79 Z749 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5338 u26 26) u86 86),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u63 Z2814 63),Z6052,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3527,(R Z6855 u68 68),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R (R Z6878 u68 68) u110 110),(R u1 Z4 1)⟩,⟨(R u79 Z754 79),Z4634,(R Z7674 u110 110),(R u79 Z754 79)⟩,⟨(R Z1788 u36 36),(R Z5346 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2826 63),Z6064,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3739,(R Z7037 u82 82),(R u1 Z211 1)⟩,⟨(R Z1072 u86 86),(R Z4825 u26 26),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2105 u42 42),(R Z5518 u26 26),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3010 106),(R (R Z6226 u82 82) u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z426 1),Z3978,(R Z7193 u82 82),(R u1 Z426 1)⟩,⟨Z1324,(R (R Z4968 u26 26) u96 96),Z1324,Z1324⟩,⟨Z2351,(R Z5668 u36 36),Z2351,Z2351⟩,⟨Z3185,(R Z6526 u118 118),Z3185,Z3185⟩⟩,⟨⟨(R Z612 u68 68),(R Z4302 u86 86),(R Z7360 u118 118),(R Z612 u68 68)⟩,⟨Z1494,(R Z5111 u26 26),Z1494,Z1494⟩,⟨(R u113 Z2621 113),Z5853,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3318,(R Z6716 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R Z6906 u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z789 79),Z4726,Z7720,(R u79 Z789 79)⟩,⟨Z1847,(R (R Z5369 u86 86) u96 96),Z1847,Z1847⟩,⟨(R u40 Z2871 40),Z6108,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R Z269 u38 38),Z3773,Z7071,(R Z269 u38 38)⟩,⟨(R Z1102 u24 24),(R Z4857 u96 96),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5548 u26 26) u36 36),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3057 127),Z6264,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4046,(R (R Z7236 u82 82) u118 118),(R (R Z482 u26 26) u42 42)⟩,⟨Z1361,(R Z4991 u96 96),Z1361,Z1361⟩,⟨(R u40 Z2468 40),(R Z5726 u96 96),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6564 u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4390 u26 26),(R Z7432 u118 118),(R u79 Z660 79)⟩,⟨(R Z1525 u26 26),(R Z5142 u96 96),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R (R Z2673 u20 20) u36 36),Z5872,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3359,(R (R Z6749 u68 68) u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,Z6933,(R u65 Z68 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4754 u26 26),(R (R Z7838 u110 110) u118 118),(R (R Z888 u20 20) u26 26)⟩,⟨(R u102 Z1907 102),(R Z5405 u86 86),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2943 113),Z6167,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3830,Z7118,(R u15 Z314 15)⟩,⟨Z1171,Z4896,Z1171,Z1171⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5586 u26 26),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3101,Z6316,Z3101,Z3101⟩⟩,⟨⟨(R u106 Z504 106),Z4130,(R (R Z7263 u82 82) u118 118),(R u106 Z504 106)⟩,⟨Z1393,Z5032,Z1393,Z1393⟩,⟨(R u113 Z2530 113),(R Z5752 u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3250 127),Z6620,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z695,(R Z4470 u96 96),Z7567,Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5169,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,(R Z5972 u68 68),Z2700,Z2700⟩,⟨Z3433,(R Z6783 u68 68),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3692,(R Z6980 u118 118),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4794 u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2024 u104 104),Z5441,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6195 u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u40 Z357 40),Z3874,Z7171,(R u40 Z357 40)⟩,⟨Z1268,(R (R Z4938 u26 26) u86 86),Z1268,Z1268⟩,⟨(R u108 Z2293 108),Z5628,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u63 Z3137 63),Z6448,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4258 u26 26) u86 86),Z7297,(R u79 Z555 79)⟩,⟨Z1452,(R Z5075 u86 86),Z1452,Z1452⟩,⟨(R u49 Z2549 49),(R Z5784 u36 36),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3267 63),(R Z6692 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4542 u96 96),Z7634,(R u15 Z731 15)⟩,⟨Z1712,(R Z5314 u86 86),Z1712,Z1712⟩,⟨Z2768,(R (R Z6023 u68 68) u118 118),Z2768,Z2768⟩,⟨Z3491,(R Z6831 u68 68),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3542,(R Z6882 u68 68),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),Z4674,(R (R Z7683 u110 110) u118 118),(R u15 Z760 15)⟩,⟨Z1798,(R Z5351 u86 86),Z1798,Z1798⟩,⟨(R u127 Z2840 127),Z6080,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3747,(R Z7043 u82 82),(R u65 Z225 65)⟩,⟨Z1082,Z4834,Z1082,Z1082⟩,⟨(R u106 Z2112 106),(R Z5530 u26 26),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3019 63),(R Z6231 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3998,(R Z7216 u82 82),(R u65 Z441 65)⟩,⟨Z1333,(R Z4975 u26 26),Z1333,Z1333⟩,⟨(R (R Z2369 u38 38) u42 42),Z5683,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3192,Z6538,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z630 15),(R Z4314 u26 26),(R (R Z7393 u110 110) u118 118),(R u15 Z630 15)⟩,⟨Z1499,(R Z5116 u96 96),Z1499,Z1499⟩,⟨(R u113 Z2632 113),Z5858,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3322,(R Z6722 u68 68),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z35,Z3604,(R Z6914 u82 82),Z35⟩,⟨Z811,(R Z4737 u26 26),(R Z7730 u118 118),Z811⟩,⟨Z1871,(R (R Z5374 u36 36) u86 86),Z1871,Z1871⟩,⟨(R u88 Z2892 88),Z6130,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z273 u38 38),Z3795,(R Z7080 u118 118),(R Z273 u38 38)⟩,⟨Z1148,(R Z4863 u36 36),Z1148,Z1148⟩,⟨Z2189,(R Z5562 u26 26),Z2189,Z2189⟩,⟨Z3068,(R Z6280 u110 110),Z3068,Z3068⟩⟩,⟨⟨Z488,(R Z4060 u86 86),(R Z7240 u82 82),Z488⟩,⟨Z1366,(R Z5004 u96 96),Z1366,Z1366⟩,⟨(R u49 Z2509 49),(R Z5731 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R (R Z3228 u110 110) u118 118),Z6570,(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨Z678,(R Z4414 u26 26),Z7438,Z678⟩,⟨Z1545,(R Z5146 u96 96),Z1545,Z1545⟩,⟨(R u84 Z2682 84),Z5915,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3380,(R (R Z6755 u68 68) u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,Z6937,(R u1 Z89 1)⟩,⟨Z935,Z4762,(R Z7850 u110 110),Z935⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z5411 u86 86),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u113 Z2953 113),(R Z6172 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3847,(R Z7126 u118 118),(R u15 Z320 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4901,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u108 Z2274 108),(R (R Z5598 u36 36) u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3111 108),Z6340,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4146 u96 96),(R Z7271 u82 82),(R u15 Z513 15)⟩,⟨Z1404,Z5043,Z1404,Z1404⟩,⟨(R u113 Z2536 113),(R Z5765 u36 36),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3254 127),Z6627,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z705,Z4490,Z7577,Z705⟩,⟨(R Z1628 u24 24),Z5180,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2707 49),(R Z5990 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3451,(R Z6808 u68 68),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3701,Z6989,(R Z162 u20 20)⟩,⟨Z1025,(R Z4798 u86 86),Z1025,Z1025⟩,⟨Z2029,(R Z5462 u96 96),Z2029,Z2029⟩,⟨Z2995,(R Z6202 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u40 Z371 40),Z3880,(R Z7176 u82 82),(R u40 Z371 40)⟩,⟨Z1277,(R (R Z4942 u36 36) u86 86),Z1277,Z1277⟩,⟨Z2302,Z5648,Z2302,Z2302⟩,⟨(R u127 Z3152 127),Z6462,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z565,(R Z4266 u86 86),Z7332,Z565⟩,⟨Z1469,(R Z5080 u86 86),Z1469,Z1469⟩,⟨(R u113 Z2570 113),(R Z5788 u36 36),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3271 63),(R Z6699 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4569 u36 36),Z7640,(R u79 Z742 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5327 u26 26) u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2776 u38 38),Z6032,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3498,(R (R Z6837 u68 68) u118 118),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3560,Z6889,(R u1 Z18 1)⟩,⟨(R u15 Z764 15),Z4698,(R Z7693 u110 110),(R u15 Z764 15)⟩,⟨Z1810,(R Z5359 u86 86),Z1810,Z1810⟩,⟨(R u127 Z2849 127),(R Z6094 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3760,(R Z7052 u82 82),(R u65 Z233 65)⟩,⟨Z1086,(R Z4839 u36 36),Z1086,Z1086⟩,⟨Z2135,(R (R Z5538 u26 26) u96 96),Z2135,Z2135⟩,⟨(R u63 Z3035 63),Z6242,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4010 u36 36),(R (R Z7225 u82 82) u118 118),(R u65 Z450 65)⟩,⟨(R Z1339 u82 82),Z4979,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5704,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3197,(R Z6554 u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z645 79),Z4338,Z7411,(R u79 Z645 79)⟩,⟨Z1504,(R Z5127 u96 96),Z1504,Z1504⟩,⟨(R u113 Z2636 113),Z5863,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3326,(R Z6733 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,Z6920,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4741 u36 36),(R (R Z7764 u110 110) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1894 u38 38),(R (R Z5379 u36 36) u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2920 49),Z6140,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z284,Z3810,Z7108,Z284⟩,⟨(R Z1154 u24 24),(R Z4867 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2212 u44 44),(R Z5573 u26 26),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3082,Z6292,Z3082,Z3082⟩⟩,⟨⟨(R u106 Z495 106),(R Z4078 u96 96),(R (R Z7246 u82 82) u118 118),(R u106 Z495 106)⟩,⟨Z1377,(R Z5011 u96 96),Z1377,Z1377⟩,⟨(R u49 Z2515 49),(R Z5743 u96 96),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3234 63),Z6590,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z686,(R Z4426 u96 96),Z7443,Z686⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5152 u36 36),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u84 Z2686 84),(R Z5956 u68 68),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3397,(R (R (R Z6762 u68 68) u82 82) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,Z6960,(R u1 Z100 1)⟩,⟨(R u84 Z948 84),Z4767,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z5415 u86 86),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨Z2961,(R Z6184 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z335 79),Z3858,(R Z7135 u118 118),(R u79 Z335 79)⟩,⟨Z1248,Z4908,Z1248,Z1248⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5607 u96 96),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u108 Z3117 108),Z6404,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z524 15),Z4158,(R (R (R Z7288 u82 82) u110 110) u118 118),(R u15 Z524 15)⟩,⟨Z1424,Z5049,Z1424,Z1424⟩,⟨Z2541,(R Z5775 u36 36),Z2541,Z2541⟩,⟨(R u127 Z3258 127),Z6663,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z718,Z4506,(R Z7593 u110 110),Z718⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5185,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2738 113),(R Z5998 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3460,(R Z6820 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3716,Z7006,(R (R Z166 u20 20) u36 36)⟩,⟨Z1046,(R (R Z4815 u26 26) u96 96),Z1046,Z1046⟩,⟨(R u40 Z2050 40),(R Z5471 u36 36),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3002,(R (R Z6218 u82 82) u110 110),Z3002,Z3002⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3885,(R Z7180 u82 82),(R (R Z401 u68 68) u104 104)⟩,⟨Z1285,(R Z4949 u86 86),Z1285,Z1285⟩,⟨Z2319,(R Z5655 u96 96),Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R Z6486 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z579,(R (R Z4273 u36 36) u86 86),Z7343,Z579⟩,⟨Z1479,(R Z5085 u86 86),Z1479,Z1479⟩,⟨(R u49 Z2595 49),Z5828,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3291 127),Z6706,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4575 u36 36),(R Z7648 u110 110),(R u79 Z746 79)⟩,⟨(R u102 Z1751 102),(R (R Z5334 u26 26) u86 86),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2806,Z6042,Z2806,Z2806⟩,⟨Z3506,(R Z6845 u68 68),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,Z6900,(R u65 Z22 65)⟩,⟨(R u15 Z768 15),Z4710,(R Z7701 u110 110),(R u15 Z768 15)⟩,⟨Z1814,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1814,Z1814⟩,⟨Z2859,Z6100,Z2859,Z2859⟩⟩,⟨⟨Z244,Z3765,Z7065,Z244⟩,⟨Z1096,(R Z4853 u96 96),Z1096,Z1096⟩,⟨(R u106 Z2170 106),(R (R Z5543 u26 26) u36 36),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3049 127),Z6252,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z460,Z4030,(R Z7230 u82 82),Z460⟩,⟨Z1344,Z4986,Z1344,Z1344⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5713 u36 36) u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3202,Z6559,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z656 79),Z4366,Z7424,(R u79 Z656 79)⟩,⟨Z1514,Z5135,Z1514,Z1514⟩,⟨(R Z2668 u36 36),Z5868,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3352,(R Z6745 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R Z6928 u110 110),(R u1 Z43 1)⟩,⟨Z883,Z4748,(R Z7768 u118 118),Z883⟩,⟨(R u102 Z1900 102),(R Z5394 u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2929 49),Z6160,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3817,(R Z7114 u110 110),(R Z294 u86 86)⟩,⟨(R u88 Z1161 88),Z4882,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2223 108),(R Z5581 u26 26),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3094 u44 44),Z6304,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u106 Z500 106),Z4108,(R Z7254 u82 82),(R u106 Z500 106)⟩,⟨Z1388,(R Z5017 u36 36),Z1388,Z1388⟩,⟨(R u113 Z2525 113),(R Z5748 u96 96),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3244 63),(R Z6596 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z691,Z4454,(R Z7459 u118 118),Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5156 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u84 Z2691 84),(R (R Z5963 u68 68) u82 82),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3417,(R (R Z6777 u68 68) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,Z6973,(R u65 Z126 65)⟩,⟨(R u84 Z952 84),(R (R Z4788 u86 86) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 Z1983 40),(R (R Z5421 u26 26) u36 36),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R Z2986 u42 42),(R Z6190 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),Z3864,Z7162,(R u79 Z344 79)⟩,⟨Z1262,Z4917,Z1262,Z1262⟩,⟨(R u108 Z2285 108),(R Z5613 u36 36),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3126 63),Z6428,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4182,(R (R Z7292 u82 82) u118 118),(R u79 Z544 79)⟩,⟨(R u84 Z1435 84),Z5053,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2545 49),(R Z5780 u36 36),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3263 127),Z6670,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4515 u36 36) u96 96),(R (R Z7628 u110 110) u118 118),(R Z722 u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5189,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6018 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3465,(R Z6826 u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3724,(R Z7031 u110 110),(R u1 Z200 1)⟩,⟨Z1065,(R Z4821 u26 26),Z1065,Z1065⟩,⟨Z2083,(R Z5509 u26 26),Z2083,Z2083⟩,⟨Z3006,(R Z6222 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z414 1),Z3915,(R Z7189 u82 82),(R u1 Z414 1)⟩,⟨Z1317,(R Z4955 u96 96),Z1317,Z1317⟩,⟨(R Z2343 u110 110),(R Z5661 u96 96),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3175,Z6496,Z3175,Z3175⟩⟩,⟨⟨(R u108 Z601 108),(R Z4290 u86 86),(R Z7351 u118 118),(R u108 Z601 108)⟩,⟨Z1490,(R Z5103 u26 26),Z1490,Z1490⟩,⟨(R u49 Z2606 49),Z5833,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3296 127),(R Z6712 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4582 u36 36),(R Z7658 u118 118),(R u79 Z750 79)⟩,⟨Z1765,(R (R Z5339 u26 26) u86 86),Z1765,Z1765⟩,⟨(R u63 Z2815 63),Z6054,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3528,(R (R Z6861 u68 68) u118 118),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,(R (R (R Z6879 u68 68) u110 110) u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),Z4636,(R Z7676 u118 118),(R u79 Z755 79)⟩,⟨(R Z1789 u36 36),(R Z5348 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2829,Z6066,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z212 1),Z3741,(R Z7038 u82 82),(R u1 Z212 1)⟩,⟨(R Z1074 u86 86),(R Z4827 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2107 u42 42),(R Z5519 u26 26),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3011 106),(R (R Z6227 u82 82) u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3986 u86 86),(R (R Z7198 u82 82) u110 110),(R u65 Z434 65)⟩,⟨Z1326,(R (R Z4969 u26 26) u36 36),Z1326,Z1326⟩,⟨Z2352,(R Z5669 u36 36),Z2352,Z2352⟩,⟨Z3186,Z6532,Z3186,Z3186⟩⟩,⟨⟨Z618,(R Z4306 u86 86),Z7361,Z618⟩,⟨Z1495,(R Z5112 u26 26),Z1495,Z1495⟩,⟨(R u113 Z2622 113),Z5854,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3319,(R Z6719 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,(R Z6907 u82 82),(R u65 Z29 65)⟩,⟨(R u79 Z791 79),Z4730,(R Z7721 u118 118),(R u79 Z791 79)⟩,⟨(R u108 Z1852 108),(R (R Z5370 u86 86) u96 96),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u40 Z2873 40),Z6112,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R Z270 u38 38),Z3774,Z7072,(R Z270 u38 38)⟩,⟨Z1129,(R Z4858 u96 96),Z1129,Z1129⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z5549 u26 26) u36 36),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3061 127),Z6270,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4050,(R Z7237 u82 82),(R (R Z483 u26 26) u42 42)⟩,⟨Z1362,(R Z4992 u36 36),Z1362,Z1362⟩,⟨(R u40 Z2469 40),(R Z5728 u96 96),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R Z3225 u118 118),Z6566,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z669,(R Z4402 u26 26),Z7433,Z669⟩,⟨Z1532,(R Z5143 u96 96),Z1532,Z1532⟩,⟨Z2678,Z5882,Z2678,Z2678⟩,⟨Z3375,(R (R Z6752 u68 68) u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,Z6934,(R u65 Z70 65)⟩,⟨(R Z889 u26 26),(R Z4757 u96 96),(R Z7840 u118 118),(R Z889 u26 26)⟩,⟨Z1923,(R Z5407 u86 86),Z1923,Z1923⟩,⟨(R u113 Z2946 113),Z6168,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3832,Z7122,(R u15 Z315 15)⟩,⟨Z1181,Z4898,Z1181,Z1181⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5587 u96 96),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3105 108),(R Z6336 u110 110),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4134 u26 26),(R Z7264 u82 82),(R u106 Z505 106)⟩,⟨Z1394,Z5033,Z1394,Z1394⟩,⟨(R u113 Z2531 113),(R Z5762 u36 36),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3251 127),(R Z6622 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z696,(R Z4474 u36 36),Z7572,Z696⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5171,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2701 49),(R Z5980 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3434,(R (R Z6791 u68 68) u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3694,Z6981,(R Z139 u68 68)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4795 u86 86),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2025 u104 104),(R Z5444 u36 36),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6196 u82 82),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u40 Z360 40),Z3875,(R Z7172 u118 118),(R u40 Z360 40)⟩,⟨Z1271,(R Z4939 u86 86),Z1271,Z1271⟩,⟨Z2295,Z5630,Z2295,Z2295⟩,⟨(R u63 Z3139 63),Z6454,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4259 u26 26) u86 86),(R Z7305 u118 118),(R u79 Z556 79)⟩,⟨Z1464,(R Z5076 u86 86),Z1464,Z1464⟩,⟨(R u49 Z2550 49),(R Z5785 u36 36),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3268 63),(R (R Z6693 u110 110) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4546 u96 96),Z7635,(R u15 Z732 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5315 u86 86),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2771,(R (R Z6024 u68 68) u118 118),Z2771,Z2771⟩,⟨Z3493,(R Z6833 u68 68),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3543,(R (R Z6883 u68 68) u118 118),(R u1 Z9 1)⟩,⟨(R u15 Z761 15),Z4678,(R Z7684 u110 110),(R u15 Z761 15)⟩,⟨Z1801,(R (R Z5352 u86 86) u96 96),Z1801,Z1801⟩,⟨(R u127 Z2841 127),(R Z6088 u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R (R Z7049 u82 82) u110 110),(R u65 Z226 65)⟩,⟨Z1083,Z4836,Z1083,Z1083⟩,⟨(R u106 Z2113 106),(R Z5531 u26 26),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3024 63),(R Z6232 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4002,(R Z7217 u82 82),(R u65 Z446 65)⟩,⟨(R Z1335 u82 82),(R Z4976 u26 26),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R (R Z2370 u38 38) u42 42),Z5686,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3194,Z6546,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z632 15),Z4322,(R Z7395 u118 118),(R u15 Z632 15)⟩,⟨Z1500,(R Z5117 u36 36),Z1500,Z1500⟩,⟨(R u113 Z2633 113),Z5859,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3323,(R Z6728 u68 68),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R (R Z6915 u82 82) u118 118),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4738,Z7731,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1885,(R (R Z5376 u36 36) u86 86),Z1885,Z1885⟩,⟨(R u88 Z2903 88),Z6131,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z275,Z3797,Z7081,Z275⟩,⟨(R Z1150 u24 24),(R Z4864 u36 36),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2203,(R Z5563 u26 26),Z2203,Z2203⟩,⟨Z3071,Z6284,Z3071,Z3071⟩⟩,⟨⟨(R u106 Z489 106),Z4062,(R Z7242 u82 82),(R u106 Z489 106)⟩,⟨Z1369,(R Z5007 u96 96),Z1369,Z1369⟩,⟨(R u49 Z2510 49),(R Z5739 u96 96),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R (R Z3229 u110 110) u118 118),Z6572,(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨Z679,(R Z4416 u26 26),(R Z7440 u110 110),Z679⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5147 u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u84 Z2683 84),Z5918,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3392,(R (R Z6756 u68 68) u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,(R Z6942 u110 110),(R u1 Z90 1)⟩,⟨(R Z938 u20 20),Z4764,(R (R Z7851 u110 110) u118 118),(R Z938 u20 20)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5412 u86 86),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u113 Z2955 113),(R Z6174 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3848,Z7127,(R u79 Z328 79)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4902,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u108 Z2275 108),(R Z5600 u96 96),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3113 108),(R Z6342 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4149 u36 36),(R Z7280 u82 82),(R u15 Z517 15)⟩,⟨Z1413,Z5045,Z1413,Z1413⟩,⟨(R u113 Z2537 113),(R Z5766 u36 36),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3255 127),Z6628,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z708,Z4494,(R Z7584 u110 110),Z708⟩,⟨Z1629,Z5182,Z1629,Z1629⟩,⟨(R u49 Z2712 49),(R Z5992 u68 68),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3452,(R (R Z6816 u68 68) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3703,(R Z6990 u118 118),(R Z163 u36 36)⟩,⟨Z1026,(R Z4799 u26 26),Z1026,Z1026⟩,⟨(R u40 Z2038 40),(R Z5465 u36 36),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u106 Z2997 106),(R Z6204 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z374 u24 24),Z3881,(R Z7177 u82 82),(R Z374 u24 24)⟩,⟨Z1280,(R Z4944 u86 86),Z1280,Z1280⟩,⟨Z2303,Z5649,Z2303,Z2303⟩,⟨(R u127 Z3153 127),Z6464,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z567,(R Z4267 u86 86),Z7333,Z567⟩,⟨Z1470,(R Z5082 u86 86),Z1470,Z1470⟩,⟨(R u113 Z2575 113),Z5823,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3272 63),(R Z6700 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4570 u36 36),(R Z7641 u118 118),(R u79 Z743 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5328 u26 26) u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2777 u38 38),(R Z6034 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3500,(R Z6838 u68 68),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3561,Z6890,(R u65 Z19 65)⟩,⟨(R u15 Z765 15),Z4702,Z7694,(R u15 Z765 15)⟩,⟨Z1811,(R Z5360 u86 86),Z1811,Z1811⟩,⟨(R u127 Z2850 127),(R Z6095 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3762,Z7053,(R u65 Z237 65)⟩,⟨Z1093,Z4848,Z1093,Z1093⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5539 u26 26) u96 96),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3036 63),Z6244,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4011 u36 36),(R Z7227 u82 82),(R u65 Z452 65)⟩,⟨(R Z1340 u82 82),(R Z4981 u36 36),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5709 u36 36) u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3199,(R Z6555 u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z646 79),Z4350,Z7412,(R u79 Z646 79)⟩,⟨Z1508,(R Z5128 u36 36),Z1508,Z1508⟩,⟨Z2645,Z5864,Z2645,Z2645⟩,⟨Z3327,(R Z6736 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,Z6921,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4743,(R Z7765 u110 110),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1896 u38 38),(R (R Z5380 u36 36) u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2921 49),Z6148,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3811,Z7109,(R u102 Z286 102)⟩,⟨(R u88 Z1156 88),Z4877,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2214 u44 44),(R Z5574 u26 26),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3086,Z6299,Z3086,Z3086⟩⟩,⟨⟨Z497,(R Z4082 u36 36),(R Z7247 u82 82),Z497⟩,⟨Z1381,(R Z5013 u36 36),Z1381,Z1381⟩,⟨(R u49 Z2518 49),(R Z5744 u96 96),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3237 63),Z6592,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z688,Z4438,(R Z7449 u110 110),Z688⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5153 u36 36),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u84 Z2688 84),(R Z5958 u68 68),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3412,(R (R Z6763 u68 68) u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3661,Z6968,(R u1 Z101 1)⟩,⟨(R u84 Z949 84),(R (R Z4785 u26 26) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1977,(R Z5416 u86 86),Z1977,Z1977⟩,⟨Z2965,(R Z6185 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),Z3860,Z7136,(R u79 Z340 79)⟩,⟨(R Z1257 u26 26),(R Z4910 u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5609 u36 36),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3119,Z6410,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z531 15),Z4170,(R (R Z7289 u82 82) u110 110),(R u15 Z531 15)⟩,⟨(R u84 Z1428 84),Z5050,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2542 49),(R Z5776 u36 36),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3259 127),Z6664,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z719 u110 110),Z4510,Z7594,(R Z719 u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5186,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6000 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3462,(R Z6821 u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3718,(R Z7007 u118 118),(R (R Z167 u20 20) u36 36)⟩,⟨Z1048,(R (R Z4816 u26 26) u36 36),Z1048,Z1048⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5472 u36 36),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u106 Z3003 106),(R (R Z6219 u82 82) u110 110),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z406,Z3886,(R Z7185 u82 82),Z406⟩,⟨Z1286,(R Z4950 u86 86),Z1286,Z1286⟩,⟨Z2321,(R Z5658 u96 96),Z2321,Z2321⟩,⟨(R u127 Z3164 127),(R Z6488 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4274 u36 36) u86 86),Z7344,(R Z588 u44 44)⟩,⟨Z1480,(R Z5086 u86 86),Z1480,Z1480⟩,⟨(R u49 Z2596 49),Z5829,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3292 127),Z6708,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4577 u36 36),Z7649,(R u79 Z747 79)⟩,⟨(R u106 Z1752 106),(R (R Z5336 u26 26) u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 Z2808 63),Z6043,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3517,(R (R Z6846 u68 68) u118 118),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,(R Z6901 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z785 79),Z4711,Z7702,(R u79 Z785 79)⟩,⟨Z1815,(R (R Z5365 u86 86) u96 96),Z1815,Z1815⟩,⟨Z2860,(R Z6102 u82 82),Z2860,Z2860⟩⟩,⟨⟨Z247,Z3767,(R Z7066 u118 118),Z247⟩,⟨(R Z1097 u24 24),(R Z4854 u96 96),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u106 Z2171 106),(R (R Z5545 u26 26) u36 36),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3050 127),Z6254,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z470,Z4034,(R Z7232 u82 82),Z470⟩,⟨Z1349,Z4987,Z1349,Z1349⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5714 u36 36) u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3203,Z6560,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z657 79),(R Z4374 u26 26),Z7425,(R u79 Z657 79)⟩,⟨Z1515,Z5137,Z1515,Z1515⟩,⟨(R (R Z2670 u20 20) u36 36),Z5869,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3353,(R (R Z6746 u68 68) u118 118),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z6929,(R u1 Z44 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z4749,(R (R Z7792 u110 110) u118 118),(R (R Z885 u20 20) u26 26)⟩,⟨(R u102 Z1901 102),(R Z5395 u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2930 49),(R Z6163 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z300,Z3820,Z7115,Z300⟩,⟨(R u88 Z1162 88),Z4889,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2224 108),(R Z5582 u26 26),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3095 u44 44),Z6310,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u106 Z501 106),Z4114,(R (R Z7255 u82 82) u118 118),(R u106 Z501 106)⟩,⟨Z1389,(R Z5018 u36 36),Z1389,Z1389⟩,⟨(R u113 Z2526 113),(R Z5749 u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3247 63),Z6600,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z692,Z4458,(R Z7483 u110 110),Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5166,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2692 84),(R (R Z5964 u68 68) u82 82),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3418,(R Z6778 u68 68),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,Z6976,(R u65 Z127 65)⟩,⟨Z961,(R (R Z4789 u36 36) u86 86),Z961,Z961⟩,⟨(R u40 Z1984 40),(R Z5429 u26 26),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R Z2987 u26 26),(R Z6191 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),Z3866,(R (R Z7168 u110 110) u118 118),(R u79 Z346 79)⟩,⟨Z1264,Z4918,Z1264,Z1264⟩,⟨(R u108 Z2286 108),(R Z5614 u36 36),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u63 Z3127 63),(R Z6436 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4186,Z7294,(R u79 Z545 79)⟩,⟨(R u84 Z1440 84),Z5054,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2546 49),(R Z5781 u36 36),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3264,Z6671,Z3264,Z3264⟩⟩,⟨⟨(R Z723 u110 110),(R Z4522 u96 96),(R Z7630 u118 118),(R Z723 u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5191,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2750 u118 118),(R Z6019 u68 68),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3467,(R (R Z6827 u68 68) u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3733,(R (R Z7032 u110 110) u118 118),(R u1 Z201 1)⟩,⟨Z1069,(R Z4822 u26 26),Z1069,Z1069⟩,⟨Z2095,(R (R Z5510 u26 26) u96 96),Z2095,Z2095⟩,⟨(R u106 Z3007 106),(R Z6223 u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z415 1),Z3927,(R Z7190 u82 82),(R u1 Z415 1)⟩,⟨Z1318,(R Z4956 u36 36),Z1318,Z1318⟩,⟨(R Z2344 u110 110),(R Z5662 u96 96),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3177,Z6512,Z3177,Z3177⟩⟩,⟨⟨(R u108 Z604 108),(R Z4294 u86 86),Z7352,(R u108 Z604 108)⟩,⟨Z1491,(R (R Z5104 u26 26) u96 96),Z1491,Z1491⟩,⟨(R u49 Z2607 49),Z5834,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3298 127),(R Z6713 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4586 u36 36),Z7659,(R u79 Z751 79)⟩,⟨Z1782,(R Z5340 u86 86),Z1782,Z1782⟩,⟨(R u63 Z2820 63),Z6056,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3530,(R Z6862 u68 68),Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3539,(R (R Z6880 u68 68) u110 110),(R u1 Z6 1)⟩,⟨(R u79 Z757 79),Z4638,Z7677,(R u79 Z757 79)⟩,⟨Z1796,(R Z5349 u86 86),Z1796,Z1796⟩,⟨(R u127 Z2834 127),Z6068,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3745,(R Z7041 u82 82),(R u1 Z213 1)⟩,⟨Z1075,(R Z4828 u36 36),Z1075,Z1075⟩,⟨(R Z2108 u42 42),(R (R Z5521 u26 26) u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3013,(R (R Z6228 u82 82) u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z437 65),Z3990,(R Z7199 u82 82),(R u65 Z437 65)⟩,⟨Z1327,(R Z4971 u26 26),Z1327,Z1327⟩,⟨Z2358,(R Z5670 u36 36),Z2358,Z2358⟩,⟨Z3188,Z6534,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z621 15),(R Z4307 u86 86),(R Z7368 u118 118),(R u15 Z621 15)⟩,⟨Z1496,(R Z5113 u26 26),Z1496,Z1496⟩,⟨(R u113 Z2623 113),Z5856,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3320,(R Z6720 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R Z6908 u82 82),(R u65 Z31 65)⟩,⟨(R u79 Z793 79),Z4733,(R Z7727 u110 110),(R u79 Z793 79)⟩,⟨(R u108 Z1858 108),(R (R Z5371 u86 86) u96 96),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u40 Z2876 40),Z6120,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R Z271 u38 38),Z3793,(R Z7078 u110 110),(R Z271 u38 38)⟩,⟨Z1141,(R Z4860 u36 36),Z1141,Z1141⟩,⟨(R u106 Z2182 106),(R (R Z5550 u26 26) u36 36),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3062 127),Z6272,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4058 u86 86),(R Z7238 u82 82),(R (R Z484 u26 26) u42 42)⟩,⟨Z1363,Z5000,Z1363,Z1363⟩,⟨(R Z2477 u44 44),(R Z5729 u96 96),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3226 u110 110),Z6567,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z671,(R Z4406 u26 26),Z7434,Z671⟩,⟨Z1533,(R Z5144 u96 96),Z1533,Z1533⟩,⟨Z2679,(R Z5886 u82 82),Z2679,Z2679⟩,⟨Z3376,(R (R Z6753 u68 68) u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3641,Z6935,(R (R Z87 u68 68) u82 82)⟩,⟨Z917,(R Z4758 u36 36),(R Z7842 u118 118),Z917⟩,⟨(R u102 Z1957 102),(R Z5408 u86 86),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2947 113),(R Z6169 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3842,(R Z7124 u110 110),(R u15 Z317 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4899,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5588 u36 36),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3107 108),Z6338,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z506,Z4138,(R Z7269 u82 82),Z506⟩,⟨Z1400,Z5034,Z1400,Z1400⟩,⟨(R u113 Z2533 113),(R Z5763 u36 36),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3252 127),(R Z6623 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z697,(R Z4475 u36 36),(R Z7574 u110 110),Z697⟩,⟨Z1625,Z5178,Z1625,Z1625⟩,⟨(R u49 Z2705 49),(R Z5982 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3437,(R Z6792 u68 68),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z146,Z3696,Z6982,Z146⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z4796 u86 86),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R Z2027 u104 104),(R (R Z5454 u36 36) u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2992,(R Z6198 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z364,Z3878,(R Z7173 u82 82),Z364⟩,⟨Z1273,(R Z4940 u86 86),Z1273,Z1273⟩,⟨Z2300,Z5639,Z2300,Z2300⟩,⟨(R u63 Z3140 63),Z6456,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4262 u86 86),Z7322,(R u79 Z557 79)⟩,⟨Z1465,(R (R Z5077 u86 86) u96 96),Z1465,Z1465⟩,⟨(R u49 Z2551 49),(R Z5786 u36 36),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3269 63),(R (R Z6695 u110 110) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4550 u96 96),Z7637,(R u15 Z735 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5316 u86 86) u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2774 u38 38),(R Z6026 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3495,(R (R Z6835 u68 68) u110 110),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3553,(R Z6884 u82 82),(R u1 Z10 1)⟩,⟨(R u15 Z762 15),Z4680,(R Z7685 u118 118),(R u15 Z762 15)⟩,⟨Z1808,(R (R Z5353 u36 36) u86 86),Z1808,Z1808⟩,⟨(R u127 Z2846 127),Z6090,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3758,(R Z7050 u82 82),(R u65 Z227 65)⟩,⟨Z1084,Z4837,Z1084,Z1084⟩,⟨(R u106 Z2115 106),(R (R (R Z5532 u26 26) u36 36) u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3025 63),Z6235,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4006 u96 96),(R (R Z7223 u82 82) u110 110),(R u65 Z447 65)⟩,⟨(R Z1336 u82 82),(R Z4977 u26 26),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2401,Z5694,Z2401,Z2401⟩,⟨Z3195,Z6547,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z633 15),(R Z4326 u96 96),Z7396,(R u15 Z633 15)⟩,⟨Z1502,Z5121,Z1502,Z1502⟩,⟨(R u113 Z2634 113),Z5861,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3324,(R (R Z6729 u68 68) u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,Z6917,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4739,(R Z7732 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1892 u38 38),(R (R Z5377 u36 36) u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6132,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u102 Z277 102),Z3799,Z7104,(R u102 Z277 102)⟩,⟨(R Z1151 u24 24),(R Z4865 u36 36),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2210 u44 44),(R Z5564 u26 26),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3073,(R Z6288 u118 118),Z3073,Z3073⟩⟩,⟨⟨Z491,Z4070,(R (R Z7244 u82 82) u110 110),Z491⟩,⟨Z1370,(R Z5008 u96 96),Z1370,Z1370⟩,⟨(R u49 Z2511 49),(R Z5740 u96 96),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3232 63),Z6580,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z682,(R Z4418 u26 26),Z7441,Z682⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5149 u36 36),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2684,Z5942,Z2684,Z2684⟩,⟨Z3393,(R (R (R Z6760 u68 68) u82 82) u110 110),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,Z6943,(R u1 Z91 1)⟩,⟨(R Z940 u20 20),Z4765,(R Z7852 u118 118),(R Z940 u20 20)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z5413 u86 86),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u113 Z2956 113),(R Z6176 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3849,(R Z7133 u110 110),(R u79 Z331 79)⟩,⟨Z1235,Z4903,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5604 u96 96),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u108 Z3114 108),(R Z6344 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4150 u36 36),(R (R Z7281 u82 82) u118 118),(R u15 Z518 15)⟩,⟨(R u84 Z1422 84),Z5047,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2538 113),(R Z5767 u36 36),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3256 127),(R Z6659 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z711,Z4498,Z7585,Z711⟩,⟨(R Z1630 u24 24),Z5183,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2717 49),(R Z5994 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3456,(R Z6818 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3704,Z6998,(R (R Z164 u20 20) u36 36)⟩,⟨Z1027,(R Z4803 u36 36),Z1027,Z1027⟩,⟨(R u40 Z2039 40),(R Z5468 u36 36),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2998,(R Z6210 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u88 Z382 88),Z3882,(R Z7178 u82 82),(R u88 Z382 88)⟩,⟨Z1282,(R Z4947 u86 86),Z1282,Z1282⟩,⟨Z2316,Z5650,Z2316,Z2316⟩,⟨(R u127 Z3154 127),Z6472,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z568,(R (R Z4270 u86 86) u96 96),(R Z7341 u118 118),Z568⟩,⟨Z1471,(R Z5083 u86 86),Z1471,Z1471⟩,⟨(R (R Z2593 u82 82) u118 118),Z5824,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨(R u63 Z3273 63),(R Z6702 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4571 u36 36),Z7642,(R u79 Z744 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R (R Z5329 u26 26) u86 86) u96 96),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R Z2778 u38 38),(R Z6036 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3503,(R Z6840 u68 68),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,Z6898,(R u65 Z20 65)⟩,⟨(R u15 Z766 15),Z4706,(R Z7695 u118 118),(R u15 Z766 15)⟩,⟨Z1812,(R Z5361 u86 86),Z1812,Z1812⟩,⟨(R u127 Z2852 127),Z6098,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3763,Z7056,(R u65 Z238 65)⟩,⟨Z1094,(R (R Z4849 u36 36) u96 96),Z1094,Z1094⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5540 u26 26) u96 96),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3037 63),Z6248,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z455,Z4018,(R Z7228 u82 82),Z455⟩,⟨Z1341,Z4983,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5711 u36 36) u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3200,(R Z6556 u110 110),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z647 79),Z4354,(R Z7421 u118 118),(R u79 Z647 79)⟩,⟨Z1509,Z5130,Z1509,Z1509⟩,⟨Z2647,Z5866,Z2647,Z2647⟩,⟨Z3328,(R Z6737 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,Z6922,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4746,(R Z7766 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,(R (R Z5381 u36 36) u86 86),Z1897,Z1897⟩,⟨(R u49 Z2926 49),(R Z6155 u110 110),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3813,Z7110,(R u102 Z288 102)⟩,⟨(R u88 Z1158 88),Z4878,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 Z2217 108),(R Z5577 u26 26),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3092 u44 44),Z6302,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u106 Z498 106),Z4102,(R Z7248 u82 82),(R u106 Z498 106)⟩,⟨Z1382,(R Z5015 u36 36),Z1382,Z1382⟩,⟨(R u49 Z2520 49),(R Z5746 u96 96),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3238 63),(R Z6594 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z689,Z4446,Z7450,Z689⟩,⟨Z1553,(R Z5154 u36 36),Z1553,Z1553⟩,⟨(R u84 Z2689 84),(R Z5960 u68 68),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3413,(R Z6767 u68 68),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3663,Z6971,(R u1 Z103 1)⟩,⟨(R u84 Z950 84),(R Z4786 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 Z1978 40),(R Z5417 u86 86),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2966,(R Z6186 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z341 79),Z3861,Z7144,(R u79 Z341 79)⟩,⟨(R Z1259 u26 26),(R Z4911 u36 36),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5611 u36 36),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3124,Z6412,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z539 79),Z4174,(R (R Z7290 u82 82) u118 118),(R u79 Z539 79)⟩,⟨(R u84 Z1429 84),Z5051,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2543 49),(R Z5778 u36 36),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3260 127),(R Z6667 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4513 u36 36) u96 96),(R Z7595 u118 118),(R Z720 u110 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5187,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6008 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3463,(R Z6823 u68 68),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z194,Z3719,Z7013,Z194⟩,⟨Z1063,(R Z4818 u26 26),Z1063,Z1063⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),Z5486,(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨Z3004,(R (R Z6220 u82 82) u110 110),Z3004,Z3004⟩⟩,⟨⟨(R u1 Z408 1),Z3895,(R (R Z7186 u82 82) u118 118),(R u1 Z408 1)⟩,⟨Z1287,(R Z4951 u86 86),Z1287,Z1287⟩,⟨Z2339,(R Z5659 u96 96),Z2339,Z2339⟩,⟨(R u127 Z3165 127),Z6492,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4276 u36 36) u86 86),(R Z7349 u110 110),(R Z590 u44 44)⟩,⟨Z1481,(R Z5087 u86 86),Z1481,Z1481⟩,⟨(R u49 Z2597 49),Z5830,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3293 127),(R Z6710 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4578 u36 36),(R Z7650 u118 118),(R u79 Z748 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5337 u26 26) u86 86),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u63 Z2811 63),Z6050,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3521,(R Z6847 u68 68),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R Z6902 u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),Z4714,(R Z7703 u118 118),(R u79 Z786 79)⟩,⟨Z1817,(R (R Z5367 u86 86) u96 96),Z1817,Z1817⟩,⟨(R u40 Z2862 40),(R Z6104 u82 82),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z261,Z3769,Z7067,Z261⟩,⟨(R Z1098 u24 24),(R Z4855 u96 96),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u106 Z2172 106),(R (R Z5546 u26 26) u36 36),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3051 127),Z6256,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4038,(R (R Z7234 u82 82) u110 110),(R Z480 u26 26)⟩,⟨Z1355,Z4988,Z1355,Z1355⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5715 u36 36) u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3210,(R Z6562 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4378 u26 26) u96 96),(R Z7430 u110 110),(R u79 Z658 79)⟩,⟨Z1516,(R (R Z5138 u36 36) u96 96),Z1516,Z1516⟩,⟨(R (R Z2671 u20 20) u36 36),Z5870,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3355,(R Z6747 u68 68),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R Z6930 u118 118),(R u1 Z45 1)⟩,⟨(R (R Z886 u20 20) u26 26),Z4750,(R Z7815 u118 118),(R (R Z886 u20 20) u26 26)⟩,⟨(R u102 Z1905 102),(R Z5396 u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2932 49),(R Z6164 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3823,(R Z7116 u118 118),(R u15 Z308 15)⟩,⟨(R u88 Z1165 88),Z4890,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2241,(R Z5583 u26 26),Z2241,Z2241⟩,⟨(R Z3096 u44 44),Z6312,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z502,Z4118,(R Z7256 u82 82),Z502⟩,⟨Z1390,(R Z5019 u36 36),Z1390,Z1390⟩,⟨(R u113 Z2527 113),(R Z5750 u96 96),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3248 127),(R Z6616 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z693,Z4462,(R (R Z7484 u110 110) u118 118),Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5167,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2693 84),(R Z5968 u68 68),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3420,(R Z6781 u68 68),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3690,(R Z6978 u110 110),(R u65 Z128 65)⟩,⟨Z969,(R Z4791 u86 86),Z969,Z969⟩,⟨Z2015,(R Z5432 u96 96),Z2015,Z2015⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6192 u82 82),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z349,Z3868,(R Z7169 u110 110),Z349⟩,⟨Z1265,Z4919,Z1265,Z1265⟩,⟨(R u108 Z2287 108),(R Z5615 u36 36),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3128 63),Z6440,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4254 u86 86),Z7295,(R u79 Z550 79)⟩,⟨(R Z1443 u96 96),Z5055,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2547 49),(R Z5782 u36 36),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3265 63),Z6672,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4534 u96 96),(R Z7632 u118 118),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5192,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2762,(R Z6020 u68 68),Z2762,Z2762⟩,⟨Z3488,(R Z6828 u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3735,(R Z7034 u118 118),(R u1 Z206 1)⟩,⟨(R Z1070 u86 86),(R Z4823 u26 26),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2096,(R (R Z5511 u26 26) u36 36),Z2096,Z2096⟩,⟨(R u106 Z3008 106),(R Z6224 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z420 1),Z3971,(R Z7191 u82 82),(R u1 Z420 1)⟩,⟨Z1320,Z4964,Z1320,Z1320⟩,⟨(R Z2345 u110 110),(R Z5664 u36 36),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3182,(R Z6520 u110 110),Z3182,Z3182⟩⟩,⟨⟨(R u108 Z607 108),(R Z4298 u86 86),(R Z7358 u110 110),(R u108 Z607 108)⟩,⟨Z1492,(R (R Z5105 u26 26) u36 36),Z1492,Z1492⟩,⟨(R u49 Z2609 49),Z5835,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R Z3316 u96 96),(R (R Z6714 u68 68) u82 82),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z752 79),Z4626,(R Z7665 u118 118),(R u79 Z752 79)⟩,⟨Z1785,(R (R Z5341 u86 86) u96 96),Z1785,Z1785⟩,⟨(R u63 Z2821 63),Z6058,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3531,(R (R Z6872 u68 68) u118 118),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36374 ok36374)
