import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s35634 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89619862355984) (lf 108864268189708) (lf 57349)) (node (lf 11745419399) (lf 8265069165716397735952) (lf 1098987173883461700) (lf 11745419399)) (node (lf 48933972369429) (lf 927851486615552054) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056315) (lf 134153237725220) (lf 2056315) (lf 2056315))) (node (node (lf 909820593553129611) (lf 123158389325876) (lf 8117450179329202356244) (lf 909820593553129611)) (node (lf 1089973376620322978) (lf 1008916278163537948) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029675162) (lf 1080969472007602240) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3252619) (lf 122610043551832) (lf 3252619) (lf 3252619))) (node (node (lf 5838659603) (lf 1008919577168183374) (lf 1062939679261524004) (lf 5838659603)) (node (lf 12685099164) (lf 13422788652) (lf 12685099164) (lf 12685099164)) (node (lf 7315693605) (lf 8855446079352376918102) (lf 7315693605) (lf 7315693605)) (node (lf 3391803) (lf 16376389736) (lf 3391803) (lf 3391803))) (node (node (lf 778273) (lf 79170474704912) (lf 1062952878098710578) (lf 778273)) (node (lf 58829979607051) (lf 864791188308672564) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040714415) (lf 107758515421196) (lf 16040714415) (lf 16040714415)) (node (lf 3309929) (lf 134154512121864) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335435) (lf 1008913529384468508) (lf 111057654333452) (lf 1335435)) (node (lf 102816082649227) (lf 8855419019271705673744) (lf 1098997070427783250) (lf 102816082649227)) (node (lf 65426781003847) (lf 8265123229802647207990) (lf 65426781003847) (lf 65426781003847)) (node (lf 1711438235534458972) (lf 860285396771553322) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 9731956871) (lf 927848738104918074) (lf 747687705076613156) (lf 9731956871)) (node (lf 93696104730989123407855654) (lf 8265123215508996046876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832853149) (lf 1008923977697722454) (lf 14832853149) (lf 14832853149)) (node (lf 3326221) (lf 122608700686404) (lf 3326221) (lf 3326221))) (node (node (lf 12416458901) (lf 136347495596067) (lf 103365233934374) (lf 12416458901)) (node (lf 141300197728441) (lf 1080983764853276716) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781927) (lf 122608834625599) (lf 16577781927) (lf 16577781927)) (node (lf 3260741) (lf 134150350864392) (lf 3260741) (lf 3260741))) (node (node (lf 1826971) (lf 783705508321542160) (lf 990895284463304760) (lf 1826971)) (node (lf 14765605060) (lf 963875879145439284) (lf 14765605060) (lf 14765605060)) (node (lf 16443662515) (lf 129749620613132) (lf 16443662515) (lf 16443662515)) (node (lf 3449251) (lf 81370839941132) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 123156241842220) (lf 846766899831537684) (lf 13221666949)) (node (lf 1433647) (lf 1008892084880769052) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061472918) (lf 9150593969139103825978) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056431) (lf 1004403883919212594) (lf 2056431) (lf 2056431))) (node (node (lf 10738606222) (lf 105564055699520) (lf 1098976176619536420) (lf 10738606222)) (node (lf 66524816023605) (lf 105557411659820) (lf 66524816023605) (lf 66524816023605)) (node (lf 1153045214564942040) (lf 1008919572671791182) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490079) (lf 945866978798223434) (lf 3490079) (lf 3490079))) (node (node (lf 10537361555) (lf 1080987063388209187) (lf 828755796904312874) (lf 10537361555)) (node (lf 1459212463387459588) (lf 819750798014988334) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15906726091) (lf 12819333128) (lf 15906726091) (lf 15906726091)) (node (lf 3162451) (lf 828755793682972680) (lf 3162451) (lf 3162451))) (node (node (lf 15100813469) (lf 7896026197850478526480) (lf 8707836081472738623544) (lf 15100813469)) (node (lf 1071978770998050958) (lf 981897974504865844) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147479) (lf 105013293416468) (lf 8121147479) (lf 8121147479)) (node (lf 3473791) (lf 134151424737292) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1188959098322862084) (lf 981891932828155950) (lf 801722104512135188) (lf 1188959098322862084)) (node (lf 1974447) (lf 1116978477548339228) (lf 1974447) (lf 1974447)) (node (lf 15101272265) (lf 1008911876090396736) (lf 15101272265) (lf 15101272265)) (node (lf 8658034753) (lf 134155385323570) (lf 8658034753) (lf 8658034753))) (node (node (lf 7748434236364146507923) (lf 13423370324) (lf 882795693897973796) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 1008908577555300396) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 1080981565829988436) (lf 1876163) (lf 1876163)) (node (lf 3359023) (lf 134154512121919) (lf 3359023) (lf 3359023))) (node (node (lf 10478164982626875768844) (lf 900805697044971536) (lf 8117540263416377835562) (lf 10478164982626875768844)) (node (lf 127008023109831) (lf 109962840735790) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314407980) (lf 16376127496) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3440987) (lf 1062950674377408520) (lf 3440987) (lf 3440987))) (node (node (lf 1351717) (lf 8043645186436697161744) (lf 990902981313134666) (lf 1351717)) (node (lf 50033618214931) (lf 1008926169741606964) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926621024345) (lf 1004410480049553444) (lf 70926621024345) (lf 70926621024345)) (node (lf 109962102702096) (lf 93465468026892) (lf 109962102702096) (lf 109962102702096))))) (node (node (node (node (lf 90119) (lf 878297595318222876) (lf 120958896275468) (lf 90119)) (node (lf 127005875298439) (lf 963849490866536464) (lf 1098999268511547460) (lf 127005875298439)) (node (lf 51133264076869) (lf 1080973873946427446) (lf 51133264076869) (lf 51133264076869)) (node (lf 8255135803) (lf 1004403883113906214) (lf 8255135803) (lf 8255135803))) (node (node (lf 24740957888517) (lf 13087244340) (lf 8707754996888236507156) (lf 24740957888517)) (node (lf 31339638579237) (lf 927827290783072284) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332555817045) (lf 981897981886939214) (lf 53332555817045) (lf 53332555817045)) (node (lf 3326211) (lf 129754989428831) (lf 3326211) (lf 3326211))) (node (node (lf 1237139) (lf 1080977171206242382) (lf 846770199574429734) (lf 1237139)) (node (lf 516151) (lf 1117005965339246636) (lf 516151) (lf 516151)) (node (lf 15906676901) (lf 8855446081551400173658) (lf 15906676901) (lf 15906676901)) (node (lf 3522875) (lf 90162369495048) (lf 3522875) (lf 3522875))) (node (node (lf 188431) (lf 1080943082922672144) (lf 1098987172675502130) (lf 188431)) (node (lf 12175328519691862294538) (lf 1080963973643681844) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211053) (lf 122608834625548) (lf 7584211053) (lf 7584211053)) (node (lf 3244397) (lf 134154914824200) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1089541) (lf 107212853706780) (lf 990910671452045324) (lf 1089541)) (node (lf 1053944579064422562) (lf 1008885489690476560) (lf 1098999269853724760) (lf 1053944579064422562)) (node (lf 103367511432038939215151126) (lf 1116992771468492854) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007735) (lf 882810541734133802) (lf 1007735) (lf 1007735))) (node (node (lf 13892706443) (lf 981891933633462330) (lf 6789167521225479897124) (lf 13892706443)) (node (lf 100617327796375) (lf 8855446047466539712540) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 1008926176720978010) (lf 794719) (lf 794719)) (node (lf 3277077) (lf 134153573490756) (lf 3277077) (lf 3277077))) (node (node (lf 101165808402580) (lf 981902379597906006) (lf 8707755006783841157158) (lf 101165808402580)) (node (lf 17248559265) (lf 1117015860944044076) (lf 17248559265) (lf 17248559265)) (node (lf 13282196226605860044900) (lf 105013292728328) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211591) (lf 103365099159560) (lf 3211591) (lf 3211591))) (node (node (lf 1564815) (lf 109960826880016) (lf 7969876246530466807864) (lf 1564815)) (node (lf 15839494340) (lf 1116998268757737524) (lf 15839494340) (lf 15839494340)) (node (lf 16846315699) (lf 16376389644) (lf 16846315699) (lf 16846315699)) (node (lf 3219847) (lf 765702099425329164) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 10939760684) (lf 8707601874500905631764) (lf 1006706695)) (node (lf 11745452199) (lf 6862972507520915324956) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882133) (lf 109964048367680) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023647) (lf 1004410480989077554) (lf 2023647) (lf 2023647))) (node (node (lf 5570207763) (lf 981891934036115520) (lf 828752498369429540) (lf 5570207763)) (node (lf 1515703) (lf 131948911951916) (lf 1515703) (lf 1515703)) (node (lf 1153045214564909216) (lf 8265105228598277226574) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260709) (lf 1004423676739420234) (lf 3260709) (lf 3260709))) (node (node (lf 12550627475) (lf 1117015865977405536) (lf 972880885014265898) (lf 12550627475)) (node (lf 15369576645) (lf 8264979110216524578862) (lf 15369576645) (lf 15369576645)) (node (lf 16846250187) (lf 108864469516296) (lf 16846250187) (lf 16846250187)) (node (lf 3391829) (lf 134151827439624) (lf 3391829) (lf 3391829))) (node (node (lf 12953329809) (lf 819734305340571664) (lf 134152767471672) (lf 12953329809)) (node (lf 6510206993) (lf 113258019799092) (lf 6510206993) (lf 6510206993)) (node (lf 16712130791) (lf 134153237594132) (lf 16712130791) (lf 16712130791)) (node (lf 734172510832263184) (lf 945847186716147724) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 145136608681988) (lf 1116999921649516590) (lf 7231952420594004721684) (lf 145136608681988)) (node (lf 1974417) (lf 900822190524940316) (lf 1974417) (lf 1974417)) (node (lf 1794139) (lf 8043744292016778559552) (lf 1794139) (lf 1794139)) (node (lf 17249018097) (lf 1004410481391730744) (lf 17249018097) (lf 17249018097))) (node (node (lf 46732801187861) (lf 123158725681248) (lf 891802893152731172) (lf 46732801187861)) (node (lf 102816351084699) (lf 105558753935404) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 1080983764853276756) (lf 1892515) (lf 1892515)) (node (lf 3506479) (lf 1062968266563772504) (lf 3506479) (lf 3506479))) (node (node (lf 121506840682645) (lf 8043483056850111528976) (lf 1098999266766716970) (lf 121506840682645)) (node (lf 8486466154191170060422) (lf 1080959575597416494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957302051044) (lf 105014366601228) (lf 131957302051044) (lf 131957302051044)) (node (lf 3375457) (lf 115461338054664) (lf 3375457) (lf 3375457))) (node (node (lf 10773348927599370608674) (lf 864770301614358544) (lf 990907379359645778) (lf 10773348927599370608674)) (node (lf 102158438020455122562727954) (lf 1080987063388209204) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259286072) (lf 909832139095752740) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 79170474893328) (lf 1062947375842476044) (lf 79170474893328) (lf 79170474893328))))) (node (node (node (node (lf 1138821) (lf 878307490923020316) (lf 972885277557686284) (lf 1138821)) (node (lf 1515687) (lf 1116971880478834704) (lf 8707773038774536716358) (lf 1515687)) (node (lf 12544200349672429731908) (lf 927841587118587958) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16846250171) (lf 1004413778718703654) (lf 16846250171) (lf 16846250171))) (node (node (lf 9887652997285959254020) (lf 109964250497078) (lf 1098997066267033620) (lf 9887652997285959254020)) (node (lf 11363446580124630417428) (lf 981870486714220572) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 51133398294557) (lf 113263120449614) (lf 51133398294557) (lf 51133398294557)) (node (lf 3227913) (lf 1004411581708681284) (lf 3227913) (lf 3227913))) (node (node (lf 12282159251) (lf 113262784905294) (lf 846774597621006374) (lf 12282159251)) (node (lf 1564855) (lf 123151745450028) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 1117012562677792858) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 107756703023112) (lf 3440961) (lf 3440961))) (node (node (lf 1319067) (lf 6862972500923845558288) (lf 1062947375842918450) (lf 1319067)) (node (lf 14698504331) (lf 102260219002932) (lf 14698504331) (lf 14698504331)) (node (lf 16175194349) (lf 122609640030220) (lf 16175194349) (lf 16175194349)) (node (lf 3375473) (lf 134156257165320) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630585349) (lf 102265520603180) (lf 120953259130892) (lf 4630585349)) (node (lf 24741897609229) (lf 85765396987932) (lf 134155183390812) (lf 24741897609229)) (node (lf 135804250415303) (lf 1080973874214862906) (lf 135804250415303) (lf 135804250415303)) (node (lf 974943) (lf 990896932791222314) (lf 974943) (lf 974943))) (node (node (lf 7600842263877932630150) (lf 1116994973108994106) (lf 7969759141945038684196) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 1080949680798302236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843423) (lf 1080987069293920352) (lf 1843423) (lf 1843423)) (node (lf 3375389) (lf 1004421477447696454) (lf 3375389) (lf 3375389))) (node (node (lf 118759605141654) (lf 117660831416406) (lf 134151559512102) (lf 118759605141654)) (node (lf 614467) (lf 136347764326444) (lf 614467) (lf 614467)) (node (lf 1621361844068098148) (lf 122606552645640) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3162443) (lf 972867685371379720) (lf 3162443) (lf 3162443))) (node (node (lf 4362346525) (lf 981863889644191760) (lf 1098986073566511160) (lf 4362346525)) (node (lf 7449731143) (lf 117661166649396) (lf 7449731143) (lf 7449731143)) (node (lf 136355885498596) (lf 1004396185324437524) (lf 136355885498596) (lf 136355885498596)) (node (lf 3441021) (lf 882795691481792524) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2617434119) (lf 837765199141748782) (lf 1098969578475929620) (lf 2617434119)) (node (lf 16040452263) (lf 8855220867485170778140) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248956297300) (lf 1080973874617516096) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 9445859000902036996286) (lf 990896933328093234) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10403094675) (lf 1080971125838446656) (lf 891816091318796324) (lf 10403094675)) (node (lf 16711688377) (lf 109963377033260) (lf 16711688377) (lf 16711688377)) (node (lf 942183) (lf 8855446074954330406990) (lf 942183) (lf 942183)) (node (lf 3309863) (lf 1062960569982378058) (lf 3309863) (lf 3309863))) (node (node (lf 14698373275) (lf 131952335093872) (lf 134153036447786) (lf 14698373275)) (node (lf 12027736546106338197510) (lf 864786791604420654) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 122609640030216) (lf 1941613) (lf 1941613)) (node (lf 3359063) (lf 972875381952888840) (lf 3359063) (lf 3359063))) (node (node (lf 303139) (lf 8264979093723850162192) (lf 107764756840516) (lf 303139)) (node (lf 184724396556304) (lf 131948912214068) (lf 184724396556304) (lf 184724396556304)) (node (lf 16577880247) (lf 860280998322323492) (lf 16577880247) (lf 16577880247)) (node (lf 79168327147536) (lf 134151558971404) (lf 79168327147536) (lf 79168327147536)))) (node (node (node (lf 5033287691) (lf 107215269134388) (lf 1098979474080727060) (lf 5033287691)) (node (lf 32439284441139) (lf 864776895999770652) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357961242) (lf 963875881695756352) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248952513) (lf 122607895380024) (lf 17248952513) (lf 17248952513))) (node (node (lf 10182981059645083369476) (lf 13423370364) (lf 8707773020082839044132) (lf 10182981059645083369476)) (node (lf 9224227824150620029082) (lf 105561438289964) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990851) (lf 1117015860944044116) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 120959097700444) (lf 3424565) (lf 3424565))) (node (node (lf 990879889489084564) (lf 702640715028725776) (lf 846777896961245234) (lf 990879889489084564)) (node (lf 118760746303684) (lf 8855401021365870575662) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449731119) (lf 105014769303564) (lf 7449731119) (lf 7449731119)) (node (lf 3514795) (lf 129754989428744) (lf 3514795) (lf 3514795))) (node (node (lf 15369281669) (lf 981894679593959440) (lf 1062968271932588120) (lf 15369281669)) (node (lf 133605361344659) (lf 131949717749812) (lf 133605361344659) (lf 133605361344659)) (node (lf 141303956283609) (lf 1004421475165995044) (lf 141303956283609) (lf 141303956283609)) (node (lf 981874338628845584) (lf 891813885987192844) (lf 981874338628845584) (lf 981874338628845584))))) (node (node (node (node (lf 1138823) (lf 107212853379100) (lf 134153572483084) (lf 1138823)) (node (lf 32438747504683) (lf 8855401004873196158992) (lf 1062958370959196230) (lf 32438747504683)) (node (lf 1761367) (lf 100063880314934) (lf 1761367) (lf 1761367)) (node (lf 1711438235534573676) (lf 122606687420454) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 3154255887) (lf 100066497888310) (lf 1099008061383475220) (lf 3154255887)) (node (lf 31339772796967) (lf 85770229153820) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 131954818023508) (lf 68725987057693) (lf 68725987057693)) (node (lf 3178765) (lf 1004421477313478724) (lf 3178765) (lf 3178765))) (node (node (lf 14429905047) (lf 123156241842260) (lf 8707691956389057855526) (lf 14429905047)) (node (lf 1441222253865320504) (lf 1008923970718318636) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 6912794663) (lf 1117024657305698416) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 738671705165299720) (lf 3547567) (lf 3547567))) (node (node (lf 1826977) (lf 7895990169053459496976) (lf 891816092660973624) (lf 1826977)) (node (lf 15906463941) (lf 102262903357492) (lf 15906463941) (lf 15906463941)) (node (lf 7718199347) (lf 12818645004) (lf 7718199347) (lf 7718199347)) (node (lf 3482023) (lf 828743699054886924) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 10939433004) (lf 16375414796) (lf 2483200005)) (node (lf 1351104630041640972) (lf 927827290380140572) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 135804116066455) (lf 1080966172667183162) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105583) (lf 1062954526829281322) (lf 2105583) (lf 2105583))) (node (node (lf 1140957193) (lf 109964049014848) (lf 1098971778572959780) (lf 1140957193)) (node (lf 1515577) (lf 1008901980485435436) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 131954818121840) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 1062972120894373958) (lf 3522845) (lf 3522845))) (node (node (lf 3959660571) (lf 1080983770423492698) (lf 1098976177022189610) (lf 3959660571)) (node (lf 1663171) (lf 1080959575597154350) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 105015306240008) (lf 7315742763) (lf 7315742763)) (node (lf 3342667) (lf 828753594659684360) (lf 3342667) (lf 3342667))) (node (node (lf 6510092321) (lf 79173159125008) (lf 7969903268128231079992) (lf 6510092321)) (node (lf 131405532717199) (lf 136352864600116) (lf 131405532717199) (lf 131405532717199)) (node (lf 16645005540) (lf 1004411578487455764) (lf 16645005540) (lf 16645005540)) (node (lf 3359103) (lf 972867685371379724) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11208417415) (lf 95668451049518) (lf 8707628896098669903892) (lf 11208417415)) (node (lf 131403384938639) (lf 85767544537116) (lf 131403384938639) (lf 131403384938639)) (node (lf 136903762043081) (lf 8265069192104676802624) (lf 136903762043081) (lf 136903762043081)) (node (lf 8658067553) (lf 122607492726834) (lf 8658067553) (lf 8658067553))) (node (node (lf 14161207443) (lf 107215269625920) (lf 990895283121127460) (lf 14161207443)) (node (lf 11585104751532957909034) (lf 1116992771199516716) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 106994141370981130044981282) (lf 1080977168588996686) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375405) (lf 1004423677276291154) (lf 3375405) (lf 3375405))) (node (node (lf 85837127537679366701088780) (lf 6420169578360718196752) (lf 8117459198623085019178) (lf 85837127537679366701088780)) (node (lf 113812943986823) (lf 981894681607225390) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727060930605) (lf 12818645000) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211609) (lf 882806686598234120) (lf 3211609) (lf 3211609))) (node (node (lf 1351843) (lf 900825488254566416) (lf 990900782289879110) (lf 1351843)) (node (lf 50033618231379) (lf 1008923970718318644) (lf 50033618231379) (lf 50033618231379)) (node (lf 9150697582724241866934) (lf 103365099380772) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 837759150552727568) (lf 882798990016725004) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 11476787339) (lf 13086916660) (lf 972880883537870868) (lf 11476787339)) (node (lf 102816619585683) (lf 927851484870721564) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139083) (lf 8855446067257749012544) (lf 138003542139083) (lf 138003542139083)) (node (lf 3187075) (lf 122608701374532) (lf 3187075) (lf 3187075))) (node (node (lf 10537312389) (lf 963883583041880142) (lf 8707836070477622345764) (lf 10537312389)) (node (lf 105565801365660) (lf 119860189937708) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315726437) (lf 136347764326484) (lf 7315726437) (lf 7315726437)) (node (lf 3506487) (lf 134155385667676) (lf 3506487) (lf 3506487))) (node (node (lf 990895282853224596) (lf 837748699420786704) (lf 1098979476093993010) (lf 990895282853224596)) (node (lf 14497161412) (lf 1008901982364893230) (lf 14497161412) (lf 14497161412)) (node (lf 16175194287) (lf 122607894986764) (lf 16175194287) (lf 16175194287)) (node (lf 3309923) (lf 1062958370958917640) (lf 3309923) (lf 3309923))) (node (node (lf 56628540203047) (lf 109960827469840) (lf 134155184078940) (lf 56628540203047)) (node (lf 1089990970752647314) (lf 864791189650931766) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153058410315284664) (lf 90166933577764) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 1008885487811190800) (lf 101162049536012) (lf 1008885487811190800) (lf 1008885487811190800)))))) (node (node (node (node (node (lf 90117) (lf 89620667007004) (lf 111063291478028) (lf 90117)) (node (lf 15503581351) (lf 8855364976076177129488) (lf 1098989372906750020) (lf 15503581351)) (node (lf 51132995625029) (lf 109963377279030) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615731) (lf 134155385208868) (lf 8389615731) (lf 8389615731))) (node (node (lf 24740957888523) (lf 131952334995508) (lf 882786897804951572) (lf 24740957888523)) (node (lf 1089971177395601554) (lf 1080973872201596956) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029609626) (lf 1116998269026631744) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3285391) (lf 12819333224) (lf 3285391) (lf 3285391))) (node (node (lf 5838659591) (lf 1008919572671742019) (lf 134151425294372) (lf 5838659591)) (node (lf 12886450332) (lf 113255335444524) (lf 12886450332) (lf 12886450332)) (node (lf 6778560549) (lf 9150593984532266614870) (lf 6778560549) (lf 6778560549)) (node (lf 3440955) (lf 134156257845356) (lf 3440955) (lf 3440955))) (node (node (lf 221207) (lf 963849490866208784) (lf 134153036513330) (lf 221207)) (node (lf 12175328519692063694914) (lf 109963377033268) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8855513644349823500462) (lf 122608700391436) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342697) (lf 990910671452045320) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1335443) (lf 1080953531236483100) (lf 134153975185420) (lf 1335443)) (node (lf 129205167055019) (lf 981863891926204432) (lf 1098999269451071570) (lf 129205167055019)) (node (lf 47834326425623) (lf 9150593966940080570422) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056891) (lf 1004403883382341674) (lf 1056891) (lf 1056891))) (node (node (lf 11745239183) (lf 102265520816186) (lf 8707610890496253411364) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 8855419025868775440412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101304989) (lf 1080981571735781462) (lf 15101304989) (lf 15101304989)) (node (lf 3490065) (lf 1062957271447494724) (lf 3490065) (lf 3490065))) (node (node (lf 14563942549) (lf 136352529055828) (lf 1062952877293404198) (lf 14563942549)) (node (lf 12953559201) (lf 1117012562409111596) (lf 12953559201) (lf 12953559201)) (node (lf 15503777959) (lf 14966128703) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 747687700647411720) (lf 3293509) (lf 3293509))) (node (node (lf 1237135) (lf 819734300642934800) (lf 103366441893944) (lf 1237135)) (node (lf 15839346884) (lf 981890277923356724) (lf 15839346884) (lf 15839346884)) (node (lf 16577880275) (lf 129757338238988) (lf 16577880275) (lf 16577880275)) (node (lf 3506553) (lf 1062930883167813644) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221798021) (lf 131952334995500) (lf 7231862348601457147924) (lf 13221798021)) (node (lf 11142328850567594852366) (lf 1080949679992438812) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 1008908579434659898) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056415) (lf 105015978377266) (lf 2056415) (lf 2056415))) (node (node (lf 1204243) (lf 107215269298240) (lf 846777896021721124) (lf 1204243)) (node (lf 1405189058732695606) (lf 13422198828) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1013431976714764448) (lf 1080977167783460942) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178789) (lf 1004418179181199434) (lf 3178789) (lf 3178789))) (node (node (lf 10537361547) (lf 1080987066810892384) (lf 8707691958588081111082) (lf 10537361547)) (node (lf 1459221259480481796) (lf 7084387489496965791790) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726059) (lf 14966816776) (lf 15906726059) (lf 15906726059)) (node (lf 3227987) (lf 103365501861896) (lf 3227987) (lf 3227987))) (node (node (lf 1319057) (lf 8264961079325340647440) (lf 1098997068682952760) (lf 1319057)) (node (lf 1071978770998018190) (lf 1008919572671742004) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147447) (lf 122605479460884) (lf 8121147447) (lf 8121147447)) (node (lf 3506559) (lf 765703198936973324) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1188959098322862084) (lf 1008901984982138926) (lf 8707664924895688933396) (lf 1188959098322862084)) (node (lf 16174817455) (lf 900819991501651996) (lf 16174817455) (lf 16174817455)) (node (lf 16711950553) (lf 1080969471202066496) (lf 16711950553) (lf 16711950553)) (node (lf 8657969249) (lf 105015978426424) (lf 8657969249) (lf 8657969249))) (node (node (lf 1220629) (lf 117661167542358) (lf 8707745998485074772004) (lf 1220629)) (node (lf 138001394393267) (lf 1080966172666970156) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876131) (lf 1117010363385823316) (lf 1876131) (lf 1876131)) (node (lf 3408175) (lf 134155385585746) (lf 3408175) (lf 3408175))) (node (node (lf 103914386186389) (lf 7600761199080276983824) (lf 8707836073776157229098) (lf 103914386186389)) (node (lf 8486466157489772093634) (lf 927837186387722286) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788193594314358828) (lf 16375341064) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3490139) (lf 134152767078408) (lf 3490139) (lf 3490139))) (node (node (lf 29140078338053) (lf 8265006115321614434320) (lf 111063291723850) (lf 29140078338053)) (node (lf 63228026183699) (lf 1080983764853276724) (lf 63228026183699) (lf 63228026183699)) (node (lf 66527500640313) (lf 891802890870972452) (lf 66527500640313) (lf 66527500640313)) (node (lf 109964250185744) (lf 134151827439628) (lf 109964250185744) (lf 109964250185744))))) (node (node (node (node (lf 155655) (lf 89620667072540) (lf 12617318412) (lf 155655)) (node (lf 8486322024707295297670) (lf 981863889644453904) (lf 1062957271447568452) (lf 8486322024707295297670)) (node (lf 51133264076821) (lf 1117002670965456950) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315739) (lf 122608164323366) (lf 16846315739) (lf 16846315739))) (node (node (lf 9887580933094851559428) (lf 837769597188259894) (lf 1098987170662236180) (lf 9887580933094851559428)) (node (lf 31339638579221) (lf 8265069172313467502620) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057755) (lf 1008919579651211342) (lf 68725987057755) (lf 68725987057755)) (node (lf 3350935) (lf 129757338894444) (lf 3350935) (lf 3350935))) (node (node (lf 1237127) (lf 1080977173353726030) (lf 765703203097755686) (lf 1237127)) (node (lf 516143) (lf 113258019799084) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 9150593986731289870426) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 93461307031560) (lf 3350935) (lf 3350935))) (node (node (lf 778263) (lf 1116971880478507024) (lf 1098989371698790450) (lf 778263)) (node (lf 14698537163) (lf 100063880069172) (lf 14698537163) (lf 14698537163)) (node (lf 7584211049) (lf 111063492804620) (lf 7584211049) (lf 7584211049)) (node (lf 3309933) (lf 134155183292424) (lf 3309933) (lf 3309933)))) (node (node (node (lf 872488965) (lf 95668450738220) (lf 118754235842572) (lf 872488965)) (node (lf 1053937981793255562) (lf 9150666003643397701648) (lf 134154914955352) (lf 1053937981793255562)) (node (lf 103367511432038939215052822) (lf 8265006138411358617658) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1007727) (lf 1004410480452206634) (lf 1007727) (lf 1007727))) (node (node (lf 11745222791) (lf 1008908582051905594) (lf 846770199440212004) (lf 11745222791)) (node (lf 135801968418983) (lf 9150593952646429409308) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 1080983770759037018) (lf 778331) (lf 778331)) (node (lf 3293461) (lf 134155385471044) (lf 3293461) (lf 3293461))) (node (node (lf 118757994446996) (lf 1008923977362178134) (lf 1098993768940060710) (lf 118757994446996)) (node (lf 9445602264933595545760) (lf 123153624596524) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621357445551800420) (lf 81370235961352) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3227975) (lf 882795691481792520) (lf 3227975) (lf 3227975))) (node (node (lf 1826959) (lf 927820693310439440) (lf 8117450199120411656248) (lf 1826959)) (node (lf 1695823) (lf 105561438289972) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 860277698713649172) (lf 16309182643) (lf 16309182643)) (node (lf 3375485) (lf 801730896981164044) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1543577607) (lf 95668450787374) (lf 1098968478964285460) (lf 1543577607)) (node (lf 11745452175) (lf 900815593455075356) (lf 11745452175) (lf 11745452175)) (node (lf 66526963769431) (lf 963880284305670208) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023615) (lf 1004411580500721714) (lf 2023615) (lf 2023615))) (node (node (lf 5570224147) (lf 1008911880586788928) (lf 8707691955289546227748) (lf 5570224147)) (node (lf 16711622839) (lf 136347495333932) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 8855401038958056620110) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 111063493050442) (lf 3309861) (lf 3309861))) (node (node (lf 14698111123) (lf 123156242071648) (lf 990895283523780650) (lf 14698111123)) (node (lf 13490495621) (lf 8855274920576303972398) (lf 13490495621) (lf 13490495621)) (node (lf 16846250155) (lf 122608834625544) (lf 16846250155) (lf 16846250155)) (node (lf 3424597) (lf 103366038798344) (lf 3424597) (lf 3424597))) (node (node (lf 15100813457) (lf 7084387473004291375120) (lf 1099008063799394360) (lf 15100813457)) (node (lf 7583948817) (lf 117653516222516) (lf 7583948817) (lf 7583948817)) (node (lf 16712130775) (lf 134155385077780) (lf 16712130775) (lf 16712130775)) (node (lf 89619861700624) (lf 972868784883023884) (lf 89619861700624) (lf 89619861700624)))) (node (node (node (lf 1138699) (lf 95668451377198) (lf 7305739396888977145876) (lf 1138699)) (node (lf 16174817425) (lf 8855274910680699322396) (lf 16174817425) (lf 16174817425)) (node (lf 51133398278219) (lf 8265105220901695832128) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018081) (lf 1004411580903374904) (lf 17249018081) (lf 17249018081))) (node (node (lf 10182836931262867980292) (lf 131954818441328) (lf 8707755005684329529380) (lf 10182836931262867980292)) (node (lf 138001260109995) (lf 1008911876090232876) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 1117012562409111636) (lf 1990891) (lf 1990891)) (node (lf 3522863) (lf 1062972122102333528) (lf 3522863) (lf 3522863))) (node (node (lf 121508719763613) (lf 8264843985735028801552) (lf 1062942977796407338) (lf 121508719763613)) (node (lf 8486466157489704943750) (lf 1116988373153251374) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 90166329114636) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 118759872987144) (lf 3408225) (lf 3408225))) (node (node (lf 10773348923200854310916) (lf 927851484065415184) (lf 115461338234962) (lf 10773348923200854310916)) (node (lf 102158438020456222074355730) (lf 1117015860944044084) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872496543862660726840) (lf 909817291058266148) (lf 13872496543862660726840) (lf 13872496543862660726840)) (node (lf 107212048072720) (lf 134152364376076) (lf 107212048072720) (lf 107212048072720))))) (node (node (node (node (lf 1204357) (lf 109964250284060) (lf 990899676335603724) (lf 1204357)) (node (lf 1515685) (lf 79173159387152) (lf 1098989373040967750) (lf 1515685)) (node (lf 12544200349672429731860) (lf 1008906378532257846) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16846119099) (lf 1004418176765280294) (lf 16846119099) (lf 16846119099))) (node (node (lf 9887652997286160605188) (lf 107214598209590) (lf 1098999265290321940) (lf 9887652997286160605188)) (node (lf 1387139475112869924) (lf 1008892084881096732) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 68725718605853) (lf 117661166649428) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260681) (lf 909834883244310596) (lf 3260681) (lf 3260681))) (node (node (lf 14429642899) (lf 117660831105108) (lf 1098976176753754150) (lf 14429642899)) (node (lf 1564847) (lf 131948912214060) (lf 1564847) (lf 1564847)) (node (lf 7986815079) (lf 9150666047623862812768) (lf 7986815079) (lf 7986815079)) (node (lf 3473729) (lf 6979420168) (lf 3473729) (lf 3473729))) (node (node (lf 1319063) (lf 7084333429808762830864) (lf 134152364818482) (lf 1319063)) (node (lf 129207314800843) (lf 1008908577555300404) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952557) (lf 122610042732556) (lf 17248952557) (lf 17248952557)) (node (lf 3408241) (lf 738671705165299724) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1409392645) (lf 105564055535660) (lf 1062970465587003404) (lf 1409392645)) (node (lf 59926403964965) (lf 819740897712635932) (lf 134156257165416) (lf 59926403964965)) (node (lf 119311441649815) (lf 1117002671233892410) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457138689183988937637950) (lf 1004423674591936554) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1187857) (lf 1116999922454822970) (lf 8117333094534983532580) (lf 1187857)) (node (lf 9076653869361651925142) (lf 1116978477817331740) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 1117015866312949856) (lf 1827035) (lf 1827035)) (node (lf 3391773) (lf 1004423676470984774) (lf 3391773) (lf 3391773))) (node (node (lf 118759605141652) (lf 1008926174237950042) (lf 1099008062591434790) (lf 118759605141652)) (node (lf 680003) (lf 109962840145966) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 122606686879752) (lf 1925227) (lf 1925227)) (node (lf 3195211) (lf 90166933094408) (lf 3195211) (lf 3195211))) (node (node (lf 6509830173) (lf 1008885487811067920) (lf 7969885253729721565240) (lf 6509830173)) (node (lf 61028197556295) (lf 119860189937716) (lf 61028197556295) (lf 61028197556295)) (node (lf 16645005554) (lf 105015978131476) (lf 16645005554) (lf 16645005554)) (node (lf 3473789) (lf 891802890870751244) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4765048839) (lf 864786796906020910) (lf 6789167512429386874900) (lf 4765048839)) (node (lf 96218744414351) (lf 864776894657495068) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709622509769) (lf 1117002671636545600) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105473) (lf 1004423675128807474) (lf 2105473) (lf 2105473))) (node (node (lf 12013707411) (lf 1116998271643877440) (lf 909830489828311076) (lf 12013707411)) (node (lf 16711688377) (lf 100061195714604) (lf 16711688377) (lf 16711688377)) (node (lf 843843) (lf 9150593980134220103758) (lf 843843) (lf 843843)) (node (lf 3326247) (lf 1062972121162809418) (lf 3326247) (lf 3326247))) (node (node (lf 1286173) (lf 136350381604984) (lf 882798992432857130) (lf 1286173)) (node (lf 12027736550504384708614) (lf 8265006131814288850990) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930667) (lf 122610042732552) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408215) (lf 97863514603528) (lf 3408215) (lf 3408215))) (node (node (lf 319523) (lf 8855274904083629555728) (lf 1062957276816310340) (lf 319523)) (node (lf 184725470298128) (lf 136347495596084) (lf 184725470298128) (lf 184725470298128)) (node (lf 16577781975) (lf 1004396186398179364) (lf 16577781975) (lf 16577781975)) (node (lf 89619861766160) (lf 801734195516096524) (lf 89619861766160) (lf 89619861766160)))) (node (node (node (lf 2885902347) (lf 13422198819) (lf 882808890990297108) (lf 2885902347)) (node (lf 32439150206995) (lf 8265006121918684200988) (lf 32439150206995) (lf 32439150206995)) (node (lf 104576584825608357357895706) (lf 8265123235300205346880) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17248821441) (lf 1062972119954849848) (lf 17248821441) (lf 17248821441))) (node (node (lf 83418980840616371454885892) (lf 113255335444515) (lf 1098989370759266340) (lf 83418980840616371454885892)) (node (lf 9224227824150619963546) (lf 113263120072748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990819) (lf 123153624596564) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 122610311299164) (lf 3359031) (lf 3359031))) (node (node (lf 8117414157133615939732) (lf 783705503087034384) (lf 7305739413381651562546) (lf 8117414157133615939732)) (node (lf 13490503876) (lf 9150548926545760272430) (lf 13490503876) (lf 13490503876)) (node (lf 16175194347) (lf 122606955347980) (lf 16175194347) (lf 16175194347)) (node (lf 3539297) (lf 16376102920) (lf 3539297) (lf 3539297))) (node (node (lf 125355399856260) (lf 1008916277358231568) (lf 134154915643480) (lf 125355399856260)) (node (lf 1089990970954113218) (lf 136347764326452) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 141303956283577) (lf 990896932388569124) (lf 141303956283577) (lf 141303956283577)) (node (lf 981891930814890000) (lf 909828284765110284) (lf 981891930814890000) (lf 981891930814890000))))) (node (node (node (node (lf 1204359) (lf 981874339434151964) (lf 909835981346619404) (lf 1204359)) (node (lf 58827831894059) (lf 9150548910053085855760) (lf 1098993771355979850) (lf 58827831894059)) (node (lf 48934106587207) (lf 8043744286519220420662) (lf 48934106587207) (lf 48934106587207)) (node (lf 1711438235534573660) (lf 1062972118746890278) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 5301739535) (lf 864793393975787578) (lf 6272640672762163413028) (lf 5301739535)) (node (lf 30239992635415) (lf 8265105201110486532124) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718556701) (lf 136352864600148) (lf 68725718556701) (lf 68725718556701)) (node (lf 3195149) (lf 1004423676336767044) (lf 3195149) (lf 3195149))) (node (node (lf 12416376981) (lf 123158389325908) (lf 1098979475288686630) (lf 12416376981)) (node (lf 11806492703664705568800) (lf 1080981565829988396) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 122606687084582) (lf 16040911047) (lf 16040911047)) (node (lf 3178821) (lf 801722100888010760) (lf 3178821) (lf 3178821))) (node (node (lf 1269911) (lf 8264925050528321617936) (lf 909830491170488376) (lf 1269911)) (node (lf 15906611403) (lf 109964048203828) (lf 15906611403) (lf 15906611403)) (node (lf 16577896691) (lf 6980100108) (lf 16577896691) (lf 16577896691)) (node (lf 3252619) (lf 103364025286668) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 117660831105068) (lf 134156257165324) (lf 4630683653)) (node (lf 1351139264859291684) (lf 85767544471580) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 9076798002144061571270) (lf 8265105217603160948794) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105567) (lf 1062972119015325738) (lf 2105567) (lf 2105567))) (node (node (lf 2214731789) (lf 109964250579008) (lf 846774597486788644) (lf 2214731789)) (node (lf 35737953558581) (lf 1080959575597105196) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321753) (lf 136352864632952) (lf 6510321753) (lf 6510321753)) (node (lf 3359007) (lf 134153707708486) (lf 3359007) (lf 3359007))) (node (node (lf 6107144219) (lf 1117012567442522202) (lf 846777896424374314) (lf 6107144219)) (node (lf 1728707) (lf 1116988373152989230) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 122607492284424) (lf 7181262891) (lf 7181262891)) (node (lf 3211601) (lf 103365233393672) (lf 3211601) (lf 3211601))) (node (node (lf 1319069) (lf 7084369458605781860368) (lf 1098993770148020280) (lf 1319069)) (node (lf 131405532684431) (lf 13422788660) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023543) (lf 1004413777510744084) (lf 2023543) (lf 2023543)) (node (lf 3383707) (lf 990882084149297164) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355901063) (lf 107214061338670) (lf 1098971777499217940) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 981870486713958428) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564384969) (lf 8855365002464456196160) (lf 14564384969) (lf 14564384969)) (node (lf 8658067521) (lf 1062947375842844722) (lf 8658067521) (lf 8658067521))) (node (node (lf 12013756563) (lf 113263120769102) (lf 103365099716644) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 864793387331960876) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892581) (lf 1117005965608026190) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 122609640210514) (lf 3391789) (lf 3391789))) (node (node (lf 10478164982626875818004) (lf 702640710196887568) (lf 8707755008982864412714) (lf 10478164982626875818004)) (node (lf 127008023060679) (lf 1008916279371497518) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792429613) (lf 14966128648) (lf 68726792429613) (lf 68726792429613)) (node (lf 3277145) (lf 909828284765110280) (lf 3277145) (lf 3277145))) (node (node (lf 1368227) (lf 7600923328666862616592) (lf 1062958376327938118) (lf 1368227)) (node (lf 63227757764691) (lf 1080981565829988404) (lf 63227757764691) (lf 63227757764691)) (node (lf 2039929) (lf 105015978262564) (lf 2039929) (lf 2039929)) (node (lf 878304191582781456) (lf 891806189405683724) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 13624270987) (lf 117660831105076) (lf 103364025974804) (lf 13624270987)) (node (lf 133603213631667) (lf 109961632448540) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733373595) (lf 9150593972437638709312) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 108864470483014) (lf 3195139) (lf 3195139))) (node (node (lf 85771907383428) (lf 981897979403911246) (lf 1098997067340775460) (lf 85771907383428)) (node (lf 12886450362) (lf 123158724870188) (lf 12886450362) (lf 12886450362)) (node (lf 7047258181) (lf 8265123247394833252438) (lf 7047258181) (lf 7047258181)) (node (lf 3522871) (lf 129755190755432) (lf 3522871) (lf 3522871))) (node (node (lf 270363) (lf 864770297587662864) (lf 882808893003563058) (lf 270363)) (node (lf 1663051) (lf 9150666020136072118318) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 12819333132) (lf 16040943823) (lf 16040943823)) (node (lf 3342691) (lf 134153706717192) (lf 3342691) (lf 3342691))) (node (node (lf 10847144907794593103878) (lf 927820693713305616) (lf 129754989428840) (lf 10847144907794593103878)) (node (lf 8929206034056095482002) (lf 8265006136212335362102) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1121531563521802424) (lf 122606553202724) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 1080953530431176720) (lf 1062950674377408524) (lf 1080953530431176720) (lf 1080953530431176720)))))) (node (node (node (node (node (lf 155653) (lf 107212853051420) (lf 115461338054668) (lf 155653)) (node (lf 12282290311) (lf 9150512881256066826256) (lf 1098993770953326660) (lf 12282290311)) (node (lf 51132995624981) (lf 981894682144096310) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615707) (lf 1004396186532397094) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944059559941) (lf 136352529055796) (lf 8707745989688981749780) (lf 15944059559941)) (node (lf 1089973376418857106) (lf 1117002669220626460) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956382669815962) (lf 113263120121934) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293443) (lf 14966816872) (lf 3293443) (lf 3293443))) (node (node (lf 5838921751) (lf 1008919579315667022) (lf 1099008062457217060) (lf 5838921751)) (node (lf 532543) (lf 1008919572671741996) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 1008923972597448790) (lf 16443613413) (lf 16443613413)) (node (lf 3473723) (lf 134156258107500) (lf 3473723) (lf 3473723))) (node (node (lf 221199) (lf 981863889644126224) (lf 1098986073163857970) (lf 221199)) (node (lf 12175256455500754599946) (lf 100061195714612) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974385) (lf 108856349286412) (lf 1974385) (lf 1974385)) (node (lf 3178861) (lf 118754235842568) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1597587) (lf 1116999920441557020) (lf 115455700910092) (lf 1597587)) (node (lf 129205167022219) (lf 8855446040869469945872) (lf 134154512302162) (lf 129205167022219)) (node (lf 103367511432038939215151174) (lf 1008906380411404342) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1056887) (lf 105015978311722) (lf 1056887) (lf 1056887))) (node (node (lf 13892722831) (lf 107214866645050) (lf 1098969579549671460) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 9150566931048665137180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123160135155868) (lf 1117010368754810966) (lf 123160135155868) (lf 123160135155868)) (node (lf 3178773) (lf 1062972120760156228) (lf 3178773) (lf 3178773))) (node (node (lf 14564139157) (lf 10939760724) (lf 134153036415014) (lf 14564139157)) (node (lf 17248559293) (lf 119855089664044) (lf 17248559293) (lf 17248559293)) (node (lf 1108016365720617126) (lf 12817891336) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342661) (lf 765702099425329160) (lf 3342661) (lf 3342661))) (node (node (lf 1564823) (lf 837748699420852240) (lf 1062952878501363768) (lf 1564823)) (node (lf 15839494346) (lf 1008911876090232884) (lf 15839494346) (lf 15839494346)) (node (lf 16577880243) (lf 16376127500) (lf 16577880243) (lf 16577880243)) (node (lf 3539321) (lf 134150350864396) (lf 3539321) (lf 3539321)))) (node (node (node (lf 107763146588293) (lf 136350381572140) (lf 7305649324896429572116) (lf 107763146588293)) (node (lf 11142328850567594819598) (lf 1116978477548273692) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1777753) (lf 1080966173472718906) (lf 1777753) (lf 1777753)) (node (lf 2056383) (lf 122608164421682) (lf 2056383) (lf 2056383))) (node (node (lf 1543675923) (lf 963877535526600768) (lf 7969822192339821985828) (lf 1543675923)) (node (lf 12953526455) (lf 5637570604) (lf 12953526455) (lf 12953526455)) (node (lf 9445746397716005191840) (lf 1117005965339295822) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195173) (lf 1004421477716131914) (lf 3195173) (lf 3195173))) (node (node (lf 12550643867) (lf 1080987063388209219) (lf 1098979475557122090) (lf 12550643867)) (node (lf 11953940565910645915652) (lf 900822191732899886) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943819) (lf 107764957872136) (lf 16040943819) (lf 16040943819)) (node (lf 3277139) (lf 93465468026888) (lf 3277139) (lf 3277139))) (node (node (lf 1581217) (lf 8855256889685120040976) (lf 1098999267706241080) (lf 1581217)) (node (lf 8781650092016033906830) (lf 1080977167783411764) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 1062930883168428052) (lf 7986667575) (lf 7986667575)) (node (lf 3539327) (lf 828753594659684364) (lf 3539327) (lf 3539327)))) (node (node (node (lf 145136138895364) (lf 1008913530592428078) (lf 1098976175545794580) (lf 145136138895364)) (node (lf 1581201) (lf 819740899725983772) (lf 1581201) (lf 1581201)) (node (lf 16711885001) (lf 1116998268757901376) (lf 16711885001) (lf 16711885001)) (node (lf 8657969217) (lf 122608164470840) (lf 8657969217) (lf 8657969217))) (node (node (lf 46732801122323) (lf 119860190797914) (lf 1098986072224333860) (lf 46732801122323)) (node (lf 103916399583387) (lf 109964048203820) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925351) (lf 117656066375764) (lf 1925351) (lf 1925351)) (node (lf 3440943) (lf 1004423677678944344) (lf 3440943) (lf 3440943))) (node (node (lf 121506572230805) (lf 702640712344371216) (lf 990885383489945642) (lf 121506572230805)) (node (lf 7896134315035445444742) (lf 963865983540953134) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175177963) (lf 16376389640) (lf 16175177963) (lf 16175177963)) (node (lf 3539291) (lf 107764756545544) (lf 3539291) (lf 3539291))) (node (node (lf 55528894341157) (lf 8855301925681393827856) (lf 1062960575351193674) (lf 55528894341157)) (node (lf 102157552558725185994768402) (lf 1117012562409111604) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872528070710259417176) (lf 891817740586237988) (lf 13872528070710259417176) (lf 13872528070710259417176)) (node (lf 927831143100301328) (lf 103366038798348) (lf 927831143100301328) (lf 927831143100301328))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837759151358033948) (lf 129754989428748) (lf 77978150488493595035746308)) (node (lf 1368229) (lf 1008885487811330064) (lf 134153572778052) (lf 1368229)) (node (lf 48933972254741) (lf 927841584434233398) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315707) (lf 1004410480183771174) (lf 16846315707) (lf 16846315707))) (node (node (lf 9887652990688889487364) (lf 864791194952532022) (lf 1098989369685524500) (lf 9887652990688889487364)) (node (lf 29140480991253) (lf 8855364982673246896156) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332555816989) (lf 1080977173689270350) (lf 53332555816989) (lf 53332555816989)) (node (lf 3178761) (lf 16376389820) (lf 3178761) (lf 3178761))) (node (node (lf 1499287) (lf 1117005970372755534) (lf 8707628905994274553894) (lf 1499287)) (node (lf 1581247) (lf 117653516222508) (lf 1581247) (lf 1581247)) (node (lf 16443547813) (lf 1008926171620704346) (lf 16443547813) (lf 16443547813)) (node (lf 3375425) (lf 101158827950088) (lf 3375425) (lf 3375425))) (node (node (lf 516111) (lf 79173159059472) (lf 1098997068280299570) (lf 516111)) (node (lf 15772278987) (lf 864793387331960884) (lf 15772278987) (lf 15772278987)) (node (lf 7584194665) (lf 122609103093772) (lf 7584194665) (lf 7584194665)) (node (lf 3342701) (lf 129749620686856) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1409359877) (lf 10939170860) (lf 1062968266563715084) (lf 1409359877)) (node (lf 1053944578863022218) (lf 1080943083728535568) (lf 1099008065946878040) (lf 1053944578863022218)) (node (lf 119311441748167) (lf 109963645714490) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007711) (lf 891817740988891178) (lf 1007711) (lf 1007711))) (node (node (lf 13892706439) (lf 1008913531397734458) (lf 7231889378995314442276) (lf 13892706439)) (node (lf 135801968320663) (lf 1008892086760243228) (lf 135801968320663) (lf 135801968320663)) (node (lf 778327) (lf 1117012567778066522) (lf 778327) (lf 778327)) (node (lf 3326229) (lf 1004413780866187334) (lf 3326229) (lf 3326229))) (node (node (lf 972878685320429716) (lf 1080981571400237142) (lf 1098997067474993190) (lf 972878685320429716)) (node (lf 565315) (lf 1117024657037197356) (lf 565315) (lf 565315)) (node (lf 1621361843598311524) (lf 122605478772744) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3293511) (lf 891802890870751240) (lf 3293511) (lf 3293511))) (node (node (lf 8191210140627507527822) (lf 79170474770448) (lf 882806689014251576) (lf 8191210140627507527822)) (node (lf 5302214727) (lf 113263120072756) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056519836713138) (lf 1004392886789505044) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3391869) (lf 828752495148040204) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2617319431) (lf 819750800632234030) (lf 6789149498030877360148) (lf 2617319431)) (node (lf 16040452267) (lf 783712102706954268) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 981894682815184960) (lf 66526963769429) (lf 66526963769429)) (node (lf 1958111) (lf 909832140035276850) (lf 1958111) (lf 1958111))) (node (node (lf 5570453523) (lf 1008913531800387648) (lf 1098979475154468900) (lf 5570453523)) (node (lf 16711622839) (lf 8321925164) (lf 16711622839) (lf 16711622839)) (node (lf 876645) (lf 8265123242996786741326) (lf 876645) (lf 876645)) (node (lf 3326245) (lf 111057654505546) (lf 3326245) (lf 3326245))) (node (node (lf 12550627467) (lf 123158389555296) (lf 103365502369834) (lf 12550627467)) (node (lf 1026930679425286276) (lf 837765196524503086) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15772246187) (lf 111063492804616) (lf 15772246187) (lf 15772246187)) (node (lf 3490133) (lf 891810587452260360) (lf 3490133) (lf 3490133))) (node (node (lf 15101075617) (lf 900822189719633936) (lf 972885284268736580) (lf 15101075617)) (node (lf 7584096273) (lf 119852807913524) (lf 7584096273) (lf 7584096273)) (node (lf 16712130743) (lf 860278799299035172) (lf 16712130743) (lf 16712130743)) (node (lf 79169333854224) (lf 91266444738572) (lf 79169333854224) (lf 79169333854224)))) (node (node (node (lf 2885787659) (lf 102265520603188) (lf 828743702276407316) (lf 2885787659)) (node (lf 131954281660560) (lf 900825489059872796) (lf 131954281660560) (lf 131954281660560)) (node (lf 104576584825608357357961290) (lf 8855401031261475225664) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249018049) (lf 1004413779926663224) (lf 17249018049) (lf 17249018049))) (node (node (lf 10182981046450943836164) (lf 131954818703472) (lf 1098987171735978020) (lf 10182981046450943836164)) (node (lf 7010609527555859234970) (lf 1080969471201902636) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925315) (lf 119855089664084) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 134154914824255) (lf 3162419) (lf 3162419))) (node (node (lf 121508719730837) (lf 8855139796094808195088) (lf 134151827947562) (lf 121508719730837)) (node (lf 119310502125765) (lf 95665833803822) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584211023) (lf 122606552645644) (lf 7584211023) (lf 7584211023)) (node (lf 3440993) (lf 120958896275464) (lf 3440993) (lf 3440993))) (node (node (lf 10773348927598900822020) (lf 109960827142160) (lf 134154512990290) (lf 10773348927598900822020)) (node (lf 120410953375891) (lf 123153624596532) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775554777) (lf 1004413778584485924) (lf 136905775554777) (lf 136905775554777)) (node (lf 963859940119330832) (lf 103366441500684) (lf 963859940119330832) (lf 963859940119330832))))) (node (node (node (node (lf 1335429) (lf 927831143905607708) (lf 107759119400972) (lf 1335429)) (node (lf 12349391012) (lf 8043744265628499492880) (lf 1098993771087544390) (lf 12349391012)) (node (lf 12544200348022960848916) (lf 1080963973643927606) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1130536563082215610) (lf 1004421475300212774) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1171471) (lf 963877534855512118) (lf 1062930883168501780) (lf 1171471)) (node (lf 1387139475112869908) (lf 1080949679992766492) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 68725987057749) (lf 119860189937748) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293449) (lf 945863680263340100) (lf 3293449) (lf 3293449))) (node (node (lf 12282159239) (lf 119857706909780) (lf 846777896155938854) (lf 12282159239)) (node (lf 1581121) (lf 136347495596076) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 1080987064193646688) (lf 7047274567) (lf 7047274567)) (node (lf 3506497) (lf 129749619933192) (lf 3506497) (lf 3506497))) (node (node (lf 1319055) (lf 900815592649768976) (lf 1099008063396741170) (lf 1319055)) (node (lf 8634058124478159274122) (lf 1080966172666970164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541484) (lf 120959097602060) (lf 140753663541484) (lf 140753663541484)) (node (lf 3441009) (lf 747678904554258444) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483134469) (lf 107215269134380) (lf 134155183292428) (lf 2483134469)) (node (lf 59926403964941) (lf 864776894657429532) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804116164807) (lf 8855364999165921312826) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105595) (lf 105014769811498) (lf 2105595) (lf 2105595))) (node (node (lf 1140973581) (lf 102265521143866) (lf 765702103586127908) (lf 1140973581)) (node (lf 9076653869361651826838) (lf 837765192095219756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 123158725099616) (lf 1827031) (lf 1827031)) (node (lf 3440925) (lf 108864469794886) (lf 3440925) (lf 3440925))) (node (node (lf 1269787) (lf 1008926176385433690) (lf 846774597889441834) (lf 1269787)) (node (lf 1614019) (lf 95663149187118) (lf 1614019) (lf 1614019)) (node (lf 8255283307) (lf 105014769303560) (lf 8255283307) (lf 8255283307)) (node (lf 3244363) (lf 1062939679260966920) (lf 3244363) (lf 3244363))) (node (node (lf 4362346513) (lf 1080943082922737680) (lf 8707755016679445807160) (lf 4362346513)) (node (lf 131405532717255) (lf 123158724870196) (lf 131405532717255) (lf 131405532717255)) (node (lf 136355885498596) (lf 122608164175892) (lf 136355885498596) (lf 136355885498596)) (node (lf 3506557) (lf 909817289648668684) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11208351879) (lf 878307492130979886) (lf 846770198366470164) (lf 11208351879)) (node (lf 131403384971431) (lf 109961632186396) (lf 131403384971431) (lf 131403384971431)) (node (lf 136904298930391) (lf 109964048695360) (lf 136904298930391) (lf 136904298930391)) (node (lf 8658067577) (lf 105015306682418) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161191059) (lf 1116999922857476160) (lf 945859286847340580) (lf 14161191059)) (node (lf 2039993) (lf 1008906378532012076) (lf 2039993) (lf 2039993)) (node (lf 843811) (lf 1008919574550937678) (lf 843811) (lf 843811)) (node (lf 3162411) (lf 134155385520202) (lf 3162411) (lf 3162411))) (node (node (lf 51129237020685) (lf 136352529088632) (lf 8707746001783609655338) (lf 51129237020685)) (node (lf 118211393167559) (lf 109962840408110) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930661) (lf 120959097602056) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424599) (lf 134152364376072) (lf 3424599) (lf 3424599))) (node (node (lf 352291) (lf 9150422809263519252496) (lf 134153573466180) (lf 352291)) (node (lf 184725470445584) (lf 8322187316) (lf 184725470445584) (lf 184725470445584)) (node (lf 16577781943) (lf 1004400584444756004) (lf 16577781943) (lf 16577781943)) (node (lf 79169333919760) (lf 828755793682972684) (lf 79169333919760) (lf 79169333919760)))) (node (node (node (lf 5033385995) (lf 13423370292) (lf 891816090245054484) (lf 5033385995)) (node (lf 92487031301390908245950482) (lf 8855301932278463594524) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733439179) (lf 8855419045659984740416) (lf 121510733439179) (lf 121510733439179)) (node (lf 1157561459784024256) (lf 134155385372728) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10182981059645553156100) (lf 113260637093966) (lf 1098993768805842980) (lf 10182981059645553156100)) (node (lf 9224227823600260169882) (lf 13422460972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 1117024657037197396) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408183) (lf 1062970465587028060) (lf 3408183) (lf 3408183))) (node (node (lf 990895282853224602) (lf 79168327221264) (lf 828760194950823986) (lf 990895282853224602)) (node (lf 118760746303684) (lf 8855446057362144362542) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194343) (lf 105015306240012) (lf 16175194343) (lf 16175194343)) (node (lf 3162467) (lf 1062957271447273480) (lf 3162467) (lf 3162467))) (node (node (lf 1368103) (lf 1080973871396290576) (lf 120958896373852) (lf 1368103)) (node (lf 981902380672499858) (lf 8855274924974350483510) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905641107641) (lf 1004423674189283364) (lf 136905641107641) (lf 136905641107641)) (node (lf 1008885487810928656) (lf 972878680487821324) (lf 1008885487810928656) (lf 1008885487810928656))))) (node (node (node (node (lf 1335431) (lf 981891931620196380) (lf 1062958370958917644) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 963849493416689680) (lf 1098997069890912330) (lf 90068884478223274941366282)) (node (lf 48934106587159) (lf 8265105215404137693238) (lf 48934106587159) (lf 48934106587159)) (node (lf 14020102025499227553884) (lf 134153237741606) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5301985295) (lf 878307492936286266) (lf 846768000416923684) (lf 5301985295)) (node (lf 65424633159703) (lf 8855401011470265925660) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305051) (lf 13422788692) (lf 15101305051) (lf 15101305051)) (node (lf 3244301) (lf 107764958167108) (lf 3244301) (lf 3244301))) (node (node (lf 14563860629) (lf 131952334995540) (lf 882808892198256678) (lf 14563860629)) (node (lf 1441222253865320480) (lf 1117010363385823276) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040911015) (lf 105015306608690) (lf 16040911015) (lf 16040911015)) (node (lf 3195205) (lf 828743699054886920) (lf 3195205) (lf 3195205))) (node (node (lf 1269903) (lf 8855220860888101011472) (lf 945859288189517880) (lf 1269903)) (node (lf 15906611397) (lf 927847081589604404) (lf 15906611397) (lf 15906611397)) (node (lf 16846332147) (lf 14966128652) (lf 16846332147) (lf 16846332147)) (node (lf 3375481) (lf 882786895388639244) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630814725) (lf 119857706909740) (lf 6272631656766815633428) (lf 4630814725)) (node (lf 1351139264859291660) (lf 963856087935975452) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 8191327264458147414166) (lf 8855401027962940342330) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105535) (lf 134153237774378) (lf 2105535) (lf 2105535))) (node (node (lf 2214731785) (lf 927847087293972544) (lf 801730900605157412) (lf 2214731785)) (node (lf 66524279136309) (lf 1116988373152940076) (lf 66524279136309) (lf 66524279136309)) (node (lf 106390194929471084095537184) (lf 963883575726997582) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3408159) (lf 134155385487430) (lf 3408159) (lf 3408159))) (node (node (lf 3959644179) (lf 119857707188314) (lf 7231952432688632627242) (lf 3959644179)) (node (lf 1613893) (lf 95665833541678) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 105015708942344) (lf 16040960235) (lf 16040960235)) (node (lf 3244369) (lf 1062940778772611080) (lf 3244369) (lf 3244369))) (node (node (lf 10805813393) (lf 900819990696345616) (lf 8117540271112959230008) (lf 10805813393)) (node (lf 1071978770998051014) (lf 113255335444532) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147507) (lf 1004418175557320724) (lf 8121147507) (lf 8121147507)) (node (lf 3408255) (lf 90166933094412) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13356032135) (lf 963877534318641198) (lf 846774596413046804) (lf 13356032135)) (node (lf 1581231) (lf 1008892084880834588) (lf 1581231) (lf 1581231)) (node (lf 16711885015) (lf 927847084676726848) (lf 16711885015) (lf 16711885015)) (node (lf 8658034801) (lf 1062972119552196658) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161240211) (lf 113263121031246) (lf 1062952877159186468) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 109963645501484) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925349) (lf 981902372551442516) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 1062964968028889170) (lf 3457325) (lf 3457325))) (node (node (lf 10478164982626875817996) (lf 6862891436130552741904) (lf 909820590197129258) (lf 10478164982626875817996)) (node (lf 118210990497927) (lf 1080973873409556526) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429788193594314408036) (lf 129755190755336) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359067) (lf 972878680487821320) (lf 3359067) (lf 3359067))) (node (node (lf 1400995) (lf 864770298930003984) (lf 134153707683910) (lf 1400995)) (node (lf 47834460741651) (lf 1117010363385823284) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528440295513) (lf 122608164306980) (lf 66528440295513) (lf 66528440295513)) (node (lf 864780748316999696) (lf 972870983906312204) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 11476885643) (lf 119857706909748) (lf 1062952876085444628) (lf 11476885643)) (node (lf 133602945163411) (lf 963880281889751068) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675210) (lf 1008911877969543232) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3219847) (lf 115461540249682) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 981897981551394894) (lf 8707854084876131860516) (lf 1237015)) (node (lf 105565801365660) (lf 131954818023468) (lf 105565801365660) (lf 105565801365660)) (node (lf 7047258149) (lf 9150566962934502342742) (lf 7047258149) (lf 7047258149)) (node (lf 3326265) (lf 129757338239080) (lf 3326265) (lf 3326265))) (node (node (lf 270359) (lf 109960826814480) (lf 990895284060651570) (lf 270359)) (node (lf 50033081278475) (lf 1080959576402952238) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943791) (lf 14966816780) (lf 16040943791) (lf 16040943791)) (node (lf 3178857) (lf 111057654333448) (lf 3178857) (lf 3178857))) (node (node (lf 10847144912192639614982) (lf 7896134284241535614992) (lf 16376103016) (lf 10847144912192639614982)) (node (lf 51133264076883) (lf 8855301946572114755638) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153058410315055288) (lf 1062954526426628132) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 1116982327450206224) (lf 134152767078412) (lf 1116982327450206224) (lf 1116982327450206224)))))) (node (node (node (node (node (lf 548869) (lf 783715955829489692) (lf 118759872987148) (lf 548869)) (node (lf 15503646887) (lf 927820696397660176) (lf 1098997069488259140) (lf 15503646887)) (node (lf 46734814781461) (lf 1008916279908368438) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 1004400584578973734) (lf 8389615675) (lf 8389615675))) (node (node (lf 24740957921293) (lf 10939760692) (lf 1098986071150592020) (lf 24740957921293)) (node (lf 8929061901273685835922) (lf 109961632776220) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810525) (lf 963883583377424462) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 129755191410796) (lf 3318163) (lf 3318163))) (node (node (lf 10256777044238822162438) (lf 1080977167783411747) (lf 6789167522324991524902) (lf 10256777044238822162438)) (node (lf 516155) (lf 1080977167783411756) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 9150666042126304673878) (lf 15906676933) (lf 15906676933)) (node (lf 3506491) (lf 81365202731016) (lf 3506491) (lf 3506491))) (node (node (lf 778267) (lf 1008885487811002384) (lf 7969885250431186681906) (lf 778267)) (node (lf 12175328513094792527882) (lf 1008906378532012084) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856946281) (lf 108864469516300) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195245) (lf 1062968266563715080) (lf 3195245) (lf 3195245)))) (node (node (node (lf 7158066364012550996100) (lf 89620667662364) (lf 134154512121868) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 9150593946049359642640) (lf 1099008065544224850) (lf 837765199679471754)) (node (lf 103366625961301253300994070) (lf 9150666024534118629430) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1056863) (lf 122608164356138) (lf 1056863) (lf 1056863))) (node (node (lf 11745222795) (lf 981886984287633466) (lf 6567806592340562624548) (lf 11745222795)) (node (lf 101717107957927) (lf 981870488995971100) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 117661166960726) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 134153572483135) (lf 3195157) (lf 3195157))) (node (node (lf 14564139169) (lf 13087244372) (lf 1098986072358551590) (lf 14564139169)) (node (lf 17248559289) (lf 1080987063388209196) (lf 17248559289) (lf 17248559289)) (node (lf 66528037642341) (lf 14965374984) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162439) (lf 828752495148040200) (lf 3162439) (lf 3162439))) (node (node (lf 1826967) (lf 864770297587728400) (lf 134153036562488) (lf 1826967)) (node (lf 129757137682628) (lf 1080969471201902644) (lf 129757137682628) (lf 129757137682628)) (node (lf 16846315731) (lf 16375341068) (lf 16846315731) (lf 16846315731)) (node (lf 3187075) (lf 747687700647411724) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 136352529055788) (lf 8117306064141126238228) (lf 1105927)) (node (lf 91277957943849737030778894) (lf 85770228826140) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332287348821) (lf 927851487286640704) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023663) (lf 882810542271004722) (lf 2023663) (lf 2023663))) (node (node (lf 3422724115) (lf 981890282822516800) (lf 8117396144929766834212) (lf 3422724115)) (node (lf 136902151184567) (lf 123151745187884) (lf 136902151184567) (lf 136902151184567)) (node (lf 1153045214564941984) (lf 113258019848270) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227941) (lf 990902981514461258) (lf 3227941) (lf 3227941))) (node (node (lf 14698127515) (lf 1080987068958376032) (lf 882808892466692138) (lf 14698127515)) (node (lf 11953940565910645915652) (lf 8043618181331607306286) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943787) (lf 122608700391432) (lf 16040943787) (lf 16040943787)) (node (lf 3375445) (lf 1062942977795899400) (lf 3375445) (lf 3375445))) (node (node (lf 1843361) (lf 9150404794865009737744) (lf 1062950674377801784) (lf 1843361)) (node (lf 7584096335) (lf 1117005965339246644) (lf 7584096335) (lf 7584096335)) (node (lf 16712130803) (lf 1062972117538930708) (lf 16712130803) (lf 16712130803)) (node (lf 10939293740) (lf 103365233393676) (lf 10939293740) (lf 10939293740)))) (node (node (node (lf 145136608681990) (lf 1080971124630487086) (lf 846777894947979284) (lf 145136608681990)) (node (lf 1974465) (lf 8855256896282189807644) (lf 1974465) (lf 1974465)) (node (lf 1117015867454570696) (lf 105561438453824) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8657838145) (lf 882810542673657912) (lf 8657838145) (lf 8657838145))) (node (node (lf 46731190509573) (lf 123158725419104) (lf 7453376408669798318116) (lf 46731190509573)) (node (lf 138001394393259) (lf 927847081589604396) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990887) (lf 1008926169741606996) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 122610042863704) (lf 3457327) (lf 3457327))) (node (node (lf 121508719730843) (lf 7895909104260166680592) (lf 8707854088174666743850) (lf 121508719730843)) (node (lf 8486430125394151096454) (lf 1008901980485746734) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177957) (lf 122605478772748) (lf 16175177957) (lf 16175177957)) (node (lf 3318163) (lf 111063291478024) (lf 3318163) (lf 3318163))) (node (node (lf 10773132750418740527108) (lf 9150449830861283524624) (lf 134153976119370) (lf 10773132750418740527108)) (node (lf 102158438002440724053245970) (lf 119855089664052) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259417144) (lf 1004411579561197604) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 89619862028304) (lf 97863514603532) (lf 89619862028304) (lf 89619862028304))))) (node (node (node (node (lf 1106053) (lf 864780749122306076) (lf 16376102924) (lf 1106053)) (node (lf 12416508069) (lf 1080943082922999824) (lf 1099008064604700740) (lf 12416508069)) (node (lf 51132995510293) (lf 7896134305132256542774) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250203) (lf 1004411579695415334) (lf 16846250203) (lf 16846250203))) (node (node (lf 9887652997286160605194) (lf 878307492667850806) (lf 1098993767732101140) (lf 9887652997286160605194)) (node (lf 31339638464533) (lf 963856087936303132) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718605909) (lf 1117005970708299854) (lf 68725718605909) (lf 68725718605909)) (node (lf 3211529) (lf 891820491177246788) (lf 3211529) (lf 3211529))) (node (node (lf 1761431) (lf 113260637421646) (lf 1098971778707177510) (lf 1761431)) (node (lf 1564859) (lf 119852807913516) (lf 1564859) (lf 1564859)) (node (lf 15369543845) (lf 1080983765658763354) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 12616564744) (lf 3408193) (lf 3408193))) (node (node (lf 86441664369572614215221262) (lf 783705503489703952) (lf 1098999267303587890) (lf 86441664369572614215221262)) (node (lf 13893197963) (lf 109963645501492) (lf 13893197963) (lf 13893197963)) (node (lf 13577380161132323242088) (lf 115461539381260) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3285391) (lf 16375414792) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 100066497314860) (lf 134154914824204) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 1116971880747565072) (lf 1062970465587101788) (lf 8633913991695749628042)) (node (lf 135804250415315) (lf 1008916280176803898) (lf 135804250415315) (lf 135804250415315)) (node (lf 974959) (lf 909832139498405930) (lf 974959) (lf 974959))) (node (node (lf 13892968591) (lf 1080971125435793466) (lf 7305676355290286866468) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 9150666010240467468316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 119860190216282) (lf 778319) (lf 778319)) (node (lf 3227927) (lf 1004418178912763974) (lf 3227927) (lf 3227927))) (node (node (lf 118759605059732) (lf 1117010368419266646) (lf 1062940778773151782) (lf 118759605059732)) (node (lf 581699) (lf 131949717749804) (lf 581699) (lf 581699)) (node (lf 1621361844068098150) (lf 105014366601224) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3342663) (lf 945846087204503560) (lf 3342663) (lf 3342663))) (node (node (lf 2214830097) (lf 963849490866274320) (lf 8707746009480191049784) (lf 2214830097)) (node (lf 5302214671) (lf 13422460980) (lf 5302214671) (lf 5302214671)) (node (lf 136355885498596) (lf 1004393986301149204) (lf 136355885498596) (lf 136355885498596)) (node (lf 3416479) (lf 103365099159564) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764803079) (lf 878301994572759086) (lf 846767999343181844) (lf 4764803079)) (node (lf 11745419407) (lf 8264925057125391384604) (lf 11745419407) (lf 11745419407)) (node (lf 1549291054346977364) (lf 1008916280579457088) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1958079) (lf 1004421476105519154) (lf 1958079) (lf 1958079))) (node (node (lf 10134659219) (lf 1080969474624847936) (lf 882808892064038948) (lf 10134659219)) (node (lf 1581241) (lf 864791188308672556) (lf 1581241) (lf 1581241)) (node (lf 876647) (lf 8855419053356566134862) (lf 876647) (lf 876647)) (node (lf 3162407) (lf 122609103339594) (lf 3162407) (lf 3162407))) (node (node (lf 14698111115) (lf 1117024662070427760) (lf 1062952877561839658) (lf 14698111115)) (node (lf 1630279) (lf 900825490267832366) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 122609103093768) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539285) (lf 945853783786012680) (lf 3539285) (lf 3539285))) (node (node (lf 1335331) (lf 837748701165731856) (lf 990899682778251332) (lf 1335331)) (node (lf 184725470445646) (lf 123151745450036) (lf 184725470445646) (lf 184725470445646)) (node (lf 16577880279) (lf 1004393987374891044) (lf 16577880279) (lf 16577880279)) (node (lf 783715955024183312) (lf 1062940778772611084) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 5033271307) (lf 105564055535668) (lf 8707691946493453205524) (lf 5033271307)) (node (lf 1466419) (lf 7600923335263932383260) (lf 1466419) (lf 1466419)) (node (lf 104575551798932480008470554) (lf 9150548936441364922432) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17248952545) (lf 1004418177973239864) (lf 17248952545) (lf 17248952545))) (node (node (lf 10182981059645553156114) (lf 136352865214584) (lf 909817291662245924) (lf 10182981059645553156114)) (node (lf 9224227824150620029098) (lf 1116998268757737516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925283) (lf 1080987063388209236) (lf 1925283) (lf 1925283)) (node (lf 3375413) (lf 134155385634904) (lf 3375413) (lf 3375413))) (node (node (lf 846764701413228692) (lf 9150287701274697891856) (lf 1099008062859870250) (lf 846764701413228692)) (node (lf 118760746303684) (lf 8265105211006091182126) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584210991) (lf 122606686879756) (lf 7584210991) (lf 7584210991)) (node (lf 3490145) (lf 12617318408) (lf 3490145) (lf 3490145))) (node (node (lf 88255274414894044026257412) (lf 963880281084444688) (lf 990910677894529112) (lf 88255274414894044026257412)) (node (lf 133605092909203) (lf 1117024657037197364) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775554745) (lf 1004418176631062564) (lf 136905775554745) (lf 136905775554745)) (node (lf 963877532305375248) (lf 882806686598234124) (lf 963877532305375248) (lf 963877532305375248))))) (node (node (node (node (lf 1597573) (lf 89620667334684) (lf 1062957271447273484) (lf 1597573)) (node (lf 1400875) (lf 8265105194513416765456) (lf 1098999268645765190) (lf 1400875)) (node (lf 12544200349672429617172) (lf 1116992771199762486) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 14020102025499227553884) (lf 1004423674323501094) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1140973575) (lf 1008913531129298998) (lf 134150351552532) (lf 1140973575)) (node (lf 1499191) (lf 1116978477548601372) (lf 1499191) (lf 1499191)) (node (lf 53332555767837) (lf 123158724870228) (lf 53332555767837) (lf 53332555767837)) (node (lf 3326217) (lf 1004418178778546244) (lf 3326217) (lf 3326217))) (node (node (lf 14429642887) (lf 119859854393428) (lf 7969822193439333613606) (lf 14429642887)) (node (lf 1441187619047669792) (lf 8322187308) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7047274535) (lf 1117015861212676192) (lf 7047274535) (lf 7047274535)) (node (lf 3522881) (lf 16374661128) (lf 3522881) (lf 3522881))) (node (node (lf 1564833) (lf 783705505637187600) (lf 882808893406216248) (lf 1564833)) (node (lf 14832722117) (lf 1116994970222805044) (lf 14832722117) (lf 14832722117)) (node (lf 1990771) (lf 122610311200780) (lf 1990771) (lf 1990771)) (node (lf 3457393) (lf 765693303332175884) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630618117) (lf 113260637044780) (lf 129749620686860) (lf 4630618117)) (node (lf 59926403915789) (lf 109961632120860) (lf 59926403915789) (lf 59926403915789)) (node (lf 118211661586583) (lf 1008908577555513402) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105591) (lf 122606955855914) (lf 2105591) (lf 2105591))) (node (node (lf 1140973577) (lf 107214866972730) (lf 8707628904894762926116) (lf 1140973577)) (node (lf 9076653868811560468630) (lf 109962840096812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 1117024662405972080) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 122608834904134) (lf 3490077) (lf 3490077))) (node (node (lf 1946378251) (lf 1080983768276009050) (lf 8707664936990316838954) (lf 1946378251)) (node (lf 1630403) (lf 1008901980485484590) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 122606955347976) (lf 7315742795) (lf 7315742795)) (node (lf 3293515) (lf 134151424737288) (lf 3293515) (lf 3293515))) (node (node (lf 6509830161) (lf 1116971880478572560) (lf 1098987173078155320) (lf 6509830161)) (node (lf 113813078204559) (lf 131954818023476) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443654372) (lf 1004410478975811604) (lf 16443654372) (lf 16443654372)) (node (lf 3539325) (lf 945846087204503564) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13355835527) (lf 927848737299611694) (lf 765693307493105684) (lf 13355835527)) (node (lf 131403384971407) (lf 927827290380206108) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101272279) (lf 927847081992372288) (lf 15101272279) (lf 15101272279)) (node (lf 8658067569) (lf 97863514972210) (lf 8658067569) (lf 8658067569))) (node (node (lf 12013723795) (lf 105564056027200) (lf 972880884611612708) (lf 12013723795)) (node (lf 1531963) (lf 1080963973643681836) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 9150666037728258162766) (lf 942187) (lf 942187)) (node (lf 3309867) (lf 1004421478253002834) (lf 3309867) (lf 3309867))) (node (node (lf 10477894764999764770828) (lf 702640709660016656) (lf 1098986072626987050) (lf 10477894764999764770828)) (node (lf 127007486189767) (lf 963880283097710638) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129722662957) (lf 122610311200776) (lf 62129722662957) (lf 62129722662957)) (node (lf 3490135) (lf 103366441500680) (lf 3490135) (lf 3490135))) (node (node (lf 417827) (lf 837748703850086416) (lf 972886383780364358) (lf 417827)) (node (lf 1728595) (lf 981902372551442484) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 1004403882979688484) (lf 16577650871) (lf 16577650871)) (node (lf 819744752043212816) (lf 103365501861900) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 5033517067) (lf 113260637044788) (lf 909830488754569236) (lf 5033517067)) (node (lf 92487031319405306755432466) (lf 864776898684125212) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139091) (lf 981890280205271104) (lf 138003542139091) (lf 138003542139091)) (node (lf 3162371) (lf 107764958855236) (lf 3162371) (lf 3162371))) (node (node (lf 10537312403) (lf 113262784577614) (lf 8117540260117842952228) (lf 10537312403)) (node (lf 106115557187741) (lf 117661166649388) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 131949717749844) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 1062972122370768988) (lf 3424567) (lf 3424567))) (node (node (lf 990895282651873428) (lf 819734300642869264) (lf 8707691962986127622194) (lf 990895282651873428)) (node (lf 14497161414) (lf 9150593962542034059310) (lf 14497161414) (lf 14497161414)) (node (lf 16175194319) (lf 122607492284428) (lf 16175194319) (lf 16175194319)) (node (lf 3195235) (lf 134153572483080) (lf 3195235) (lf 3195235))) (node (node (lf 30239724199943) (lf 1117002668415320080) (lf 1062970470955843676) (lf 30239724199943)) (node (lf 1089988771729391762) (lf 900825490804703286) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153058410315284696) (lf 105014367158308) (lf 1153058410315284696) (lf 1153058410315284696)) (node (lf 1008895936393117712) (lf 990893079265738764) (lf 1008895936393117712) (lf 1008895936393117712))))) (node (node (node (node (lf 1204363) (lf 1008895937198424092) (lf 134153706717196) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 8265123208911926280208) (lf 1062960569982451786) (lf 90068884532266470469812234)) (node (lf 48934106488855) (lf 9150548930943806783542) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436586065690716) (lf 134155385225254) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 9731956875) (lf 109964250529850) (lf 7231871364596804927524) (lf 9731956875)) (node (lf 93694038668630720082395158) (lf 9150548916650155622428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709890977949) (lf 981902379933450326) (lf 123709890977949) (lf 123709890977949)) (node (lf 3293453) (lf 107759119622212) (lf 3293453) (lf 3293453))) (node (node (lf 14564139159) (lf 131954482479188) (lf 990895283255345190) (lf 14564139159)) (node (lf 12953559225) (lf 1008926169741606956) (lf 12953559225) (lf 12953559225)) (node (lf 16577781959) (lf 105015709261880) (lf 16577781959) (lf 16577781959)) (node (lf 3227973) (lf 103364025286664) (lf 3227973) (lf 3227973))) (node (node (lf 1564827) (lf 9150368766067990708240) (lf 972880885953790008) (lf 1564827)) (node (lf 129757137682628) (lf 105558753935412) (lf 129757137682628) (lf 129757137682628)) (node (lf 16443662547) (lf 129755190755340) (lf 16443662547) (lf 16443662547)) (node (lf 3424633) (lf 891794094777597964) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074183301) (lf 123151745122339) (lf 6789140490831622602772) (lf 11074183301)) (node (lf 1351139264859242508) (lf 981870486713892892) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 9076798002144061571222) (lf 8855419042361449857082) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056439) (lf 134155385258026) (lf 2056439) (lf 2056439))) (node (node (lf 10035172900632860393480) (lf 927848738507571264) (lf 8707664933691781955620) (lf 10035172900632860393480)) (node (lf 66524816023607) (lf 100059182432300) (lf 66524816023607) (lf 66524816023607)) (node (lf 141302345474265) (lf 981897974504915022) (lf 141302345474265) (lf 141302345474265)) (node (lf 3440927) (lf 945866985240674378) (lf 3440927) (lf 3440927))) (node (node (lf 6107389979) (lf 119859854671962) (lf 7969822195638356869162) (lf 6107389979)) (node (lf 1459221260487139394) (lf 8855256906177794457646) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16846266603) (lf 122607894986760) (lf 16846266603) (lf 16846266603)) (node (lf 3342673) (lf 134151558971400) (lf 3342673) (lf 3342673))) (node (node (lf 12953329821) (lf 819734302656217104) (lf 972878681561825336) (lf 12953329821)) (node (lf 999912930287337614) (lf 963883575726948404) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147495) (lf 1004423673115541524) (lf 8121147495) (lf 8121147495)) (node (lf 3441023) (lf 1062939679260966924) (lf 3441023) (lf 3441023)))) (node (node (node (lf 891803995751956615) (lf 981880387217866798) (lf 7305712375291212873748) (lf 891803995751956615)) (node (lf 1433745) (lf 1080949679992504348) (lf 1433745) (lf 1433745)) (node (lf 136904298930377) (lf 981890277923520576) (lf 136904298930377) (lf 136904298930377)) (node (lf 8658034785) (lf 134153237839922) (lf 8658034785) (lf 8658034785))) (node (node (lf 14161436819) (lf 13423108180) (lf 134153036398628) (lf 14161436819)) (node (lf 103916399648939) (lf 102260219002924) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 1008923970718318676) (lf 1990885) (lf 1990885)) (node (lf 3506477) (lf 1062972121699680338) (lf 3506477) (lf 3506477))) (node (node (lf 10478164980977407000588) (lf 7084252365015470014480) (lf 1098989371161919530) (lf 10478164980977407000588)) (node (lf 127007083520135) (lf 1117002670428586030) (lf 127007083520135) (lf 127007083520135)) (node (lf 13429734148749317144620) (lf 129757338238984) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3391835) (lf 101162049536008) (lf 3391835) (lf 3391835))) (node (node (lf 1466531) (lf 7896071233846752313360) (lf 972888582803619914) (lf 1466531)) (node (lf 63228026216531) (lf 117656066375732) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440295481) (lf 882810541331480612) (lf 66528440295481) (lf 66528440295481)) (node (lf 878307490117713936) (lf 990885382684229644) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 13624500363) (lf 123156241842228) (lf 134153036267540) (lf 13624500363)) (node (lf 837769598262853778) (lf 981894680399265820) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8191345281055680184474) (lf 9150666030031676768320) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3227907) (lf 118760075133016) (lf 3227907) (lf 3227907))) (node (node (lf 3691175955) (lf 1008919572671741987) (lf 1098999266364063780) (lf 3691175955)) (node (lf 105565801365660) (lf 136352864600108) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315693637) (lf 981902374833176662) (lf 7315693637) (lf 7315693637)) (node (lf 3359035) (lf 16376127592) (lf 3359035) (lf 3359035))) (node (node (lf 270351) (lf 927820693310373904) (lf 103366039240754) (lf 270351)) (node (lf 58829174300683) (lf 837769590141796404) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040911055) (lf 107764957872140) (lf 16040911055) (lf 16040911055)) (node (lf 3211625) (lf 134153975185416) (lf 3211625) (lf 3211625))) (node (node (lf 12282355879) (lf 8043708236831480463376) (lf 134156257820780) (lf 12282355879)) (node (lf 48933972369477) (lf 864791192335286326) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058410180837560) (lf 1062972118612672548) (lf 1153058410180837560) (lf 1153058410180837560)) (node (lf 1116999919636250640) (lf 107764756545548) (lf 1116999919636250640) (lf 1116999919636250640)))))))
set_option maxRecDepth 524288 in
private def p35634 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xad215bc311056d0fce19d83f285eb0c3c17a42ef861e0bba176c30f05d9082e0ed820a845b0774116524d80f2493213fc1df04fd0a0e0ef828287f70cec1fd43f586760fd21b4c33706d1110e25a8442888312d4220443f896a10fa157c311055d0ace18882b2850f077c143428183be0a02142c1df050908be0ee822e86d70cdc1b54367866e0d9a1b1c33706c50d9619b836487f30cec1fc443b896a10ea21ec4b508790cae186832a898b12c426253578aee4942242c4b309091206259848088ff12cc23f44838966120a261c4b10985130625884c0898f12c42635341866e4d0299fc2cd267d4c7e22d931ea61f0cec98752f783ba4bda934c4b524d14a5e0ef9296a4e70c4493946bd8d7a063a9aac44508c22f4c5f59353892a4c6a9a8c16303594d3e01d8344a69b032496c534b89ce16c29a4c6f90eaf1dc43ab46f78f421bda9a3c05503594d1606392d8a687092c03c822a8a4314842fc42598ca209640d6534180ba148c1b540a78156029c0134345865a0d1299fc3110b9a0434159533d8952199c25e43f786760fda99dc49726354c7e087931ea67304e40ad53378cbe12b499983d90eba1d7c3dd87af0ed21d4c966817d08514cd632f844d092e4c9c0d9877302b61ae638c86b8a63706e498d5333827e18241ec8470a663070c094532f896a12c4233532d8aea15cc27a532b8622043415753298eda1e7e3d0879ea64f12a40d9849709794c961248228a647421c903840124094c868499209080e488a96cc32d007603c496c834487ef16ac1fb531f896a174c1ad8440a25741448958407224d4c766e58ee3080e3aaa8f6d07f23da101c8ea43f781be0fda802d0051f36101c7ff531b8952199c25e92a106394c6609d83d908dd0bc618782f0a62f06440cd8128a62b06640d38128a6274c2c0dd819b02e54c4606a83f8a61f12cc25a83f2a61b148428e865084eb075c13a530b837604a2984c33b01aa0fda983c33b07ed4c1628a804f0a5a4c0e03293018f021a563b38694a5ff407c1d69022a5fb48041d69202a5f7026412242f3861e0bca97cc14502e94bde2a6807f04594bd632a861a83e7076428681f2a5d74bac97852f389f614b21a0c32d06814bc60ea806d043d132633784c8a5df289c0438aaaa5db13ec1a252eb8daa1a62974c63f0c6a17f2973c6570c354b96087843ea5bf0c3c2ce85a105e9497e198853b24be4b7a971c037068d4b860c8819b02554b7e0ea8077043d0d1e27f83468e471d9c39152dd8322066c09846ab8ece1aaa96dc5050b614b6639286ad8e161ab296bc1c10c8618d425184c6a5ab3e2c2028f808c2b13942738614a5a7137426f8614a5a31904321835507794b3e074815aa59b113425e52cb861a19cc0e6832aa59319cc26352c78ade0c2c04c82428f271eb43d78792a58b196c18d52c3865a13fc1a152c180da4a2a95fc337096e12d41b552bd8ce64af2376c7a70dd94af625881cd09914aee0e192b9814a0302099d0e50a02483a097c12f032604ca95bc0df07f50a8e18482a2a56b00c41a1806125671a3c38e5235860a48d2958c03106854abe19b8057015e0daa13ec02724aa09f415952ad8e1a1b863dd86e0a557065c0d480c0a5531dac359c7af0d654a9e0e292a5821e04c2951c13b08e50f0625b80af07814a8638a876f8ee21dba94fc10d038a0b14098529d8c1204fc16d529b861e18442b98650a53312cc18786130ca14a5e2d580df050505e62cd84f50b9216d20bbc177032205e294ac4fd03d94a4e920929180c64a3e362868f8f521a3a2ffc04f00c917ee2ff86370bf549b693691c2a51b1e2436346818d8e1a0434e928b80564a2605c808ca50f074401a823703dd4a1629b855ea50714e411a855ea5030714096527f85ca06b293ec71f0f131e6c3c4527b8b1a14aa93cc1bb038a0be293bc1c3026149b628690c50a1646a401e832d09ee0d0c28690c50a0a4704936850b235200f427b86878e461a1c93ac6cb248149ce2eb811905651cc639887a70e3549c638f86810f1249be2c6855ea4db08dc7fa41eb806e0754118850303d549ae2d48613050949a62eb8119087d499e0d9818f097a1aec3dd87688d931b24354c78f0d51158e25884c88ac3158c2668560a4c3048408d81ac81a3133c29540cf81a2033c0d646cfa4ce1b3a1e0c581078149260ef9248800f001c00192608da712dc1e0468b8d161b4a396c7670e591c9e3d387308cf319e439352678f4e1df236ac7a70da9499639487328e8b043c0d646fd8d161bf2341c6830e89498e00380010eff14541a8467d8cfa1dfa394c67d0e51498629b83868e871cd43cd8742869b0cd41a6525f870e1cdc36b525d81a603ea39bc6870e6d496e3d386cea4b307640f9525781aa03ea08bc113022e009a92ac1150222009a929c10b0212009a928c4b307160f020c6c18d030a181c16e861d249f1bfc3dd87aa863b0c1418e45b981a60a0a2d9c5b909be16ca926c1db04a6089a925ca11141a112c504524981a6168414152478326066c0ba5245837604340985243832a06740ba524183a207aa91fc1db09ce09ec105523da34e437c1449182a47718f431a814505e148e602a8059035948de91b844d089233ea91bcd0b088e33f2783d2371e0e00ac0178f929e0f48dc78c80351e0d48de016803300723c2291ac1b90635) (ReplayFast.packedGroup 6 0x4e6438686e10e2a1c2c32d93550ece40241e091e1074a021c59d8551258e4f6c30387a8a84b4e8c5f58a6127862ea40d89394a84719bc9b353a394c24f0c5d481b127321c54385876f079a0f2424c933d17de4e8c5dc54218e1604ec302818f083a11c2a0fc359077d5076359815ca837118495e541984d22fbaa0bc10d0259505626e84eb0b694ec611582270a9a4ec2a09c50924b14e569cc865b0e1e1e3c9ca54118eaa1db2a07c359078550360dd92f8a8170d541b754098c821652a03c2cf065550161338beea8071d7c3b5540187b211b29ffc31d02ba4ff635b8714a7f74f241a253f9821e110a0a0c1410286009a9fbc59f26110aa61548282a7eb142c2da53f38d421e329f8c5cf0ca116962d28650a7df15c412153ed807e49629f5c52d27d319f436253e7806e0242308c61105e54bb69aa848709164bb40ba53e58cee1b0c0f753e38272181c16e53e18cde131a9e2c54304514e76285834ca6ab4d54134939c8e8b12d43a2539da6aa4f149ce8beb27bf19bc9cb53dd8cb64f6a9cec9b726aa06dc1e48bb9178e099c5d493730e1e1e3c5f9935504ce4f1417d814527be4e749aa857704ce2ea4333848b27b94f7e9aa857704ce2ea4333848727bb4c6c5e99393088e0ef41aa8bdca7b70c749ecc61d27af1e3c38753a781f24e9a9eac21905b94f4e3aa842aa7a3115c9525355a78a4f440e084a3098e130c3398bf317524d545dc46bf8d421afa9e8cbef27a22faa9c3c147270d4f469e283cd078e26dc5e381bd25714f3e0e384c6a79b19f43c353cb83da4f263668724a78f068c09453c586064f0e1328267136e2fbc1e68beb257a11845dc53c18c2612129dfc5c5020a10aa9dec607093219649ddc76b27731e3c30d53b7821a0aca9dac37b07494ece26f8282a763054424153af8d661af29d6c61d27571ae43db53a9827e182416e4fdd9fba08dc8b1539387164e4a9d3c0f7004d4e9613c82aea7472f1c2bb8767077a4b161aa92c48ecf0dec1c5876717c94e860ca81a302554e7e08682b4a73b2f943099386a73715e42ca5379a6f20c729ccc65b06394e5e0e084a3098d4e56243849d27272f94302861aa723051c241538f8a460da29c6c19d01814e2e09d84932713181423953878716120a9c2c1cb098d4d8e1c583c08f231e4437086ff26c6090a0c6c6070c3a06343d586e104854e0e1c5938182a2184c241537f86aa0f0c3238440a6fb06c49bdc66506394de63518714a6ef0c7411f93758dba1c4a9b9c66706394dc6954815ca6df038c095536da5722f1a9b5c0a526ad4da609c815ca6cf071c2308562a6cb19dc38d5363830a0b729b0c13b0c0a4d7e1ec8470a6bb126c5e9535b8ae20912341c6830e414d663028470a66f1d542145333834604c2992c4bd0c3a4c663c7876aa5f70ea41d1838b09494b169628bdca5db051c5f252cd80f201fc36952c98d0a1aea962c44717a54b060c78778a56b15dc1e152b18aee1652951c35508811d9e3028766a52b196424c84bca4cf037c2d58284a4bf003c00d80fa84b30c4c12c427d862209f23e2c4a924cd1f0e2e093368f830cb495a47bf805e4a4a3dec4ab26311eee32f92cc8f5f12ac99947ad80624bb23d4c07724bd1e9e0ed93248f430c2c97d479b89624b223ccc30525890d1e19683468eff0cb49584771846a4b023b3c4ab25451d8e197877e8e33074494a41e783a2079a121c30b0485087e0ea821e843b075410e4353865e0d4a152c309054907f60e981fc83f7074c0fd4245861609121c3c331070d0a8618482a0853f0c2414f42d9860e0b62123c30b048d07b60e881ec83d307440f441ef83a207ba13bc1d704ed0c6e182831a86330c1418c4317860a0c5a1a1c32d06850cfe196833e87cf0ccc1f34351865e0d421f5c33307d50f9619983e488df12ac2374473895611ca236c4ab08d91c5e38c87168e131c6438446fb8e321bea375c7190dd5063e3b8818e8e9b1dc43a646b78ee21ada385c7710ec51a8e3b886a2801b1c2c00646cd8e161b32350c70b0d411a5e38586968d0b1d9c342469f8ece1a7a3cbc7990f2d1b9e3cc86e68dbb1e6436e474b8f421d2a378c7a10de11d563d087548f1f1ebc3d6475f8f5e1d7a3a4c7af0e911c063d787008db71ebc36d47758f761dd2344c7bb0d111d763dd875c8ea31eec3a846ff8f761bfa379c7bb0de51d6e3c7875a8e7b1e6c39e47358f361cd234ec79b0d391d663d487588e771ea439d46c18f4e1b0233bc7a70ced1d063d387408c671f0431947b98f8a18ca3bdc7bd0c651de63e186328eef1efc31947758f7218ca26cc77709b11b063ba84d88d7f1dec26c46bb8ef213620c7c6c1031d1abe35f818e8d131aec0c741078d5e041a006c68900191a16342800c8cff19fc006467b8cf6003233bc67700190b6e18382da85bb0c1c16e4471895611c2212c4ad084910a62568428884f12b4213442b895a10aa1c2c33107090e26198838887070cc41c143e986660fa225ec4a909794d0e0ee9342a67b06e499e44c989621322972c4b525c94c4619d9310a46b199c91a52b78b564ada943c501250d49ae0ef926aa53b0c1c94e425b8626096a1e2c4b70789089e0ee822684570774115422983ba08a223ec4b308f90e5619c83948b73077c2dc43bf896e0efa1dec4b707790f0e25b83c285630c4415842b58622)) (q (ReplayFast.packedGroup 6 0x39f611494e9044d399e73384fd09f6377a733ce9d0a0637da731c0392925391e02794929c8754747218ddf1c8e0a247548e7b1ccd390e721830f061a0bec6ed4e439c860a341448ebb0a0a530c7314e7b85aa16ca731c03d29de3a0c73d8e631b66049473f8d412a160d141ff85b70b3e39f275dc03d29de3aec6b0804f2a21390ea8e830f061a0bec72155218bb616caa8fd3fb03d94b6620392d8aa3b0c3c1888313050209fc273951b8036082aa8cd4f52481545e036808caa2b19f429555138d9a4902a88d5010685543e0189508aa1b1d8c03183cb0a55542e0178515009e0c4c18687250e3a1a5c33e80630a5602cc2c2826caa13013ca7a550783d6367aa82c30f0626540e2a6807f045d5406392869700c953fe9f4852aa9fb14e436054fb8a760e1aa7cc02f005a36aaa7bc21102514fae27e93eb0e3153d69478064a9e74a3c92054f1895e02740c754ef86220c4ca76c52300ba082aa75c039051e5302a74c4e50032082a0f4c55f0f1a1b340f454e78d861b2c36387270d3e1e241c3808d0796157aa72d3fd02b5538e03794e18d961a7c04854df8172018aa6ec06f2515536e0378090a9b3054c17f54d78b3e16baa6ac03901e1534e0f394c9a9920232a68c6eb0f7152fe0d281970251387618783132789373670e94bf1b9a06940cb82130251533e2d082809c3b3874a5f8dcd299b00fc0f954cb80da0242a64c69d0d8d531e36594c58e460d0a9a4d3492905530e187830d05f5530607886c90e3152fea5d82d50b663872a5ec515009e0d4aa5dc1e1042952e636481eca96f145497954b58b2a52ce189830d04d952c62169308a95f166406683e6a95b167c98854ab860e181c3ba54a9820a171413882bb05461e64379870ca94f1c5c3dc54a5a94a529c64583cb13e5529e1e683c713d552964fa8c8d079232c219fc03d0d0e0cfaa51c4e706ce52861f78442a93f06e40db89da8b4b16a42d2549d8c0e1872a4dc1c7021e131431b8440a9330654369549783361212a4ac10f0255524e032928f03d95246026803100ca4acc1a0548f82a2184c24053bb8cb24eeaa46c09f0142009aa43c66b290d522e09c860705b552260e6879aa90f070426254858a0e15a2a41c5c5020a0a92a40c21927c551fe24c815ca8fb1bdc381547b8e021deaa3cc503068951de249849119e551d665b83c7191d51ce0d9813b091a4dc69b884bca8e348cc2f191caa8df51bc592848d148d51be2458499147d51b62ac8620a8d7046422154698b8217a2a33c0dd01b206b2a32c17525f2050c11654638c0a123c9735461861e05140d6540f815a15dca07545f828a0bcaa2ec9f7196e0f2c647545b837a02840605459998a0f2450842a9a47e0aa29e9c6630ab21814245861c9f0707fc12d4885910a3e0a962c1050b8a4f4c3884cd7845615ec9624a05940a344c51583c919ad281650283cd0796334a502ca27078e2812a2bc581015e0f0aa25d44b1659514e4fb9453196d4e560829394a8ab08649d45453879a32caa28d4252479513e16e944d06394dce0dc82190c1204fc9b982dd289b1c04387544b96520f344c54acb95960d0aa24c5430455511e2b78219047a1b6436e86e10e26090c0bf937aa88b4ab4121544383724dcaa20c56b0b2950fe65989f70792323a4e3c2bb138d50f62d085b4a877049410a5439827612449675437833a4d0c17953b98c124ee2a1ac1050b8a063c37c82a2a85750ac0a5827ea86701340fe542ba52e50ac14054318a9608b2a17c6050c3950b631f85d10bae4c24240542b8b521202a14c63f24d60aca94ec27125395096069827ea8331e3c3715405821e11029ddd3bb0979063610c818ca7870cec19c847ea77308649638bf305b94eb610c92c6a747168496d53958b8a0a8a9c9c39126db053c241535587164d529aec0e921254d5631a863925db120c96bc19d0da54b269d5815c97e71c043714bef8272181c9d6815c97d7013428b92c897cb043c9514bdd833a120a5e3c08d17531a843924acb8a5a26de33e871c910b02e48144767910a1d9c0de8acb26aa490c060488597e626dc3b38bc7032a06fc4428ba8978f2f744db48858ece2b2c4428bb917d606dc9b9870f0f1e19641e48bc70aee4d5c3698be509164e4a5eec8850ece2b2c5dc8beb26aa4bb45e9d00901723db25dcc1c127c122165f78767110a26dc0de936d0ece06f456583c717722fac5cbc46109852216565876726aa22141e683cb17d62ee45e381c125ae131c2618bf30ca619cc2298ba917ba2f4c0da831d0e2a1c2c9c38be50c0a0f6424791e908e21ebc95b813505e22e5a565c76709462fac5f9865909422f94302848715962ea40dc91e1863a2cee9dc870e95971d9c2518beb280a06fc1e683c726da26da530d31909791d9e53093c317524e545f5876723c2072c2638bf30cde2fbc32981b126ba097c5658b3b0ab24f6c53093c3175206c49ca8beb0ece47840e584c717e64e6438686e10c6a4d543038605172e2f949c18151178e0bcc04e821727dd4e568f09395178e0f1ca0c5395a5764782962c54d0da51d9e53093c3175206c45f993990e2a1c2c24391e1272a2fac98d876717de09a48f04767890e0f1c5dc8bc7014a1d9c96283bea3c32fcc4db942527462fac8f08bef284f19bc9e751e194c24d741e58bc7284a29849e18ba90362) (q (ReplayFast.packedGroup 6 0x56d477e82370a02570471b806d2b76054c93a8090ab774b8c6e195b51dfa570471b95bd0d321a7c36a86cb25e24a1c16b95baab8312cc25b95bf80fe15341ca55bd806a4b8c6e195b51dfa08dca8b80b91ab556ee17e831f1ce20a247808e592b73034cadbc5a1050956d625984b70a820e641cd83951d423bcc03f8037080638dc1a087250d9a56d4abe8dfb0a064902adac2312afa37ea971c0c900664b8c77e839907363a84779840702aa03b4ad7c6a90e420d02971d5af25c63a8407181ab033206846ad83971de605c4060840529b302e44b252e380660324199840729b24b8aad9c0e32b63069c0cc812aab5f12c4259815302aa129477955ad85be0beaad5c4b50966561aad2c5a10b6d568e20d8eb6ab2f1654acb53ef813a4fba3acc7590e392856ad195a52b2e193431d8595096212dc25a84b31b3a356c05c802b142e285450e848b1de60e741cd84a506e63b3c0a9934100de022c70c869b009a56a63478060ab4f12d425b8cbd07922822ad2c4b1096e12d44f78ca10792321aad1c2692b2d511604e857128895686203959f9e025676ac58edaab37018404595998d3a1a42acbc1ab096a066425b95972b32332c1e480c1143156660d584b5033212dc1e383cd018227f2acbc1ab096212d40cc84b7199234041e580c1142d565602687c0ab27199418c55918372199c302848b16761e62a79d4f300d1563e39286970bfd55feabf8d9cab1b12d42599588ab17167c987558981aa0fd2ac3c33b256d56160b684a4aaff55fc27d83430e4a1a5cac15581ab023622ac1c4b5096e349c2ff80651b120134ac0d3411add55fe01e803b1ada359cabec50927d955ee32c8620aaf32a64abbc48b152155d6309815105e54f6e32d860527b54e3e02e938eaae712a424a87bb265217a2ab8c6690bf955be16482b4aadb26dc295538d83224e32716c06f1c5955ae38082da9e8f08c47a344d789ae0fa2ab4d24129cf01bc29b94e6aacf13ac11652758d3e49d2ab2c6ab01d9558e3238594aac30924a24555f89fa4902aaec06f0119556e093811f035955660a38484aaaf14dc93755558a2e01340fd555180de5542aa9c515009e0d42aa8c537070d1a0628a8680a5e314e411a92f0a867145ca19554f8a2a14b2aa6c2a70505552e087843ca8d7175ca35554986f20d8aaa3c035005e3c42aa2d4c31af5550e23a9310aa83140c01e81ecaa7f4e64a9ec6890e194ffe0d893fea797140c01e93caa97352e40795539819a54e2a9dc503007a490219fc503067d54e62cc83e8aa6f14142db5533818e03aaa97c5f50b6554b638b87a4aa1704941bc55078cc254162f494ef8f4a1c5c18d54df8cc20c6aa6cc7250d5a03b2a67c27f0502004c9e4c4df24b14a4e29c855ea51b1a0c1f35265861e0c44a674e9d86220c3ca124e39809a0192718c1f5042938be11b92409c5b11ac1c44e29805e490436186cb0d8a19e434a867d2a1937a6189830d255609b26efd28d0abd1a0602786809b9b157ca89878c9b0f145493d4d458d961a54a6f41ef9a8a3a746ef81ef09fa37341878313061a4aac7548de904da161492086cb0d8a1a7c33e8d87299653647144d879bbe07bc27e8dcd29de37946c34e29aa2e02e46a04de99a8a3a746ef81ef09fa3734a778d711c5a34d402780b9252535166a28ddf1b9a53bc322864f035218f40cb819f1d5238a46f48231046e38b471c839d0732131c2418e3107864aac7178e8f81720eb44ff8a010916281a6f4cdcd1d5207bc6ef94ef1b0e35c46f482331b3e0e646c583ad00ee54b2721c0631aff4c042954d459a8a35fc714cd251b9a3aa46ef82311a6935fe6ef8d451b9a3aa46bf81ef09fa390c9324d7f9afe08c47144d459d3a377c0f784fd1b9a53bc6a292410d961a5439192650bfe3a3a6a2ce9d1bbe07bc27e92411d3a377c0f784fd0d961c8c1a18d449d6b178c2964e438e4a1b346e68ea91d3a377c0f784fd03c253bca8587191c5a390c11995069d3b377c01780351a49399e1bb834c8d030eb41a841ef9ab236643408efb03de133473341ef9b323ad43408efb1bbe356401781e11b9a5414a998e350a763b2c1cc8e431d3a07bc9e492649d6b377c6e682311d5238d2733cdcd29de3ad40278ddf03c2132c73383991d960eb4037952b06a154163408efb1b32377c6ac802f24823734a778eb50d861b2c393872324ca3a741cc8ecb075a01bc1c352659bbe00bc1a146819b32377c6ac823724ca3b2c03786811bbe08dc280802f248149966ef8d99046e14046ac802f2a0a38d4920806d0d01498e34f928a9bbf377ca978d2f005635a2003c3ad000e499493154b58c9e18f4a5a4ddf9b9a08346ef4de58a2a14aa6efcddf1ad237f46fb8dcd29de3794a998dd12a6b08d429c9530aa673aa46e6553189f214542c6852b279a157a6efcdcd1bbe54bc7548dd0aa5f08346e64ddf9b9a08346ef55278d321c9c1c34de99a4a013c6c34ddfaa4e3734a778df71bca377c6b4839900da37a41d6853b070e1ccc3948763009e34baa96c53b0ec654ae9328386aa53003c1a646d78dae1a7ca6555279b9a549c1068df6aa4f13ec6e694ef06861c7433e87250d2e1c6c33c820d1bca34bca86c04f0a2a5432a92c03929f234a2a91c59f260d531ea6381ecaa3b167c27a54e98e5a1aea75dc0312a013aa618783110626) (ReplayFast.packedGroup 6 0x8c473c8505120e12940b683431c4e0bc438e85430f4e19f42b48e0b0b0a3a3e28b852a9cf312c425995851d1936fe25884b32b0936de1ce84b10966561473c4d2389fa36da667c3e107c60e740308ccf1b72348c6dbc4fb1b6d36e601b802b1a8d348e1f083e3199e36e4392957d0d42348c7014dbb8a8608b2691c4b1096612940a9809100de348a6dccccf073a0d0c6dbcde1299a3aaa667c39d00c212c425984fd006a12940b68ccf0e4a0d0c73c4ccf806a332e27e95128d0f1a1c1a14c8d8a2e14545d4cdcf2682379a483c5a12a6d1cde0dc866706364a8499e452997520d0a1f1c3e100c236ec1f185291b6e13ec01b83430e3619e41d695531a5914a619880611c6e193431d84b5096612dc1d6839d1b8e165427c85370b1a55446468907199e332c3998737069219f435d85290b2e0f7c2ed930f0b5e423a1f1cdbb07c201846dc8dbf1d1e36dc1f1839d1b8d36be1b6812a87c712dc25a93411b5e34b4026802b0bd636f40e9806f066238dc27c853707c61df493d43e38cee0f8c3604edb81725652750c087160936fe6df8db71d1f0184696803709f612dc25a8db9268236bc02695109b7f34b4030864d035618ec0cc84b3073a03046e385950172163451043e187c236fc6e54e37896a12dc28b85151b5e4d046dc4dbf87c206ac2588199096612dc71b83a12b1a3b547508efd1b7e0db40608edb1d5e3a3c6a84edb87c238dc1d08ed51d423bf46df8f011db536fe31d86491b7e4cba780c1ab03320db475e80c11aca0df61d680b906f93b6e1f08e371daa11ac7508edb1dfb563431d8649096617dc7778ee308d60ff46754ea19c6e0f841d08ed52b1a3bf425884b509663bbc77183fd1d413bf62ed958d035612c425a8199096612dc233836d01823b8c6b28ebd08d656ba779c4b5096e145c28a8ee79c1a4d047484edb8c7619246df84b319d53ac625a84b71c2a4d047584ea188d6339c2258cdc9d0b12d425b8e1f26823af271bc3e11df136fe09285f893fb385c9a08eb287c336fc1f083a08d5f150c2b443e1ab163a147508e371dca3b641f086af035612c425a8199096603046ab80b9143e0f6450b46af9dca06ac0d384b50332111c22680c11aae02e450d82d502610f860378331096a12dc4fe83e10d5e3aca1f0c1ab096a066425984b72682385c0608d5703a60134ad3802b0172018c505868d07c219da4fec1ab0962066406089fd1aad38deac581ab0962066476d8ed7097638dc06089fd1aa138de03781ab096a066425b8ee7075a3abc9a08e1301823544026802b0172018c71b869109221a740454ee7896212cc25b8ccd091e335276dc46b1d9e0ff476d80b91aa53b6e0d58199018238da767c46b035612c40cc84b3096e32fc6738eb7879203045054ea1835612c40cc8ec31d8a3b241fe84bb018227f46a74e858a1601041a68e7188ca16ca71bc4b10966287c6fdc495144536feac581ab033206842598dbf1b7605c46de846b1bf638dc69680c1017225a271bcdbb1b7e562c6de846b096212cc0438e371cb3339c24c8cec9c6f06ac25881990966125c0608a1e9bf711ac25884b3161e28fc24b8b1e9b8700d49204d9d88d654e26adc0d30509348ea668dec868f532c5d483468eef17943cf8776942b12c425a8ca1078e328a4ffc0b9075a0df44fd49fd81722832357c41b075a32f228cc0530a320d422f5c4b509660fd4987801b09ce4afa211c67f08431cd4aa8437d896a12cc25b89fd07b227fa03ac7550d5d018674285510c9a18ec2ca842100ea0df4acf8a1507c2356c74280611d4213fc71b8ecf0a6e0cc425a84b700621dfc38d8727070e0eb475b93411c32074c026867686fb108474280611d4213fc71b8ecf096212dc004837d1982330c1e687c11ab5108674280611d4213fc71b8ecf0a6e2854ad08dc32b1a3b6c1ec8d5b00621dfc38d87250e4e1a5c1c4800900c902de1e480c1141d01d625b84b3197e12c4673864d0c76165477940619e02567474285511c6e3b3c1988a151a46193431d84b1094e12dc77e8ee71ab637ec6e19315019200b415c85f5265e0db42ca8eb7084610841d6804f1b3a1ce439986970e5201841a880b3017a02dc26a8a05001a17ac03a879f0d5d367677e8ee71bf64c542fa932f1c6e3b3c1b68eb7075a3a14aa88d9c9bf7142c6ad8e85008204941a68e7108ca0db4a1e8eb71cb237ec280802f0512391a77eca15034e12d40cc84b7088a106c75b93411c32356c095804d1dfa00bc6fdd4cd1bf53bf674280650d1e1b14a668dfb0a02490411b8d9c9d0b3a146ce4ef3878e33a2742cefd1c6e3c0474283a11d0a3bcc2828e371d9e06ac0cc84b3096e562c76d846b2a92370c020834d2b6a0ff4773836d1ab6030475b95af81720eb44ff55498332068425980e302aa05c4235840515213a16ade8e851b86285419e95af0b6654dc273859f0b423b6c72c9549051617d473855af9d0a370c01984b109661294ad081532b5e03d2742c4b1096612940b68e84ab7b0e7475055bb863e0c0aadacecf08d612c425984b719ce32fc25d83ad1dce0db475b55a38086496271bc4b5096638dc76d84b72b460e5400f83f4ab4738dc76d84eb261d38de71b8d9caa9312d425b8ee72a92568a971c4b109662a64676848d19e538de9718dc31c6e53347804e379bf63a1401a92e31b86)))) (q (q (ReplayFast.packedGroup 6 0x1444024807507ce383c95f800f1c960a3474281f319190f9e28b8515009201d41f38e0901e2083c646828d29e90f9e078828905165352024c049088a069c0cc81310a2a145c74285a10a2e1454ad58eaf1c96032401684d309aa144425a84b71cd64d0495f94c71c16011c00d868d292619dc142806d05be3812024c5150a2e01247424075896a12dca8940498a2a145c75894fd024a38dc6908ef30062346c28984cb09a2129cac58eaf080e03241a2871b0e4a1d04356869707ce0fa4076813b00d201940d7804b009201d42154d2181e2145428b8d211c123a142858e4b051e568c6464e4b8a2a145ca7a4d21aa3e14449a680f10a2a145c74285f50a1616d42d08e4b051a4d1464640f18a2a145c28880f11d623484779934d1c1e0844a7e534d896a12dc1b68362a68b083c7074d218a2a145ca9c8d21080e1a9e3538e849a4354e428a8517099612d425b8d2126824d1470395ab269a3aba690d5390076132ca7e85150a2e0d1439286cd1c1e07b41078c8c9a3712d425b8d212682346aa9cc5150a2e03c475894fd2a3f049435054d59b7a3232078c5150a2e3a1428a851701e21a9eac58eae81e354e4a8f94fd0a2a145c2888d4b29aa32346de820f019200b470780f1298e1a3c35354d58a2e14546a5850b2a3e11142658511005e07b436586ab0d2a0194a63800b29aa1a84733c0411ccd555e326863b0b2954e6779951f099654e46de927b191954e6265934caa3f145428b8e850a2a145cac58eaf080253d2a89ce4b2682381a757c4b5096e384c9a08eaeaa23038c98a54fda62a145c28a80e329eb001ca4954c7a57e011c0324d4b896a12dc6a593411a6539ae1088e0e9c1312d425b8e6b26823822a49c4b5096e56029e4c02f29e94ece92d868ca4f700f4a8f52719b7a3b3e0038d6c9c77013429686cf03f5323625a84b719191d8e6de80071ada1d8c0038e3b1b2d1d8e0038763190d391673282891c891d8e350958d0a0a001c030804107320d346c68d911d9e0db46938d89005e013c1d687632b0649be34b872e9d9f364c1fe8ece9e0300bc02694929d7700f4a634c87aafe360a50ac64d0c7612d425b8c870b2a2852745cd732b82363272ec36d069938fe326863b2b2d38eeabf839d1b0538ae0ea84f929f936f635080071b79389e06993b327d936f69f684f70a1e08346c18d6f1a4e36e60268db79d761dfa6b3c28305e9354e1e48a2e9a473b4c2358ede8f17354c55846a1800e359a048c2690ad1001e25984b7000e0244350854107320e54008878b1b72348cabe8d3096170f245854d23817212dc1cc8061096a348cabe8de106861c6c392871d0cf21a5c33e950d00c6379c02693411b9d1e2ea098dac8d431e2c6e580610d421e2c32681ab0c760664ac58dbd0b2a34b4060858d0f0b02e43c2478b8d4202440038db700c257046e98539046a13e4937878b0d3e1dc46984dc7892612646734db78d4236dc00349b7936e4bca6dbcefd00c2533475595c11c7e14e411a80371b6313e46a2d27106851a8604895111b8d024600380610d420244ae08a21006a357c7458d452abd158602687be8123001c35085610121354e687848d1a29158603085392b82288427e926f006a13f46db4091800e57043508db11c4e570401a8a211c7601846df8e33012213f4326863b0b2a16346a985611b6f1e343668e2e9aa712c4259849309323422048c03509fa12cc25b92410d961b1c34f8789012201ac1ca853324dd34de136821104b5288611b82311c751a8601a806109fa001cae084b3096e15041cc839500d628841188db11c560d0c39286a11aa6054c04580b91a6d354e25984b70a820e54665c01f002203ea510c03500c213f4665872506862882665c03519960182510c4b3000e12dc2a0839500d60e6401a806109fa49d4779803509fa023451094ff2481288625884b707960f345824785896a12cc5104519875a14621f0c4b109661b2c34f83e08c8713e493d43e38d8a19f493d43e183a60242003c3e30c860f8400341d382a61292003c00703a65634030864d035618ec25a81990966165406086850f0a3b0c2c680b91443283c51083d914311e1603784f92aae4fcc945468589f212c425a8d4f1aa201bc29b858d2aae1e143c587270d3e55441c4955d079233bc1ec8d00800f00ac6a78035005600dc0e98d311a8e00a4030864d035618ec25881990c9212dc2878213069a165469f80c1000e352c1b68d530bfa178c50241d383a600ac6af41d39abe3a2c769806f066201840e9871b0e4a1a84366955f1bfe00fca8980c301a619dc0eb8e5c83a7357c76980611d1601bc19881a70c921a1492d8db71bfe00fc109820d1ce60ad470d81d3286619dc14c80c31cba4f241414db79d1601bc19881d109fa19dc92080c30d961a7ca89804106863a92342c6c31e023a2c01f8213041a39cc70d81d32a72030c06986851cba1b446db55398d32544e07d815301213c06aaf8dfe9d1712d425b804f009a3ae49a08e1a87c3190c1f083e31e0236fc74555119bfe00fc0f98f04a65f013475d4f01846e3c02950ca97010e2842780c64307c20f8c1d184b109663bf4ac28ddc9dfb01046674e798cfa361a667c50f24b1190e1f183e1073a333c6dc957d0c8536de14c94328c8712c425995851bba36dc030839d1a46190c25881a10966) (ReplayFast.packedGroup 6 0x12345054685858a04b2289c0e3016e56c20f5c1eb2b163a5a1c0c48b27b507ae0f58075016e3a6420d80e5096a324c03a834f06dd07ae05b8e9900ea36f43508de12b1a3a5c20d84fd1d3201d41a784b1096a351c1ba802f1942324c2269304816f07ac05b83811d4a1d8c05b81eb07023a9428286851bc213f4ac58e9701ca03246c185130f0a0a3c1468e691c9217d62fa943c8f0b00e4a5c4513896212cc0a98155094a3a6a1c0c1eb016e0e040038d82870307ac34280b71bc213f403a8d870f061b34006803909a6084473440b780ea193431d84b1096e02dc027878501ca00b41c0855109f216546c3858d0f02330c67786950792018a1c0c785016e1a1407280e300ea00340d58199034203045d483ad0a260e5c0b883991b460e0477b45139bda144c1088e6c9753012425884b72aa633044fd867901720f343be8d6d09fa14aa3c2c0070ec6368c00380b70d0a13e403a8d870efa1e0c33c86cd2aa60eb46b68d8d005e4904ae082331ae502de05b80071a4d02deac58d5101ca1e146af95570b1a02da3c2c39d0732349c6ab95491a9d02de0d584b1033212dc66180b719dd1a16106800c841f55e454941eb841e07ac6de86851a8507ae10781eb0d8213ec072803b068a1c9436684d31bb91b060038d7c841f07ac10786c100ea13ec0188685000e1a843b18d6d1b46543c0f69241051208cc6bb8d730e5b0b7cadc4685806201d427d86848d8313ec6938d31000e00cc26980e527f5083e27d80491b7a039401d83450e3a19f4a90852c83d713ec024820f007a1b046bc800701ca0d14392871d0d9a19f471781eb0a5639cc71185850e53141435746c1841e00f427d85f5024a1a8407283450e4a1b340f6828d0d82349c7178d3b2746357a360c20f007a13ec03a81250d421a1607285ea841f01d427d820f1ada36f4072803b1a4e17aeac78344841f083c26cd511000d083e03a84fb000e00cc07283450e4a1a5c10785ff1a61083e107800c89af1d443ce44d3851e07b21fdc50525b613ac2b443e1998633bc1e48a0e86fb39e438e400d87c2385400686a11b7a50ea006c07501ca003470684fb06fa0d1439286970bfe34ca1efc2df06010dfe23584d71c5900361fd8e1306fe039403a84b3096e34cc01683df1c220eb40068cbf09f211ac70d839d1c2d0f7e69980e3035606640d083971c2e05c46b780c107030554a6c400d809e0cbc02484b5096612dc1d688f3197a32fcaa983df0e5e1ca4006838109b10fee07280e307c201d40d384b50c9212cc25b833b07ae4adc15b930f07ea4c54275801f05720e5470883ad197a30342e28105269210a21f0c1a7033211149b780071add0dfe25a84b30192031c70995871c0d0df601d803d1b7a373a072c07501ca0df41bf83e1051e0fecac5840d080e3b5ca978e6e87f700e427e8d472a424c121f0c37f06fa00e427e80e500ea0f847238d4687c3562c01c84fd080e391c6a8437f86fa00e407280e300ea012425a84b3096e4c7419d92b707ea4c3c73080c3003e165c275828d072a3b546b284fd03a20cbc02781ed0d8619e433b86c106fe554a1bec37d09a6380a1bec3e12b1637bc1be8e1287c303942038de11c1a0df6107951081cb0cf407180750356066425b83e107f60e5c783837d2b160e74aab80c11aca03946b68ded0bd637fa1bec0e31e0e0e5c326863b06fa34c4693839d0b2a357c11b868486fb038c7838397067a06ac0cc80e51ada37b41be8dee81cb013c243832f0092074427e85ff260a1a3434b868f0bb619e43c186c52aa60d4c29581ed0892170432e828f01ca17a433b87a30e9a10441ed86c106fe16cc76a43fb8e5a0fec2028def1aa213f4017804f00ca1a3434b86790f06554c6c383ad1dbe0e6476143fb9bea13f45d486970f06361c1fd472d866a12d425984b7256e562c1fa930f003e13ac1ca8e031aca398476a84fd005e0a341d681ed2aa61cb436543e180ea134c1f085512aae562c0d58199041a34cc709858d01821e146b74ba99aae280e01685fe8d4f16542f5c0b9075a163450144d381c6387c107931487c306ac0cc958b07c20fec1cb839d1b46357c76f837d1da50fee0d581991aae3b6477b83991b2e3b241bec0c106f90f86ac580e3035606640d084b7090e10146a88edf073203046c881711d860eb405c815512c503c605c808a80eb03c47078075041a0f82078c07507c236f46a585eb1d5e0ccc742850d07f6134c0078043257e03c427387ad0e3a19f435385b489a701d41f08dbd1d0a14341fd85eb1d5e0ccc6a5802d09a603c43d687250e3a1a5c33e86a70b6a139ca6346a78092176c97944d381c6069c0cc8daf06990fee2f58eaf09a6101c75880f1008639721f0c4b5096e2ea203ac07529e903c625a84b71dcd01d66a5802f09fa12d425b83fb1d6201d40788eaf080e101474283e1268238341b6850b07c754a41b243e19d223acc1cb839d29263ab475c82371c5e01bc1f040f1ab163a1203ac07507c61a9a03ac0c9018e03c475785ab00e91a9e6a5802f29810f8e1fd8eb1051e0a347428e0900ea16842fa92db0422386c1f18d4b005e13f4717949287c713f402483e28a2713f414794eb0016398a269c4010d4d0fee07183e98332069c222812a87cf53fc0f640f1896a12cc06180c907f63aba024c5170a2a352c07885150a2e)) (q (ReplayFast.packedGroup 6 0x419c8b8828d218551b61798d5aa68f193c3269601268e082a5f2c45b17c9271e06f83f89347268ca3689e69347271c16082bf1345271e4e38766ac234a344d4560f8b82270202fc35900bd55ee32086472af5091e04e8246ac1b195463e4a6189322982b05c51b06d558262d08282ac0f02941df56058cbe198463c4e638a02398ab01c02f2522079ab00c0592bd957fe246849719293a5e28d83628df33a5c37c55a7ab6a569a605c2c1181557f66258c5308923122aefc5c318394ff60d895df27fa055aaf6c64f0c82193431c95eca4ff193c32695e52b0249faafdc00f002202c2afcc0db05c209faafbc05706cd57d62a3822aabe70dcc1bc845b06d557c603e81acabdf116ca0255eda61a082a99bc76d07ae4cdaae6c5c12b9957ae22581050f8957a60ee81df118e4fec44d55e7a49e5272ac7c65f2b1d1f16246813b0f89544e19d948f127d3b0e24c95131d8557962a38228abc716cc91655e1803a0d9a93bc10d059249daaefc1b10635577624a8736abb706c4aecc7992a5a4afaaebc4e709d6160aaeac5b124793b7e1778edf05e155ce24d9572ab9f19540d995cea59f04e496755d38a7a15a2ae8c1db03be0ac2ae7c4992b1f563c25e55cda956181cae5c7ab0c3557262568e850c0a1d7c3bd55c7805e4a4473c4a158afe28529c2c4a32709571657b8aff08922bd2ae1c20100bd50d6a1a879cab7b0b5431c864708ca17f2adac33b066e10eaad9c1df067616ac27a55af908a211c27a55a7822e1102ad0c14707f1567e303861aab3b06cc4af559781d2104aac7c76d0ed61e7c3c785e92b0b18a497a558387ae1212a78c44129e210eaac0c079045555fe9838484aaf712140cd8442aaf3181409d95738c3655be9d5815aaaaf1c0435e4a6194c25272aa4c79f0f1e543aaa3c1470942120aa9cc2df045154a6530957aaa4b0414214497f879a25faa8fc2c70bf125fe1e3897eaa274aa425e4d1b9a36440aa88c04f297a49be937806282c3058479b550f8c3218a42f454fd8f1e55eaa7ac659092a12f2a79c4990e6d53c608983f8a9d7066c15b54d980c619ee347867aa9ab06cc9b454c7890611f40a593069a43348487654c1a6820dca152c6f70549024e02780931bc952e601794f2a96f05440a483f8a95f046415a54a3805e00d478a54a195e60f2c4be4687807a1a1a9a7c0db269d526e9d99554a9271d7c3875483806a49d4a8b547f806a49d4001547782764b24a1741619e420a347aa415f82be05ec0b0547581d24cd25e2cbc5136a0f245f4546d93760af44d354358de6520a9fdc15105e94f4695980689dcb3b9410553a38a2e55549ccc6cf0a55316e62d83c918f14e1e631873719dd4d862e18e0ca6bb05440a383008867016c2198368a69f0b8414253498d1a018a95fc6550bd12b6695f8ad905762bba9a2c4a306054c3e22b9404a60b00b479552f385ca08b295fc2bd05822b3a049d30100c5023e0ff8e6e8007024c001808e960f0f2458352b78e46385a946c2c1234d095612a85829de7035c1414ee7aada0d0a772c01904553b7e03e822a83d314040f44ed7895a50d213ec4f104f9384e2e78e129c1b19547064e63851e398a154c05905513b4e32b946c9d8706cca3f4eb389364d723e1c44b0f850df6246837c9c5f00d471744d38072134a758c5050ad13abe27d934e9d5b00dc1a24d8789f2361a74bc30b29e13a4624694769d0b12449b047bd89221ef23ddc4a90f7538de2818e369a8704546a14e79805e557a737c10d2add39b601e95469cd7173ca504e5d88ae526a725c1e12a49391e0d893989c7f071c9e8479b89424e1a0e4c1c90f3538660718dbc801b003470c4e37807a0d0a716c1df03ba387e17d83031c37051417a4e1789f61dfa70ac16d01f5384e27984f1022e009c1ae84409c23033c07d4e0f871e02a41df4e0d889a55ca705c5c30545382665489f107923222703c147090138160e084c29b9f0a3c79b4daf80b60d926bec19b032605c26b9c01b0226528a6b7c5450729352e02b81ac9a87081415a4d338a2e07ea690d189051a422a68dd193051a425a661c5a50509323625b80a5035907ae22581ea981b12a42568d02975309c414a4a158af613d23d6c49d07164d542638191032a120c32086d28ec7073433984c48a2706fc195437d82760a9e0d9815c83d7197ca3440b780ea06640d080b703d6562c1538d931dae001c07180e506fa05c40038ee502aa193431d84b1096e55245498a891d8a0e642ca83c715290df6326863b096e0e5c1ce8ec50a263baa153c1eb2b1601d4326863b096e0a9c1be8d911db2001c1cb839d01ca3b0c76f85138b2a0eb42c68cc286fb01d420d837d01c61d8c71f437d80ea02dc20d834f096a1a84072837719250a9e03a82a707fa106c25884b50976337a153d58b016e3644ad9800683d702dc28980071b260a9c28986a12b1a02dc03a876303d60d3c1ba8dbd00ea0cbc3d68dd51bde0df420d8599019a0ffc94647ad89f600f41a1871b0e4a1c743a086970cfa52dc3d685ff1aa234ec20d94ae8f5b112450a437d9a6237bc1ff87ac854f01d41a780b703d6144c6de86a10ec656340069249054e0dd4324863b0bfa13ec5d48df11dd600f41be92c29753193431d84b1096e16545d485e328ea32ca5d4c64d0c76165425a8e6f1ce6106c2c68ca28f0b) (q (ReplayFast.packedGroup 6 0x10fab84c19d076e121221dc43d0876068c32383c28993071c26453d9a7b20c6ab83c3570afe0f0ab82c1c70ac55c0e1de83bf0c8e5c060d18442adff18fc31a85f897bb0ef41df864117b94b5e23e847f0c824b5ab7ed4e7250d4f060a893c0adf712ac2548ce6adf312b42548cdeadef0ef4369842d06c20674b7a8484aaf755ec1de56f58c16183c27a56f38aee1b4ab78c0a507855bbe020834caddb03bc67e56eb8c8e0ed422156e38b1a5b8ab74c66b09815b9e2a084f48e6300dc1c2873106855b962c88650adc712bc2548383079e5b8639d8732adbf12bc25684a919923034b6ec5772db719a42ca56d98cd2172c2fb56d78d961a5400056d58b1a3a7ab67c4af09525b3ab69c45325790e1625784ab0709369e00d93069ac702e4b62473f9ac65b4c39f86971b4e00021c1c4af095614dc1c156d3895e12a46d383d0ada300b471c46838d2e1cfa1c2c06f07090f9601d840706821a0c25584ad01920f92b67c58d079d5b3633792b09b4f02e46d3524f895e12a4927421f8daa01cc10f813d0ced5b2e2cc8274ad93178c29856c78036081413f43898a6e0e22b62c02b00c5333e0218ccea59b15dc9669448ad870f341e58bc2ad830c442e68650ad770174b5d56bf838e130ab5ec5cb0bf148e691c820aad77148c1b356b98ba61102a18c2e728615ade2d282808b47169c2d18650ad63173c32885a70885493e71b96b1079d0b7692782dcad6b195430393e32d67493c30d56b18e7a1c7ab57c59d0b361942a96c1b50cc254b418d56ad835e021c0ae56ab8a1a16dab54c605091e185a9adc09d26b55a9e359870f062d5a962e485c709e95a8e166939ead43172cb4fc3552546068c1e1569d8b9a023ab4dc45306aa0ddab4cc26d2d1302bc2c09688a9df197c16094ef03d50fc61aa945680d3172c220406787e21212000c0690002019ab4bc54107295a5628f8650ad274b840b85691874a0e84b47c5070699143e287834c898b19ac23184c4828703e407b8313014e06b40a193a6acef076c12d41c983920974b3b568d976e26a4b45c3cb175959de25181c1098e18e4b3d81c927be59f4b3b9686ad130f0497b825aacef118422b8313038212c407b811d01f20494b1880a728c206b40a180270402570c12d967725ee0f02b43c17702e2051417d545b80ae0d929c2c2c92489072625193df03825a1c9c281c90c6a59f4a2d938d018205d40b8809f1c5a4e9ab43c4a327be5a16a44826cad0706d418e54d1895e0c2c2b894d104895a060868128acff23741e587e28d9300e40f686c901d55286a508afca6f306d49bc80beacfb0ce419a84ed09c215a41cf561dac3a0ef2912d225241959ee2518e04abc313a4af0567989b613942b456779d2e4e3c1b18daf06ca139402b9461045a096ab0ec36900ae1b4aa27c1af010e51da37ac53f0ad10a8e0be817b0de905fe388870d0dee1bfcb0e82a281eb0864332856f01ea090c0bf8185289d03d637186e10e021c3416e817b26f502de05b806081df071c231866b0ac5001607a800501dd59ce19b9672aceb125c2448aa28553035c15447c389121f0a12ac54704a9597e281965eac971544b25560d8cbe5832b02c65d2c0935ce2e78d72a95f00bc38c4e2f8a0238baa10c5d7295d39ae0898e6aa15b12aca104fd99fb242b46598447194959ce28d84f4a15308dc85456538cbe12f2a69c03529a558f6b38963ca15b3f6422696529fb3325c64d844b192524e649c8237046a42b249ccfd904663ec2496c92d12720f6448f4f47a2023d1c81b56719e4a3ebc1198fd69e4b08dc792566f8b1a58fab36c3c711d559ae991840d07fe423ab2bd0db201608c48a64ebb8a063aea912d225080e425a816d65720953f767ee902c84ab147412a514395fa2bec1e38af2a16313f402792909ff7432c7fd823122853c9611a90aa9e173c947854fdd9fba42c411a8fb89e4b08d411b8f24a05b458c816823121f153ee03b94faacd310042059222accf401c86b8231229159962018f80acc701b40aa808aa5b3032496c566189fa48cab2fc4ff09f64402b2ec4fd0a02140c9054437886e1212b2dd1b1080e46eab2ccf211eee101c7c05657880e43d2b2ac3c718ad594e2248ca0aca313f42b0564fa7f2119a785cf0b04663c227a3c23122d53c5678a8f471e693f761198fdca52300bc94881ecac9b494c09853d18efe00c49e85227a41e48b41ff9226a253013c0269128938f16ac4e354d380da08c4a69564b89fe04cab24c6ff28a9591e22d92a4ac8b11141bc564382724ffab20c129025e043c233563fa01608dc86d563da01a453c11890dcac77193c3269639a8ce0fd2acac5032b2958de27e9482ac6b199418d55df8b82577a343c5030d0d58ce2e182a0ac63076c0ec8214ac5f1d54213562d8f2e163aa41c231290543de11890f6ac57064c0d180c0ac5317042124371866e0cd41b856278c0e04e4ab756258c0a04ec2498470aadf55bc30e562388ae158aac1c1352b0558860cd81a30102494a37ac6f51c151c2618385c3057a09c43dc86fb0e12587e705961d83060b6ab0dc44d092a4eeaab5c3c9188d1afe933946a8b7b16f42df86be8deb55ac37a55e7abce4f8ab0cc6ad0f055836330960cac2f058468d95111a41585632a81b505821e64a96d52d28d15616ac292beac272eac15e8bfeac03) (ReplayFast.packedGroup 6 0xaf413885c30c0e195431386ef0f3a1eac5d48293257e179c30d8619081613e407f870329160b6c16c813d046600e492095650d9503fe303865504e20af431387ab0c32186c24385c30f3a179c27c86ef17524afc2058445052600e4071817f05461e6437b82a11c16145c07e818b01fe1c242c3862d2d7e318416792808c5b102c24c80ed2c3214aa151c2bd04e20a8a313c6f30dfe587a312c49903664eea2bdc6190c56163a24fc48f0f5d10de312862307b210a423883ed8ebe1d4a1c9c1b326e1036606c873f01de16ca0c0c49f1c09036625784a901b20e4c2568cc9086e11642e584ab199a060497283ed0af60de402080fa8af712a425780d9086e330425684a9095e0364664810f072611640c08a8b025604bc5e181c5038603a462c8d2b1401130e22d92e4829f053cb86418181b212bc25584a9199a12840c044a7821e0f960dd812a830312a425780d90e7e12ac666818107c910d621a861887cb15ec2db4187837605c20c0c73f0a0a142c1d480d9095e12ac2548ccd0c5a060431384870942061c66a91e118b1061e06c84af0952335406c84af09521cfc282850b0a1a1ccc2538a8b098633442558ccd08ea121c582862d030e060431385592ade3b741f28ea2898709ac7508a00894f36846cd8d6b1bf236021f5d2c90c350e4e06c84af0952322a06cc0d907161ccc1c985b70e7d036606c85db086d036606c84a70c6e12ac1f580ef17ca32b2253c4ab095a12a467d866b19f90fae06c86390e7e12ac2548d0b0be25a8465441cb8396130a1c9c0d90e7e16841f583930cd619cc253844508ae18dc31884ab0302189c2568c6919fa541425684ab183631a2253c0d9072619cc33583eb0e7e168431b862d0956060431384ad094e33fc6348cfd2d7e121c3988c1b85720afc9db8c1a8e63186c9eb94de894f036439f859f0c6e4b921c9c4a907d612ac06c86370c721cfc2cf84ad19f60e4c1aa8ca887d71cfc2cf80d90c7218d41c583bb877a5c243694393ae020f0a06cc73f095203641f587310726167c1dd8c3b2e050eee39f83930b3e1cc41f580d90776043cb7543bb8b42129c25496af1d3e0c440f78d1d18260a64a978d1e87271cc41f580d90952327c1dd8393123237ac50a838b2ded37ae6f58c9e87271cc41f580d90e7e12a41c9850b2816325a1c9c731193e0eec1f580d9094e12a448c839287770cec19c83372af50e4e50a97132e165bd427a83930da606a41dd8650993f0fac06c96fa98770d5464b473187d60364b7c43eb87d6036425584ad0f5a33721f5c4570ac6064c0ca937f01b212ac3d68c94870b0d5421d4361857e576a06cc0d90f5a03641b09367095612b464f40d981b2176c1b0873f070a0faa2bdc59d0b3e381a1f5c4ad095212ac67d838b25ae167c2d7850b07410e161b084ad095234142558cfb01b2176c39f86310c5a0604313848707d6154496d86170b2e16742cf87b10f561e7c37f857b15360e2c1ce84852782067461d935717de589ca458d01070a103420385e51d82149c398457b8b3a12ac25484ad0af50fae1b084ad095212ac67d873f07d6142c606c38b07452dbe0a893c107ee30321f5c48701b2176c39f8361095a12a468284ab19f616bc2cf838b26c612849e08b6f153630ecb5a8219163103661b0862d030e060431384ad09520fac06c8a9b17b203a4ab98d049a57061c31382b927fa02e46954dc582a2303630982f08e870b4c0e2832a886b1edc38b831c81b30d841f584a9095a1cfc06c8d05086a16dc2ce84a9095a0fac1b084ab0af71e6c67d44358e7e12b4254850b0a0a1d0cb6f8d010af63b742038ea281b306ec25584a9095a33ec0a38c0d0e7e129c2cf83f7260e16dc99f80d909ba1414b6f8d01086a184c17a9461015e56023a1c73f095a12a428585052dbe34042bd8ea31b8a3a249fb816d1dba100c77a457b895212b42ac8b18886b12b42548c3b17b2307414082711cae163472d43eb8f5a0d8425584ad2dd90e0e2e5845925450d8625484ab0e7e0e0c1b083eb19520d540ca845b087652b4a4a43eb87060654b1143bb8c7e10d4b844361870606a4253873f07765abc0d184a907161eb41de833706aa0d8421b845d0b96194421f860f08ee0fac1cf850511ce13d221bc5b30e7d0eee1c181a30c8e0eec220845d0c8e0e0c0d183bb08861cfc2cf83b925b616bc28583a287071cfc2d9845d07050fae285834d002a13d21c2c4ab095a3a4c74a8d81019a0fac3a1838487071cfc21b924f0c8e0e0c2cf92e48707191cada857b0e7e53c41aa83b50706142c1a680152ce50e0e2bb873f09563ba450a850d0a0a3b441c196d51955493e21b84ab09520f0c1aa970519513ba625584a92e0a24ca768cea31dd210341ff8dc526223b72766c3390a0a5b9a21bc43724a13a7eb57859f0b36069421f4437886e37ae1c58732886f1cfca4b859f0c8e56d42bd857f086e13d2399c73f0a16143476883831d265b8c74f43838e660e0c7668deb1bf3163492747338e4e1c6c399873b2d9e38dc6fc4ed18e7e141428584f71da23a8c3988da0a92f191ca4b843a886f1904b8a819b071610dc1df57158c8e12a495187ad11cd5a7e31c86372d3d5c4e27384e906c25c2ab88c63907795c3e1aa8be50c8e0ef2b86c14b004d5c2e50a83bd07860e4c0d196b909e9525e32083b5292e))))) (q (q (q (ReplayFast.packedGroup 6 0xf3446e94fd11d94f9617b88baa6ff18d414182c50a2509ae13584aea68b0cdc19d85c10b8653c296bc1f526b5461e32b8655129d217625684ab1251213e19b833b109e51ac42e5011866e0ce41e3960711b923568d883ff23751d660cd812c88a311443ac834086e30b546ef436f86e2111419a833711aa0dbc47448d591aa111c80848658ada15bc482937f10c90dc6222837111aa238422480ef11dd235622288d5230d4876b889366a30f11141b888e2a15b128c412501191c211141b84ec3a9ca5a0a760c305215a1c54723490b8ade242a756d0cd228a08c47fe4e15836204ec0ad4dcd8c0a196c30d48d98a063ab246ac3370676552a468d44d291523362b483a29193021c9ff48c5846e435a461cec1202122fe2e682b091770514176489d81921b22448c1d1006a01bc9f247c58cb21f12447c02f0a02373243ac6591d851c269978e168983130419a88bf240d130644784c1117e43ea260c37110ea099c13487e3066e0ce4a7e88dd07921c24474866f268a130243ac37111da21d49bf825f2cfd21d61b8888f113a22ec43a889124ee1f8a448c0b3253e09b243ac4f1004a0cdc1418875230e17fc34b87251c6d21d6278887509c20a3444885b721212246448887504e2227c012801706720cec45f91f3243a48842358e15245122fe27884e10b6d22ee27884e10b6e3e2244ec031007a3cc2447c4e1002e4962438c56f0ada24349bf886890ab42442039220906b099c2574811866e0ce4b0344af895e23623efc4452cd512be40888d1095e2334a7e88bf079209a43ef4811895e2334408833706720f1ca3b4811879a1f7a380c4a325ad12be25781c9102112be9f888e510aa0c2c43888d5111e1954a8288bb119a2274257877b0e02520441a44af895612bc46487ad117d227645d88cd113a231421ec10f0879227643888d50caa541447288550616223c19d8339113a4f0446495c911854fc619c833b0c0e4fc245dd50510e2235432a888f11ca21541858339067612a40d98499117612f43b4876f0ef252ac9f8550591ca215419b83390ad615c41de88be9177112c45d9417118921c607788cd0366196419c833b118654149e0889d0272181ca3e8870aa0b230c07788cd06762324a018e5b1189500e24c81b30cb2111c7429403097953f619b833926a151deb0388be91cb097ca3b443d866e0cec22b843c913f0ce419d889f27822392a78c89728d624aaa56c5592939463e87f828d231d51de12e9476a92f525c24d84991235525e40c84951041223e19b833b0b861704447946b118951de1309476a8fb03a4ab954778fbe4dfc45f83cb11a10f7619a833708c20dd2080c10107ba10a2a0bc3370676502e087845b087913160e384c4a7fb12849b8537f8b024dfa9f8c89d0c0a4f04464537f866e0ce405783c4a6e3051c9e153518aee0ef298ac3cd123d4b5e9ef967ca59315441cf52a3912651ac489529d84c208aa944c6051d0a19543ae95caa5031164b6c527b859a505a927c1bb28c147862f88674a3bf46c41479086a3af396c933933ea2e30b149954393892e0e4a8aac457257908be2a582e7045d1e6624c879929fa1c3a74ac33706b6547474a4ef98a7a14fc3284ef7879a25a277ac47509492c1e4c48b07164d3ba606f926887f3167c1fc4edd8c8e18e42fe4ed9acba597c87184f921c13b4636284cf2a290b1e33682c69d934264206922c9d831ccc8174eb58a960bc2751c07f07453a8601b83429d3f002410e4e9ba99a17ea74ac5cb087d0fbe01d834282270cdc1ad8113087e0fbc27a4e93806e3a2627d85171dcd39fe281927a9cef0294b794e5b821e172c22e843e8f27185c3c9858e936f26dc70b475f8ebe439236bc6d725e1395e0e296809837472c60d8ffc9ca709c494e947d272938ce28b8eb49c17148c10892730415381603f854d045537e616b82fe9beb142c2db4deba0fe0a348c14ddf88ca04ba6d0c4050851366e0e3810d059204c26cbc5cd2d45360624994768e8719b43a146bf8d7e49ca6b5c4dd09d616da6abd4c31cfd34ae0d28197042604c268fc27122e1347625a93f099ff1694143443988720daa67ec0cf01f604749a84749897a105c3a4876a99f7196c09d849327fd327e32f95ea98d3121ca444c3b89b6139c2db4c1b846a45125e3c22700f257c2163c2c7175317342fe447788ee0fca398c5010e612806b2d907093fb0334b65493987425a5c1d447afab6a10fc0d680d529191d7e8c2828d210d1d4e27f84fb24651cfe27d91028e670ffc8134731806a08dcb7e4709a3ae0eb48ef470383ba59da377c93922aa438c11890168cff4bc436a86c31c5d18b6187830d05f639da313c5011bbe38ba149c2931bea161e70c82132629143e0ea806d0ced0cce021850e8527355c1498ef885b302e4a4142a3978e1dfa149c293096a12dc026804f13f90a4e6cb82931d925704719806d0b0e3a6c285958b1db20ccc16c80cd0c4d0a4e6cb833100de0b6414982a28c4f569472942d9806a0b640e8867f0d3a4a222c3c68705b30b6477b82371b2d0b6677c958b1db20ccc0e88d97006a08c471995c10a863ac4764858500c202dc003806f09fa012429582930efa19dc0268d568547001c6cb42938192031c72995ab1db1062e32d82c10f321c44aa4870e82ff1964a94413d89fa39e49f4954e81ff) (ReplayFast.packedGroup 6 0x15bc3c8858e904b09e417a4821885a4e3a40ec14527ca0bcc2d4937e903317b42f88650902732d454084931951204628b84fd0a5920265e783cd1359201664a8c2d1926394c60147dfa6461f7c42a47ff88120ff490247f38922126c24b8d0c8fdf06cc0d881af13c51fae0ef81dd0c260bd23f1c1b1035e1f723edc4990c3915b633485f689e350a423e44c18b8a219a1b7c0b70bf1005e41284f1002e0dbc260846311d209a480888ec89e3209400b87e301de23a2276c6690bf113867858f14895f19b4334826c893f0c1409d953e887b173415a43dd8cb212f219dc099275e5ab219cc2f70a250cde160952c866b170c15e92be84d70f64012c42903064d6200bc025002e22944938337123620ec47b833b06724f0448b848b06de0cd41e483c70fd609ac48f4337802e0f744704017804a005c19b843d07ba13b219bd44d093e009419a8337095e129200bd44d093e005c27884e10b5e009419b8339067648541d687db094a4f0445688a129fa581c2b647db8ffe1f6c32a833709e213842d7833b242a005c1d68ee106de488424f8025067210f4230889f11ba204c47183bd0b8215acae447db866e13c427085af0676485400b83ad289a127c0128339116e23c49e084a5066e0ce490e89108e0318e49b3449fa89a127c19b84f109c216bc19d8701242a054c00b902700de00dc7c080b9009e566a380c4a10946127c00b84f109c216bc20387010fe60f643ed4701866e0eb4845816d23b9127e24f8701094213c427085af066a0cec902849f0e020ce419b92fd0fe60f6425187db8fb653f43f747db8fb61fbe47c941711b91f6e19b833906762044b8187ef0fb624aa3f9c33706720cec47e84a3102253f4b8189350fe61f6e1e6892c8e03127c00b84f109c216bc19a833706720cec9b8920925fa481423588fd29fa59f224fc01709e213842d7849f0e021f6c19a833b24124814235881d0936544a3edc4f109c216bc0128335116e22a424792088e0313c427085af004a0cd419b833906764f045ee92fd1141127e27884e10b5e0cd419d920509e213842d78025066a0cdc19c833b25fa127c25293c1114222b440894fd0adb1f6c1e688ae893f0dbc19a84f109c216bc9038025087a15b41ec849e8adb0dbc19a920708c2238a00bc4f109c216bc19a8339240613c427085af0672408c19b9213002e3dfc05c804f0f82140c92c90f289db238c1ec889e895f11a41b9889e893f118444f43b38b860afc2f442dda93a4c6499e417d8aa21652012c17d0e0205f401284f109c216bc16e836f23e6118440942dd9bf200943399367102505f60be80250ffe12bc4108819292e195430383b32c36186c0bdc17b05b90ece01287ff095e208440c83ed11ca202410c880482fb513424384a102fa0ecca0b88e08767121c250817d0ffe12bc19b833b0766127c2dd93f8893f121c24f84a90caa181c183833506721dd43d5892f0c2d127e1f688e5066e0ce419d849f2e0615b44858856893f20d41f6c6070372586a1d9c4af0ffe0ecc44b80ff110105f61d984af0ffe0dbc0be84ed12564d1449a889710ce0fb424f44ed895e1ffc1d9817d1052225407f887a82fb21743ff84af0caa181c183836f108e246c48b8913112620ec09f88f702fa1c543bc857110b613b447243b38ffe12bc32a8607060e0dbc19b833b28d621741d988471236245c489813f107623dc0be87790ae2216c98d88e482fb1dbc3ab870b097a4e240be83ad085520ee40894fd262a1faa1d9c337067651ac42e87ff095e195430384f109c216bc1838339107624ac9a28935093e0f64385921b242a1de41d98865120a53f44a3483b895e1ffc19b833b28d60a5c32a8607105224a409f883b2c36186c0dc87ab11ca1bfc9ea884e9053217425787ff0f86170432a86072c36186c0db81b90f561fcc47294ab102221842b888fc895f009441484af03922532257c7ff124e21e4257893e90f300949fe8828895f1f0c257893089db0afc91a44afa82e23c2012c7ff06de009449384af09da253432f81b3097a1dac35992cf111113b601283dd11e112be19c833b090e124424b893f095e2532012c15306720cec0128487292e124c24d8917095f4f0c23e81910c6a131a012c7ff0caa181c0a9836f004a005c257884701f621e430d862501fe1ec448d88930f3e071c2f482b92d0112be27884e10b5e22cc19a833b23da054c16b84af062a0bfa257c4e109da0cd419c84af04ce2332459c15311dd21a602794d8895b12b4ae6467b8cf60192423c7ff066e0cec423486787b25492423c5c10b864a8a412c335066e0dca2b6c56d0ae2219a3ffc847129220944a783cd0ffe0f1c408890c904b211c4a4836f066a0ce419d8869278222cc4aa86591246128441281b314c224be2a883a29247211c4a4886912aa196419d8339278222cc1b7833526e220940d992c914c123be012801701f521a64238949127653f4486886912aa211c4a4892309120dbc19a833904d70e8c2a8826b10e3196499e9319285d21a61e487fe908f211c337936711dd211ea3b88e510d20c2ca268955093a24ec30284ab230e42b4243894f10e2248c19b88470ab250bc3da87ab0e161dd474285bb261e24baa3bd44d12aa127449d8605215a121c4a781b1108e15649ee544d866a0ce41d053f1a4b208523f1c7e30792)) (q (ReplayFast.packedGroup 6 0x219c2798591104e0b6c465848b0976231c8a4814702e50b6e0bd84ef08e6138c2b493df0aa216c4303865b05b6211e387878f0c31209e43381cf012e05ec10c84e309de11cc2b493df0b6203d4382865b05b61c3437093ef1202125447a470591961f741e488bc82e74d5c1c583bd032a11fca58817282f70a6c2d880f509c613bc239817b0ad111ce0e781d903ba58f20bdd3df1156125445140f5839e07640ee9671039e1c14433829b02f6226c07a85b103b211cc40fd0d904624022239c4a308e51c16433829b02f6226c07a85b109c613bc0ee914b229e15a49ef8473894222ac45381b927b505ee0e7809703b2138c27781dd043221ac855914b08e6453c2b4839d0b0a451c281914d0a2e55b471b40f5853616c40e78867012e07640ee80f5101e203410c96710c0e196ca4e817b27b903d607a829b0b62073c4338097104e226c10c813929021c1c38286ff0d6e1b9c3d596ad108e1f74467936b103d209e0e781d903ba59c42d88e470fb71c3c3c7861e88e7073c0ec81dd2ce103d643381cf0b620a6c3ed8097101e206c40686050432515409f80f50e0e1c1437f88230e161b9c386847327de087c1bd8e7710291f6e14d85b1039e219c04b81d903ba1f6c46388a70cb60864af39643046e42aa3edc29b0b62073c43380970c0a04ec3ed889b0432520438387050dfe1adc38586e70f565ab423988470fba0dec4678e77103f4fbc45e47db827616c40e781d903ba196c0d893ff1e4a4f6a19dc81f09320cea14dc091039e0a6c2d8865b03be0774176819105de18d430081450fd6076410f96710e1e1e3c30e8487098e1f6c40fc81b0916207a3edc61d0fb60cee24989328537077c0ee82ed026a051443c87eb0b62073c43380970616076c463888d101e12ac24980910fba1f8c043833b1f8e0a6c7f24091839e076427184ef03ba0244b1e45b1839e025c27981df09c607744438827116a086489a82711132454444a85b0904f58c415c886711ae025c0ef81dd05da051441381b1062e1c343f5893d095621e444c82ef0c02225c400830b05aa254c33085c30eea15bc1348950912f025c0e781dd112e22d410c889f1132225427984e30b62454244fc097039e077444b88b50432077c89a8271110d225e43388d7036a025c04c81cf0616077c0ed81dd0fd60bb443c8145127a04d444c88270956021c7e38fe505320a6ca9e83169117222c44a88b08f8f180430286072bd10b6ea2196830fed0a7638686e10e2a0c2c04c81b50f420a740c7421f8cb65a0c72387c8839f20b443388331092087c40181cf1c8e1c3c3c781df03b6225c45f884d105e20f445087eb1061073e723870d0dfe1c5435b81b1105a073c41887eb107a50e441c421f90ce2124419865b113e20c445282b906321c3437f882d039f181c3e381cf059220ba0e7c09703be07640e781db03ba09c489a90bb222245fc16d8f4b043607dc73c802f043e1b0a452c89f1062219c41981df03b620b444b88a1117e20ba450c2bb1a3d227e0ef81dd1175225e27981df03b2138caea489583be076c16588be91271cd4a7d4889916a122c45348818b821dd243dc49b1145205e247881690f3077c0ed81dd05de0bb431f94ea90d7025c0ed81dd04324422433c26510cd2116416884501fe20c2433c2cf04ce21ac433888290d70b3c27981df03b2138c91e87430b61219e96587d3079a21fa432c13928f9217e824828b217d20ae0ec81db1095025e04b882b04be217c43283c904c21fea432c6a304c22422415c82b012e09844a1825f10bd1c0ea4e93db0e05218e22694f490c3196cb41485f9056025c351885f10b7216c3fb485f9056025c351885d879a0f2c480485b878e1f9242cc1df03ba386a415c09704be20aa41bc1b52c6920ae42c81df105618d40ee81db012e18e412d819d05ea19cc32982610d46216c42b81d909c613bc0ee85692c7a20dc1e5884290b7128c92148598392077c415863503ba076c04b863904b6067417a867305fd215e3fd87dd0f9220043f387d926fa126c9eb959e9057025c9b3882a90a7245440b8839118224940438cfa907712741ca482b838e1a8c13084e3004213bc00a84c7093a0d341ca84e309de2332381c7f10fd61f62351c0af0b021c0a04bc09710761a8c42f88078fd60bea351c86b0d46123c42c46a390d620ec429865b0d461f3e18e870f0f1e3732351c83b10a606e40d888630392201a04bc85709c613bc048883b0f9e214c0ec886b0cb65a0c38a86a310b620ec42987cf036a09b42c28097017220aa42dcfaf01723ca2415c82b03ba02fe1188f42812f07640ed8faf1f8e402c28b84fd0a564e8c3be80bf24b6025c0fd485783ba20ac0ec963c90a313cc27185b6909b124c6e6484b85aa085241dc1df03b620ec8b8884c907720ec425484f8cae156430c483b9076214413881df03b213bc0ee882b04ce213c86090a71d6242fc42ac2351f55213e41581df09de077442a884f1d6244e41188fea90ab20ac0ef81dd046608dc7e9484f83be077489b82311fd1211e32b94ac9077077c0ee883b05da0bbc0c88635280d20ee42581df03ba4f9440384f30046138c00a88590b6e03ec074831f03be41940ed90512656213414c90708fd705443f5483587164bb22bec57d04b520a600b81c301f25234060461f8c42188c30f47918432) (q (ReplayFast.packedGroup 6 0x244440b44558aa24ac20ecc7c903b2115422fc6710ac511560ec826703b20054958845f08aa0764048855110f60bec9ef863f0c021fac2b688cb129624cc0da93dd091e24622b6c55110a206dc2b688c711ae1964245861d0f6a1dbc25e84450bee234c47888c08adb15440db83170e1e1e3c333856d127a229448a456d836e0c5c387878f0e2a1dbc33381d910a2182430e931b088a15b44a987bb12491826244848b1249117e22a81d904ce07642b187dd0122200417d93df0fd61fdc3f881b908bd158e31a887a88bf00540ec857709161c0a22ac091123e076622a845f10a2024407a8325063e158c19c81d88ac7024418f856283b3077c0ec81dd22f23ab441782711061158e428845f0ac602440ec84e309de15a418082d7219a472c33f8ffc853b18c414e4455852e117c22a8851012e090404884f303be138c27781db09d207741368895063e56bc2b182b1055e086431f819b05ea222a22fc45510a2117c415809709e6138c27784e92b5e0864304445f8e0a025c22f8091048209b4421883112460bdc4018849035e04ec32b88388e0b138c277856910a20764304870504621f2e11a91048e0b21440ef87051fd5115622a87c9857258c2382c85103b20a247e0460983be07640ee9139051242e222ac097048202440be84548b774f2473c445590a216ec22f80970482077c0ec9179219a0a3413681df03b611549958843105e200c32e8271035e248c423884888ab176c0ef81db265611522ddc851012e090404881d903ba09b418f8eac8ac707748a2445f812e0c2c0ef81db03ba1fec2b7845f10561ff432e85630fe212ac38287d705620abc2dd863f03360bd43ec8609027e1f2ca3d93d48e0b20ac3fe845f10a207640ee82bd1d5a1f2a2b1c82b0ffa117c42881df03b61fac3ec932b0fae0af4138917888bf024404b824102f9115604882f71089087e2e585fc82fb0c7c13640218cd61b4c1de81950ac6117c22a8368802b087c01080970482007405887c902fa1f843f3801504ce1c1200ad423003a13a41b384b1012213cc0ef81d909c6008427780151172236c1869489257a073424e8cfd0b6e0e5469083ad0fdb077c0ec908d23160a3487947e7921223ac46783c92836250a0bec7c9043e1f840da817d121223ac1e489430392208c48e80e9116212744a889370cb6211a0bec7e7043e4f7c18a809105f621ec3f586010c6a19040be8901121e23d4333944327ae22920bec1b50792252c4998919091e05f49ed47e7862a1f9618180908f93087c3f080910f92220c43b83c910fe4f7c18147e3812e086404c88610e1a1b84121856b0e1e1e3c303865b0b2a154430c47c9843e1f843e4826712111f261e487c904ce250a3e4c2670ce64d9c475421f843e1f8413387fa843f087c3ee88010fca1f843fd87c903724f7c3fb47c98f961f7432d87e70fb21fac42c87f10c6a1904381848709162ee43fb47038fba196c18e870f0f1e05f4381421f8fba20043f28091012e1f243f187cb05fe1fac10f87f10e1a124c67d885d27b51f9e04b8219288a0c723f0c85b102a1f8440087e70fda215c0e487c890af1f742c2865702a6391c42b870f0fd61e3ca3187f08fdb522495e84870946127422f84530fce1f243f887fd25121fb240ac3cb11b6243c32b8815283622f240ac90f2d061c3c3c781c91162205424e884d11f520e6302947d1071248e41887eb107921164248845105d247e133830290bb1b8411a93ee90b7217442d491b8ce64e5a48bc4a1028e06f2489c05b1a952446249944e921b0544309948f07ee0bc2485c4652ae124160a0817091fb18d4a0441bd837a05c247cc1bb262e05ba47bc0ad004d23c60db961a90cb181c43248efa9d20d42123c571048d1afe35f96bb284120a632386390bf114c607b88288a5f14c4265852e91db00b4032451b8a365a52474c2c12bb1005e00b96f4829f005c0a74141802e0502472c0172d49050e00b814291c7005cb2648e1802e588246ec0171429233600b948c917f005c9d348b7802e4cb20bcc01702f122d600b92549167005c9294117802e045a013c017004d13d600b84f49163071c5cb48af83be07640ed90a5051a444a456c1db20a122a61968ea1006e4d92453c8db2cda239a452c4950c35228e11982371f85227e7d382352135226e88682311f9d0b6e16d83a2913321fc245887c912f00dc1a042dd8cb60b7243ac1b310e9223602e8e0a815702acae14827849a209a43dce2d012109f6279827c904b052441244398a3e10e223bc5a708ed21e62308d9a8e7f140c39f486b858a395a0a5c4fd09a5019e0a58066814f005c1208097014d219e32a950e908f124cabc48278a8e49fa406c3091dad09f62e8827c8b6314749a3405f815a017a239c1b128710b6e1d484a107290a6e27f855c839f025c48a88c112324dcc41c417b827e4ee2052c0a50da505cea2192ad048903d604b824104d902460ec81dd10ce073c2d8829b01ea05cc048967108e605ec16d865b043e181c423447390ce073c04881730b62025c0ee847304323f5c406880f010e1f72406c0970432087c38686e10dfe4fbca2a948110361eb440a447382e603d414d85b110f6203216dc80d093222aa0bdc80f0932232a0b9c4e309de11cc2b48269012e073c0bd821903ba138c27784730ad24f7c07a84870b62) (ReplayFast.packedGroup 6 0x4b646f7958b1c0512c62c380071a8e378433f9290816f02dc2588e990b0e37c40d082931b2612d41cb8ec4896b001c0d082930e620e7477544b18b0e37c40038eba816f12d46b284b10b0e34c400385db00c202dc024881127d61e0c01e86cd1a8e161c698800703420a4c1ce8d27250e357a25ac5eb0963001c3b386a9000e12c425a86c1889a11245ec46a9800e12c425a86a1979e112c5e546939daa36a43988f048bd7176c00381a70332018402484b326de49c2259c02f27d50fa60d381990fe2038c09440e5817242c203ac00700c202dc25994ae801b01ac115400780ea084c03a8007024a1b041f481a1052603941cb8ed51b5200343f281ab033212dc35080c113fd03961f48dcb007200340728693263a140c2f586a0801b001c07283e9096a12dc36086a92682003435083e30d264c740e943e3896a12dc1f146c187d2380a1f1d34d06da136c1f146a987d23af2350c3e91ac91a4e1f48eaa800f069c0cc812b01c60fa400341d3805e074ca3c43e987d206841498dbf00ea54bcad841d3a566074a324c2370d0d12ce94781d287d30fa474680752a5e3a021f4c3e901c61b021a3c3ff067d074e0178e3881cb0f5cac5958d0fc901d603a80e51ce903b600f822c81cb01d40728e41034e19242d080b703ea0ad4924828101da1fdc6eb82df1c46569428585051cd239cc119868681db01d40728e410b4219240d380b703ea0ad4141801303e5039607280ed00c201d473a828d1bae16cc2ed804900ea34fc4db8ccf1cd103b6072828d018e038c13781a1052612c425982130e0654bcac580b70e0a37bc2008d31005a013447686930d52074c07640e58d821fec3504075868e01846de8801016e03946678eab1d5e1c9434b80751ac920061a38dbd0516386425a84b310023984ac38ccf263a3aaca488d6490030d1c6de828b00c207d415c85b30bb620040248ccf1c9226dc69d48018a1a19240d382b50b420a0c0099258868f0d1c400880a8ff706846df8292868f02dc15c8649034e07d415a87fb05721fdc0d082931016562c25884b3094a1a840a9828f051635b46f78dd5006616842db95370502142c6ff82df1bc2374c2038235068d202e701828f1b951fee15c8649034e07d415a87fb1003038c003c0071b511ff60718ece8ff70ae40d08293249236fc7228ddc80eb00b40328a0300e90dfe393874106fd1fde6ee8db5051e39923f2c4b3096a1c0cac38ee28fc725c44b4848b12d50cee19d8cc08fbb2a4c547844b152d0dbe5498a95079a25920d0c1a10fba0dbc97147dd896212cc3f987dd0912123c55647dd896612c43f98aa7092a2a821b7c1a1096212cc1b7957715250dbe25884b31b8d0686243819903420dbc0b8446b88d62f3a3ecc3c918ad1f1e62b83c913b911ae5de83c913590ff66788ceb091633e21b7c7e51c320dbcac680e307fa11ac25984b7197e06ac0cc8eb687fb563407180071b220ff46c98da9016e0494718436f89620dbc071958d0966339c3f2846b88d6001c3ec8487000e1f1c1cc8d8c86df5634071836f0fc61fea1b7c7dd01c612c4259848f17c20dbc17b87fd0fee0b443f847fd81c638640038d6d1b520a24adc8d7686df12cc258848f17c2069c31d864918e61ff415c82bb0582308468582b503ea0dba3fed58d01c61fc43fe83fd0ff51ff60718125000e364a3f8c0071af11f963f28487033206840b847e58fe2038cac687e50ff7001c6c847f7896212d425992370b6639d40928eee8fe31fc4244849509662c923f8c4b3161e2c5c258848b16211fae58b848b161d1f9e24a848916491f9625884b509662c6458f83d916211f8e25884b50966341468683d919e51f866fd8a0a8fbb0684243819902e91f4e1e58cc088d711ac3e995c1144237fc11a8dd28fa7348c11b87d288d7368c6b68d91046611ac74547d988d636423ebc26705f51f4e6f6846b1bdd1f26aab93d480eb013403a47c7833206840b88c8701c6001a382ce4f051a37c2381cdcb1cc20a34701467f809a013c03a4631889a4c9a30ec4a3290d182624d861a8bef44247e38231213909ae3da870b0f621d5413545c58b8a5492254c65909524b9c3d887ab0f3e1dd42c585e48ac7164cb72445fa07608c48b744558aca159c27a433b87920f2c67741d982a2184caba82f11c0a073e94b93c0802b00540ec888681eb090c31593d4802b00540ec87d2802b076400a8091012e03d413381cf05ee220c416886d02f60f3443e87ad10fd073e13381d90122220c41683011016195c2ac87eb122221f207ac1d9002a024407a856308aa073c17f87eb0675073e0e787eb1131073e2438097039e210446588ab0fc606d432d831d26aa1c34b248932839f117c24a85f7039e22222fbc48709e6008c1c581470f3617dc23f445f91ce125446f445581ea076400a87e508be12841c59355028e1e6c23f86010c1200540da845527b918262798023117217de968930688bf21bc43e81b527b6154422f92b08ac700549ef87ad0ac620cc401883d0adb06d432d831d0926181459d45638f5a4f7c2bb801d09d2158c3e3880f118e06bc043813b09265ab4358875d27160dec01088d30caa0faa2b1c09105fe19bc0ef81dd036a196c18e870f0f1e158c40d856d119217dc09a860105e917de22a861c8adb126c4294563836a196c337845527b6)))) (q (q (ReplayFast.packedGroup 6 0x371e01d8f928ba7174c29249ff8ba627fa6dfd16121ee40a2419c30f0355204e40988332bfe2a1a31ec63d0c9e1652553c489154d36f602d810f06d536ee28b9399286536d684e8233221136b627e88ce9137226c8514da98c6e558a6d1c4e506d5366e01e8e889b2708cc11b8fe09b1b13f46c64d919e5208cc7a14d8d805e024a6c4c23721a1360e26d934a9aff34b40d54d798a7601dc1d6952b0a3135de2a582289153020c4544d6d9e8608d47874d65875a0f4eaa896e107a5357e7de8235216935467fd8d51046a42a26a8cfad04663f526a7c4e50455352e6bf80009a8f15043694d3f8baa0aca69dc5d5276d34c6020968e9a5b01f497941139c26044c7354d278cbe195468a4d238a06592c8824aa39d221fcc673478b8f1612642458aa29a3f3ba49394a61861e06b4220c3e314c1069632581a508810bd630682f49a1b18fc6864919923219fa68ec6c90ad1324e2a58c929a1b153c2ea4cff8c264fea3d7c66d0f5d33f62c392da89c713bc271856899af001c1b54cc3a9da49cc9c74c9385ce08a2643c5a3260d31de1c786d2988f089c114801109ba4962610c08714bd1fee33687fa9803001c1b44bf7803e02c25eec3e909b12f2ea8d828286c3170c1b04bb99d5206545dc4bc7a98e0fca5dcd58109ca13625d4c5d503592e5e31f82e305652cee22d84a6964b001c1b24931a19624c4837440f881e43fa587c40f10012afe29f8a618c1a13d2510cd1d0ba613d244cc89918f521c62458870942b19544884843908643ea4ffc35b0a49273e0db88f10c5238324dbc48f18e525569d9806492a7284c4d68a11137e03fc4e749518912125463b47e18fc212242458a12929f071425a494d8626146c957492f89ca24ba4a5c9fb078e28324a4d4712459251e1d184a12b7d250e203902688431084983493fa8ae56fa49ecef5074524ee8e2840f236124de28d83668bab17542e884f4926b090404b831304420b9445981aa9267005c0a784828a9315240d64931851a45da497c4eb0bb124b62f785f3035924ae2ec81ac9253150c27a480d82762032493c4b10b71249617282f892470b9403e8dba92330b940d5491597ee0af4629491380f202c2487d1a723fa178c8f94909837605ba407c80f2349240647285f891f7021c53648f5823a048c0d548ed8a121aba475c37108ca3a6a473c1f503de12c415586c909e9203e40791fa91bf1a5c00048db88ca1762404c80917a123660dd874491af13ec77348d389f655b475048cf809a145c72148cda0060eb480048cbaae217ec28288e4918f05040d548c181a6009a213c76d0ed21d543ae8425084e18a40c184708f77111c3dd94112c510fae09d860507d522f645e8fbf09f23ef245ec4fd0a0240da45cd2eb2a2d22ae4de89f7057e276244cc2bd17f5225656c8abf1582222e15f8766911325ec4bb82bf131521ee43d897c910f005c23e4883a9c2079a43dc87b15e521f6322848290f70f2457d486f806a49d442e486d8a8654e242ec0352ab9216e11b85370c4d216662383cb18a11a66a8b850f0d31215e258828290a72f8c5f083c7178121064208853203a08c48ad4853846608dc7ed48518a920e52424c9bd07923002423d56b13b11a9600b848286ff03240aa803306fe1a940794391829e0e440404845829a009a421d091051a4632420cfb321d608d4857483da1663eec11a90fc90732edc5d683c7176920ce24c848b14fd20c646680c0905f06549e3482d862204340d5482385aa118c3358ba8904302e47b9481b9bd6437a40cc36d1041113e204844e902f126c97a48158936187a2d5c2491c09016602c80550355037e06f85ab2a99203e83e8f7123b6280c34b868f0e4a1b140a590dd101e333c8e9480f9c2e3dc2405c2bb24692006849908f0806421a165d4ed059649ca3fec07d03551fee2e6951e8c4b181c31247f7837e051417b816e8fe30b5409747e58a0a54dc6b5859b0b3a158c2b447af8b9611642fe4007800e244a28dc0070a35158e00385628e0b001c40c4703800e5ada364c0071df11aa6003924e8d4f001c67e4693800e556a33fc007178d194600387ae8c9b001c67f463b800e58e22f5c0072d6116960038cc28287001c0a145a3800e168a2c3c0072d5d13660039238896f001cb6044b5800e3842258c0070b4911ce00394608843001ca334259800e09621f4c00726190f8e003929a8527001c93040cf800e033a0d6c0070ca106ae00381ac834f06c4b53847283430f0466b4199800e244c1b340e5805a02e4b314075899e0e1a030c58d2505012628c83ad08421caa003c00700920ae426c8d26800f01840038ebb01ca01d4030800703420a4c1ce83970d2502de00586c880eb01d4030c0490572069c0cc81290b0e1ff2024c58703420a4c32681ab0c76066425b80b7009234c46b683e91bc20f8c1cb80611bce37b433f8dff01821a9a1f4c587009202dc1f48061024a36b419e84b48093001c75d80b70bd6012433f80e59b0602e403084fd0961012600380491b06368c1f180611b1252bc9f48d868093001c0248ea507c601840728eb88093001c94386c50cfa018402486428bd7001c0d082931a4e17ac6a383971a9e19fc3988d5e8cff06841ce82928bd719fc69380070bd64f2c46c467f816e0fa40928d2c8bd7101c6b2958b1aa112d60038de109f6) (ReplayFast.packedGroup 6 0x2e122f5c10f0bd5494e03c88f4a49f2bac59482bf15a9493601d80311e3d31be4ec961113ed307e60f82bb18dd226644c82bb0582308a925d3df08cd490e2ea939ea47306d40c55237892e1cda90ec91524391ff603c87fca43b1d9c5c182bf1735486e05488bea42b560448c521381a61692902ccff1c0a4f02901c509042947667ff8fc720161c2478751ab8862400a8c6c9651416124c5095187803602c406b43e387c636a42fc43e386060bec0a286690a1a17b40f983e3002208ac96f85b6a2ef161cb5548fb91f6276221ac65b08693e7664889f9079232d262ec3c918b93e567ca8fa10e123e728baca4112ae0f2451c5171836e0f7249dc93b20e13fbe7f78ff8a2c3211c627515b8466223a8a0d27d068537fe0d18dfea27b45047f780b91eb23a4c79c4fef9e1a3fbc018913d1f8945067af80b91ff144f628b8ff911ae3fba88cc2611c093f9688c82351fc929862928a60928f251c1d45107a3f6474c7b8870922453f968a0913d1fca441a88cd1c7235e44647f2cfe51d1144568d18f57232e44548a7c0311d1145262498d0aa18f46ac75d90c6a28b3ffc7e394911e1d44de981852a91ab23548e1511181723ff2886c5a307e51b0692586c1142e112451350fd9eaa0a2479b50f793da325c1e48c84a1e714e444746c1889a111c50d46a18ece1b0435050bfa32e1a1c8614dafad7636ba85cc0d7050542ce02084b4a15b071447150a98a72189a84dc325192606b2350c6a10ecd2c265948b09131542462c6852ea11f175415a4dafa8420d8c6d7851f056940b6aaa92b70da140a62c080af04b54046b7783a2a00706b428d85d89ff7175415847cb9f821f2c85c4fe989f613fc8e34fe5806200ec78e4fd7864a0c8c6498e7d2bca49340d682ad12310a1e06b82869dc70dec77149118ab2195c4884b0987922c227e9ceb72a6d3f3e12695f49f87124c50f4fad84d226a2792c08706f93c5606b82848a2719b42894f0b9fda430c11b91a49e0b23741de4ef9ac0a344a553c7f3092a2a9a775ceeb192d3bd682d90b9051a44e2777d63f23f511e61d483a308f2214275bc4eb1d6d3b9e77390ce9dd71cdc6244ee98912125465748c5a3e223148034cd58e6e25ea587d02d21c90f9e27e851707cd1f664ee87d918c1281e5878a0714520f2c66a4a07878e0f345034e6187ee20025c8c2e705f529665cf8b9117aa2f3c52c860709323982754cea921b53b9e8a394d31ffd360632a8d809dc704ec2374ee186ae0e3427a4ae787922b9a752c19b1d4905ae1e0934082cf05ac0b381aa9cd3053c2424d0d8c8e343266cc2852bae1692587ca2d1a2a0f2466c40d781ae39a2400d321161e2002335c66b0b653b5e83690c9051a45d2419c5051a39036e06d80d710660a022a4d5d70b0d15162a285489dab2f3c39b8b9e88eb11d41fa4bc58a7222e223bc47701c126ae5e296c313560f1c4d94ec5977a2f3c1e38bd09d873b0c4c04ba9807a3b12188c31117513b3e24b8495150d371e01b8dc69d8b00d401c8f9c9d872c441e68b128b5b191c32085ad11b93b065768737164d20ee41d83a89d7b100c91047d387c23ae41e687d29d73277439b8a0c9d6f137c2b44eaf9d9a0e82546ca8d12da0f245544eab91ba0f0a754d17f051a41ea581cb1113020f245814ea5832605ba3c5c4b90f15018627c80609c87126cacb433788920cda135c48f04d5229632c88a49a4f0654999449f8362127a0a1c1bb02852ee61298bb8876719841d948af8b52390a456c65d1a4d18c60d99294822304449d2460b8cbe18c222acea508a910e645788ac8157042c055405b80b610e2033c60b00cd3a96134801487d307d41f44e95835e3b0a448c4931d8101a674a80688f27195c3c942a380620a8a255c3311121127e255849e903b0bdc40e4e9989224a223ccc1b30f311b5e11a86d6993f0c2464f46218caa1882313c2370c4d3a360dc94ee9d1706ecb4947c7a6361f1a740c8b70a4920ee41d83a29cef16847224e75ac1a19646414e738566574445a4e6b812222fc4844d3f9a7e076c15743458cee1c6c1a24b0f880a2c3c9024c0ba612121248ac9150576302a734c0db0355359eaae93f32509053600f814d1acd39962d082f09b97043ca02864b1b9529a652a8a69150939860d88e609ae709fc6b982809cc3196c9ec413d827a3db272bc5a3110d394e08b843e94d329a454380ff14c520164028bae827b47d486c813d23b1393e5728aff05822b0a724caff15ca0afc5684a21944206b2720ce41158d39162cf80e09c870b8c1404e2395ea2bec2268afe963b198418c4b0d961a2c74594844916312c76711844716392c3658a8b0d162139065608acd29e628c26eec5650ace377271bd62b025138b6a478e2587ee33fa1f4c1ef07d1388e2268b0d88962c32591caef148a2c540d38b229c37139427585d907c5386628d8c009c2716549588d6e9c230ddc6de812a963f123c58f4e0b86b60d744994e03829e11fa43ec19f10f90dfe202837e9bff066c04088b49bf738746f74df9802655fa0a4c2f30292215c177481f903e452a6f8c6132afd37be6ed8d7b046238926f6c09d29a137ae24c8a7a9bcf19649924de1a71a06f26eec7e51201375e1418e1e99af4e3495592b919ad37561b9851b2be5374e966944900320daa6e6c49902fd372e2f596b909e9)) (q (ReplayFast.packedGroup 6 0xf04136536f9bfe0aca9b5c8f70da505ae0b58214a5fb4bf41364f01961e3c04b2c5365842a4d560ff826c84af095cac0534d85925a029a5cd5b0b720434354534783fe50829a2d0cd0d0e46c2992d1a7264a437a7cac6371f29307e2238c1ea66706dc4d34115840a045402f532d836e5672992c28f20fd4c8e5328a97057e29c2903d2071f154c861058214a63b23840985319807e12d298ac37329da0852986c0d704fd4c0e05c9602a5fb4abc9a0825a9caf43d4200904a8c9f06a432786d29c33065470c457f86ae15fc1de487d89ce21f472b48219042403a944c6d3077e15fc1b4518fa5122eda849d18f21254bce45795f917b929e646e86d2910f258454183cb14f104ae0e3846102550826443847f0412053a975d589028e192a93ac4950e91492e3f092748b9f173c9724df3a4961cfc8724dab9be605546d552e791ee0f0a971c30f04fd4ace0a78c1698ef009c47b8c76991b4acc4f24b25991a2c92190c3210ce91a0e26b93be87a3000434183d0839f073c14052b3a566278a968c27f0b520bca967c05701614b262258bda986b0f341e48c34a57729744ad83cd14bd49d695d8a0ca293452468b4d0ba4ea345c2478d0aa57728a42478a1ea56f02e49e84bf7a4be12d45fb80fa82d705ac1b95177a2ee3272188c54303ba148ca768abf0621192e984958909ce1a920b7c19d032a05ba2d3d2e50c96169a959c3c7079a276a951c3cb18b11e2e1e6878a876b0ed41b948ad915a19643318d18822f045c0d648f7815223da94dc05507854a56470812a92c70f1c4b152918b86541a947ca85089229f2944c9a9079a2ed2943c06704fd49fe08d81aa82d305a40b281aa8b0744ac91296592ca22c3a08bc3e90b0502060408116a4fb02e46974f019e0244aa8a2d14523f122d62d4945e856f22d415b526b8502206a925c73f09fa4832911c9f919720f2c648521ba1be1a1c8ea4403a1fe100c872520981723eba3ffc5a326110ffe3ff83fea40f59947bb4e07a4d6381a75ecbd509162f323ffc7ff1d7a481a8ecc489092a2f9a8bbc48b192945168f9840923a9288640492bb1d89169e087843f0c6e2882177d575138e0bba1ffd22924120ffc91142ef85de0bb42d394b69a1f0f346875141828e11fa4dbc9b718f92a86556848f154144f61e68c60944318fc3238a20a26f16e41418109025544560bb92f91ab5441eaba942a8807100c87a500587e6575c8864fef9fde1c0e14095d70e053fbe1798149033a575c85c4fe5951a25ac1e58a8a9f2b18fc323864b1441036e06d82829d3741fc0aa900e9bbb326466ac9ed079a325a5c2c3cd19ed251ea149558927b57cc1c7887b917e4c2a3ebd1410abd0fd6a66821487c70f8c2c883f50cd20f8c4a38cd487c70fd41f1887b1bba20a43eb8215299a23e243dc3f5170a118c23283e304d20c046ee85770af2579449e887a9bbb5b6c1fa4947842a45dca6694be87c70c3c1fa86691b2e09a400a894707c6247c19c82152afa14243f2930b12025bfc08484eb0a86375a1f1c3f50cd2251c5c28267042a09841f14947928e0fd4187866904d200546ee494787ea19a474d88fd2562251ca2f4e9b87ea2e1423186691b2e4e6c0ec84a5075133562fc85c98b8e172422a464d9526021c50640ed8a960bac076864c970b2e1410a4c17802e12125fcc46506f12e1674d812e88eb2fe45c282c10576305a1fac3f519aa11d276ac07b117d0fd61fa83a89d73472c8d891c922363d8c27c8db888eb11d40dd83f50c7b4c5c0b843f58c7a0fd466ad57d04290fd631e826708ea06ec0979317105e52fc3a283f524960dcc097942308ea4c2ca5f81bb105e1114b408551090e09a41cd96f300b6158c30089a3113206dc98d8de70f8f584c64143f588ea52fc0dd9317105e1d14097924b08ea099c31e812f0b66508c9858109297e06ec98b882f0e8a1114243826909420e6c1fa96f314023ae43e38ed50fb233c46798c6fac2a337a4a1c9431f4918f6637821504ce11d40dd8269002a36a431e939f19aa05949f6921d09b60dcc1bc800711ea22fc05495f299ab11d498581090c7a06ec98b882f0e8a04bc2228da9273e31bc133848704d24f7c25083f50b6622644d1931b17f2596405c89431f292fe65c28bf9057a31924a1c943203131be130821504ce121c23a82690b0a18f489e8c6f02da161489e8fef08ea4f7c1d18e0519a931be0dd801511f205949f694cd18de136cb23837306f2001c1b5921b11e93a4e07b80f902ca029c47a4e19833a06a470c4e49976a32cc1608c4e9c272a041e48a789adb013428b913688eb247c23a8269002a159c2b2924304ce35b48ec85851c2602e44d14e139ede3cec7498f649adb161488a4adb8bc640e223ac475075124f66b691d888eb3f9449e8e3f284619bc24e92b11b520e8cadf8e13273e007c23a82671c92401410a493d9b524e7c1d18fe504ce2b6c724821504c2381449e900495b7099c1d18da9273e23f42438fe506f21114252893d08f608541308e0506060bcc802924f26362b6c57886251469401618190051adb441c6b68235229a451c3849108a00b451480794cd20093f9613385850606445266ac2690b0a04bc7f2844519aa261a93ac4950912344244cc8990ece2e9415f8b86a4e326cc930c9e30582289a92ac65f0bc92e163b38b9f057e) (q (ReplayFast.packedGroup 6 0x69e0d3873717fa31fc6368c75193e29d20d3caa918f2069c684480da70e203439b9654901b31845498ce719be304c0d8880c8887119c49b8f9508851bce59185c32c0a17a43d1879d0e9a1bcc20b939501d228f27e7cc710b1a3e4489487bf2209143e78384e117fe21040008c71065e013c049868d0b1a45bc287903a8867035c2194f478ea6483427c920e9e034c040004c2785760b046134b89a5921d9a445c88b17113a5e3af93d102c137e6409813c9b4716e426f93ed1abd10ce85c95d710ad0f16702822b1f9e139421983c49b37089c11480191b45096e9c7825b20523a5a592d38d25562c92419c63f0c6a20ca6c9c3a308f238141794d5f89ce4c82681d38f0429323611882332075320e8818c7189fa13e488248df91be1cba307d48f25ee08b4307847c98b74b4489b4bff9e8e357c6c98f469617526c00048e1aba659e44704ad38b86583a4ffc1a301c223da400ce052c791f861198fe28d072b3c39b8ad48c1b2b4c4ab45758aea27fa207cb2b161626320a4c2d5081e05241fd43d181720f42207c379029259e4167840f05f60c0c187814504da0dcc22d92af0d25103e0a4816a88073aec20784032612412a26bc3551e090d5e6468c5b079a4a8a0a4c2d506f211841bc845b06e60d3c1bc844504c2084c10882670aa20ae4a8582c909ae05241ab8bed19e628a468b83371a090d5e32d83190e221c3c3aa879f0f1e219c61193bf1a0505262d9834f0b2616442c28737246a1c443aa860d0d060524243845506ae147c82a830f253244343f088010792331a341cb8b277e2f7a306c737090e06e42b3834f0aa2005424584951bf20f24306835708aa1a0c1f0818b19d51a0e1c5887c8c1b06e4a2c818b1779135e1b9834f06f2111426b8ba517f631ec63e8c6b0d060cd226bc373069e0de4222860d190631c45ff93bf09ae07aa306c5b306e6164c2c88585222a3c040a4c4e71ba6366c187860d0962387c0a44d9b85f6206c25881ef0c5a376c6cd8e829e0344541bc85b3088a0dcc2c9859108aa41541ab851f25320fcc78051158ece2e045cf8bb926c13c062d98df30b0a15447809055061e158c30087d9092a44ac5879659244a379c01788cf0792527a82ac2fb24d53c067808b9e90af4b8c42b4b1595821cdc5634adf934e1cdc4d94ad392ee26144c38983193e262a562cad3162a2c5c56280ff15bd3af652b8a5d0792256a573cae715d53a4e4bc898712f626341f6898a9bf328344df8a09258a48d2559c087156537c629f91ab0d91244e48992429a1f0fa41054c178b9a4dba4b4c48f12d1302e32a861697734ccc5d24913912234ea129c25312252a8e10784bb15452a9e1cd8c1709492a36546833a954343648be82892341296683d904120aa3c7c7cd84fd05b1253e22684491535253692f93b72bd924f624484951a1d0f861f091d917da123c5f04933a8a24c92495c0ad283d22b625c88ac8a8f06745dc42578a8e095a460c1df118124a60ee8928923b0054134891c91df19542f248ed802e302a089c4df0225239e19788ee87d7124c1f5489183be239a404c1b1112101a622c80688fa705446f84421861a253a0b5c16b06da0e641ce85072ba60ef42308421024a05dc19d8963135603a483f442182d60db41cc839d0a0e0d2c22d846124b2574c1de8015042a1f4c055824904061084499880891c33adc37a867512551f4eae983bd002a09b435781c511c204a475b86f5261211f43e9880992fe0cec4b187f3103d1f4e88a8808841f083c5538aa082d7116c230801502d6097416796790fa60e842a08e050ad2142498a8215021a0814a60893d0716253447693a5103d23b647691f8929b344476148eda8de1fcc52047d382d60b3c0e28eb7065618e431a863704ba118400a839b0fa623b4252845b1d6e4c5428493ed24b24c5c6fc48ed9d6e18e4230801511f203e407b85b92afa4b9c404d23d13551f4e167845b08c221ac9cf93b72612034ca6083bb25ce03e4252416b88b61184136831302d60e843e98125024e0b241098211008a37cc476880913563c041c580af0c7523b6189801510364a5c400833b0b0202bc06b92e68fa71f4c47693a68fa73adc3e988ed91da55f441747d3a6ca423a210d313248e050a0b5c45b08c205ac1b9850904da23b433a86f5129905ae22d826d07360f04a6084610fa605ac15c8125024e0b246f9837306261544b3c8eb7094a4abc0e78dc50842206c7808a5882d7116c136839b02d53446688900e8fa709b41cd83c1090e0c4c22281bb1d2612840b788f90c760ae43e9494b836e1d221f0cebd179d0cee1f0833b12954ece10a94ed06ed4bae2c092e7960e31da8a8d2eb09be4c22688d1510462437a552cd1115562acc2458aa4a11f4c942dc923c9bff37fc8474b0786b24b9a582c499162125fe583897f130e0f2c58253af87420db41de53a7a3aa3aec86f40818336068c0404fe58baa4dba546c9630936281a4b1ca8d1fca0f344b153a59042492a4b1ca8d12c63f9277bd675092e122477b539998ee0daa19dc3cd0675220e01a88828fa747b43e948ed91da09b288fc14102e93db67b691cf223e40b48fa4a31959a28c424c8ac6a6ff0844814826ca2933f3c0d64d11a29212642468d10a6e72b244ba83cd158d23b6284820d11da574c12d48b581a616e445a827ea6e3) (ReplayFast.packedGroup 6 0x38616782c904be084410980e1004603dc07c81c304d24ae40608831013e13bc048816d034e0e5427183a4834f201c04840e180462cec15c81c304d202cc95c80c12c564e340de809f014205bc9d0812b090e16cc1908445034e0db448b834b072e0e7480282fb01c2077c16f88310186143c5188ec081c303840138391126e21dc1e3887e8723077469084391dea35e43f641a78046070c060816f01424e340de962b25722cecaf980451baa13a441888af08ed008e9558022822718a42f3406187221292011c1a70046070cb15813080470b540d392770046070c95c825f018258ac9c68213274256ec52e865100c2010469896ef04fa03ecb1e84db01aa0664aa595c523e50186add81c3034e03049c6927704be2974b15865104260b542d984788047069c1bc8ccf05aa0ddc0e180b304be0304b15938d013e02849d0804111820d2401180612d7e56ec1ce83970ca258f47b980010d221a7480791e710ba437a030c1a706ee0b541bc81c301824e8402083490046097c16792772b760182011c1a7038603049d080fb0046027c6c185b519ae13ac2cd811280c3070c06080a1034e4e841bc804101f603540118061073a0e6470191f3154647e2030c1c3018258ac9c6809f0142069c9d08379008223040308651ab023ad433f4061834e070c06093a106f2010407d80d50046027c05088c1271a58ac66780b310e658f456291f30d062c347b986510b4e000431f86470d22153c3c4839723ea40248a5806123ed29a62db85fa8a37146c1b44a5da74244dc06984eb2b02316a518cfcf11da48cc280910291db40e48b694832205238626d96ee91bf01bc1c448a98a723a7a41dce9916411a0e3418497092a291a37ccad115ca2bfc51b836116011bce8ca9105051a4262099cd2302651afe0ed805d004d1a0e595849b1481131eaba84a484fb142cb77426594aa2e6c5da933b175d069e0e181a72c560304998809f014609f423082652b023814177d44909ba4042132c27d08c2069c23182ef2c564cc469882652afa16cc18184799a22486a177c27d08c2069c23181c32c560304050809f26624ae413282ef08f24fb426e883a88f302cc2d987031c9e4d12177cccf00825bbc460850b060658f491e8ac284fb069cb15933103860304051809f271a09f40ee95811c0a512427284dd09d6404422d88ed094a0e9213ec27d03860304050809f034e58ac99892b9088a0994abe821505de119422d85b3298201044608303247a344425f42ef834e070cb159331018209f4abe821504ca028c955938d04d20bbc7e996ff098e4cfc75b830328d90bbe132827d0386030405180a1034e58ac99892b904d2119cabe85b3042a5aec23c8da328d60bbc35f44798606237a13ec1a7088a11e4232845b0386030405180a1013e58ac99892b925564e34132827d199e4fb426d95f284fb0854a60804111820c0cb1e84bf247a360c26c827d27e911e6132962b0de6069c99880b308f20ccca6693ed060613dc7b993d123a911e60e1962b08ba2c9406080a30142027c99892b925564e3413482150df211e41d186830bda17c42a281168d07176c13480b30d06450a37cc0412dde230426d933f09b11bce23381c30182028c05081a72c564cc495c92ab271a09a413286f9299a1bcc6c1821509be142c0cc84d907520e8caa1946a8df322a410686f9060648748d348a988ce085445486bf1ae60be446fd23d107122a6b5d846710e6368ca3582ef86060bba439c30305d9214e02083a8908b04740ee80cf11ea211433f485183ea07bcb40931709b120366468ef48e0737cc27093d10ddd1be6a108d9708cd1bce233943d0b6a49cc6af468397fe13844208c711e02553a308cbff09c2210446f94bc898f59e426c44bf958e28c498d8ac0880701f417495671e29069e08f812503860b2416782d50426097c10880c12556027cadd81a70256115c59284032892560412b8e0509ca13ac2a585d9035a12fc1d24403880616cc04881c30182028404f938d04d218442a8839d008a009c06184c7252e3dcc89291d523da5242263cdf305da206c2638b8f173629545db887317062ccc2fb8219288e07dc45491468c2309a4059963d23fa3f3c57e44c790362b0a201d38d0386131c31a866b05e629a474d91f8834f070c060809f25724aac9c6811f034e100ca248d930cfd100e0e180c1014204940d392b925560ae413484030c221c0c2d9881a8c23121c2228839162a57ccb3c963c880702440e180c1013e028409281a7008a009c9c6811f08061844a1e8e450b69184628283a88807070c060809f2572100c88389388807070c06080a1257209a4059881b10723b1422d95f309ce100c77341a78386030404f809525724aac9c6811f05721114134833d0c22121c2d988512892560433f84dd09d6152c0ec82f104de0a0c009834d08b6069c3b388530df21cdc5298ba1193e2e020d3c80d034e1bcc34141a7a3fe59bc0d348518b66049415c844510a21c0e33a84a503b21c0a428c48710362c541ce963c8c23070c060809f0c22512470283a48c23070c060809f25724aac9c6826911c2441c33a87031fde18444289485074923860e192b92556049415c844504d216cc40d883908b60d24470963d1c811be65ec8bc3170e297459b8ba5272a04140d8813b0df124de5d3931b17d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9b418f8214843b27fc860821d2226464c27e8f55005e01347f580b90a5a571c4679185046208dc2c29139232a141c357452d8172565212fd5a90d3508768c988ed049244e412089ff218213f47aa821122f2097412f81ff1fd628dc1188dc30d861b1436a867d043a133c29685db122d255e27e8e2891db464c4ff90c11fd6255c832821122f23d54097814b0d961a543918a0311da46224abce5f1fd628ec51c89ff2182460c1189139046e46542a19561147a3d54108895700f20b9c17291792326008c47a826d0bf616142b192cd134636342eb9341231128f617382e506460c9490a810d17b928ee7aa8a3b13fe43048c996d71cf128ee4ab8fea91db27fc860919309fa22349c7836d11d928e64ff90c1046e08c48ca93c5227128de037806d231616ac89c49ff9eaa333c4ff918492ab01344aa9554946b008c1364a3381721dc4acc96c4946302e40d34545842615124ffc20d22261c248c9495781723d5248bc0b911111f5e27f87d691db3a848c248d189f214ac9e692828e5f14e429b915e8d17145c39786790d161b343be81fd03da0af440848c38076230601b8fa482f306b4382941502f116d6a0a85b502f2167c72948a7877a1b4c1b693a0887f4c4421f4885809a160a43fc20104d921ee127821490ef00d4a718dc290d350c412b81ac816b061405a815c87230e44461485990263db2422d66703bd20c654b8cf9122233aa415d30707fd0aa60a88cff055206aa403c6a905f5200e7fe8adb205d077e0bb81df01491c0694b948f2855193e31082c10b1a179a2e4c13b26bd08ee9ba823a815321644ec40a5814a29042e48a3b014a29040118957146e506c51a81b5015117265219423146d02a60528a4101de29140118957079628dc51c941b2d3628d451e85c10892541c15f8879146502960118957097202941e68a42814b09a452080a9146e45d440380a489ef17e42e48594815328dc01184f70152290ca11917489ef15dc52180a98e02193c52040a59482029405484f71486193e1e6802312ad02a61c58a3f072e0e6451d80a906da5bc44ab83cd14865b6c5228a470c0a23c2054ca3b0046255c1e68a432db629142268884814b290440180a50da60ef44ab819501520d3c0db83cd146e290c1aa84f7147a0d2c1b68a3b088e291c1ee876d0eaa4efc51982c911c513de1348a3722ea0de451d8683146e1194522845b147a1704520865f147611142bb826912ae06dc40196530eda1da43aa875d148e383415c882b0da64d442bf864f033a06540d1834f02521eec21580e307ae040c3a483a1074616cc27b8aa690570dec1c58a3f0c0a5002403c4870aee200c403880d87160e84976857f0692005a403ca3f091228ea13fc27f0502007cab347eda8624522294c0370a524f9a3e4cf971f4608cc7c947339752371a381c8d11c8d19460aa88828c230c1c04c87c88b0700bca8c41dd83ba22cc399453181f203dc0ee80270282494a287c11d01f203dc0dd81dd0b0513de26e84f7024604740118015067a143c07b80f90a6218442c1c733003201e40a188448a630cf428784f70a6255f438188070d0d14c619e84f71b6e3e442c186cd0a621c0c119953a8b070cf43928343006e1942298c4f71b6e0cf428785831ee5143e27b8db7101a1374328803706861c6c39286d524b61b3429892410e0614247c8850f0c224bc416b83010fd9143e7c7850f00fa08ac1208d3304923cfa298c4f7101a1374091811d0a621c0c2848f91046a18443f693431afd20363168db71ac114c627b84dd046e08c430885310fda248c70e850e8a6314c469691fe900f13dc40387030a12160c328823523fd201e11886508fdb3dcc6db91d48e6708b411580a70d511c0e8728db71e6d194678b8db7203118468ab8db71e91160e0b6854b999e0ea22a2c20d07c514c6781850fa68623d2277c9f7010e2a12274d4ed2536082a23ccafd12fa11de1e68afa888706744ff4439993210be64283cb13d90e463999018817f3c3c05f8f288643448c81691d285b713749f6422f8a9608aa0efd079200e05548f741cb9e0e072c84c82372095072e45e903b20723f440d38f1683872a146298cad19f632ea0d3c58d119d0386752867f1d4a11ca060d6790d49028e197886880474aac01140a182c649fa04fc89908ea1a842268c1e8047038401181c30396027c05081a6813f072c07080230386027c050c0f901ee4ae4af08830813f072c0708023038609a495c80c12c56578405095f702de4e8459284db09ca54bc22e8457085a084c19084430046070c060816f013e028c11792b904d24d34457856922861f2c40688388397008c0e180c12c56027c05081cb2c6221ea0e5c0230386030404f938d014239ac95c80e104d2077c092853102da072c45341df8046070c060809f271a0284735831f257203846f093a12a5e077c199839d05aa072423382fb08323c1c13480b32286184416f96171071077e01181c30182027c9c680a11cd637849d0952f088a121c18f82b9014658ac95c80e104d202cc9a694f705aa084c7838df30392245c2338eeb064210640ef944911da0b6c94b96592a224f4490042db84d202cc74b883883bf0e8c16d95bf0a8a1c0c217858281c3038401184650fe203dc07c81c3105620c20dec2df2619038601180e12c6214c40d3c1c31c6d) (ReplayFast.packedGroup 6 0x249a03cc1a900f129760ce8a5c92a300c471c45c98922172200ec01d12a103b631a80ec98db08bc9d84733867a1cca129c05504a5316e2a19342983f06e4011932c960f57449b7420983b608224dbc30d21350a76317829c92a3003c58348eb92a226da2f5c2d511d503b632080ec88db1814245846c834b15dc98f845b06aa2f94b4f81a50bd611546d44bad8c0a27c241ccbb5175a20e41e48fac8c670c2432a85c30c6508ae3fe822a982702440dd911e98030b542fd4b8f8082495a50acbbb135229545618a15176528de51b8ac2970f197432b8cba970340d40598405204d2c9687f904b080a43d2141d23f09ea081c1414b23a8260852582c5431c3a48520c6c6570319200640083a28d0702943418b05162d2c7e0dd8904962b121c1d24b0b9616197c3308c4e961732cc3338c529547313c1e68c50946f26a40438a5491830e2c1d2468b8676281c24a848f249633341e58d088a3359a491441cba5d23b742a740b38166421c28c909903963e9411b904b1e4228dc34541cb8a3242640e5908d0a6e02cc84388c109fe351484b48c18166230484341cba12e146484c80b3210e3c840e58a370d16412a51bc04d09fe36da0e5c519213202cc84381cb0d0e08cc2d5905a854713ec15145198166421c28c8f21041a425c38490508d17083482845198166421c82585031e4214648388ebb264a0a2410e8fa5017214b4a41905120b6092443645199e422a8c84b40b39e421a2c84c80b307324232059d0971616412c0598e790d961a7c28c8fa48167425c585904b03961a2c84c8fa501663724118905b20fe092451b4b0b8d16426456dc5072b4501d6037802b017201d49a44943857204ba345d0970d162a8c838468ba12e13e47d2802b01660ae405c858d012604bc467908b20a20db43458942954f38cc9808e389547084c10881cb20950a8e3e080090545245e9f99282816702cc84c8917210e151482586491f49245e7d2891720b602cc84c858504c2381484685370c4e333c82549178166426429c8f210b0a245c106915b2095245e7908ccf2096072c84b40b39f4a02cc82590970b0a245c828851711a6333c8434917928602ce84b8f210b0a072c05c8d8d2116148c059468b8b1a08dc57e40b3a12e1a2c0f0823120b641fc1088249212e41c44368f21043a22341448dd301651a2e27e8dc30d961a7c3918ea1210e0e64846851990ba02e479041fb89fa1634068862680a713f4029868b0a31072e01790510a2e13f40f0804d1f4a02e446795c700c616140e5868d24b607ec120891695270a2410e4943841a412a49ac023029124262528397039f4a5c0e793c1250d238e81a80b91f1522d68b690390462440a448c19d032a05c2277d4991209070e27781c290d349cc448942086a305dc05240758e4e19e402783ad00ea0d4212dd38f2052516c12d47f18ace3a0422a47e789323f0a158d341056117e63f38b1f165517c63b38b8b057e2eaa2bcc30f032206740a293188a1f081c9214223a5c224220a6c223029a1fc203cc07910d1053616a814c85eb4c444e382f4829b143c0dd8145044603e425792450bf64ba496f814c8a1f06ec1878145044603e42578079044220b42fd83f518761362257c023002a238a176c145116a0bb212bc3bd04ae0efa177c2490429088e17781bb0a1e11cc3fb846508c611740a2830f0d2624246be84af0af20904250863b0212088c2f885f9041a0ccc49a92252256250cb2c80b9161524d617780230376143c2398d7d08c62a8c54945f98046340c2e3422380460c3c349882d08ba118c2328223187630042e3d4572949088e01180150bf25bfc2e38dd7044624d4124890103e208522bcc669273615e43f284f6895f051417781bb0a1e1fdc187869308ca008c13684af154e2b0610a833307c52a9e29088509273008ca52450f95820bbe2328145061e008c00a80f701f223d405388f7154e1284177850e91770ccc10a450f88ca117407c8145061e23d407b80a70046005447b8939024a06eca2f88bb116a365c02c88bf00f65bfc13e890707450bbe08e81bb2b7e143c3fe82ee954f119422e80f9028a0c3c47a80f7014e008c00a88f7281a24e60b6969100f63814716839512721374b774521987614824c0c02313012a8e2438aa3154d2b0616a882e954f118c2328445004627b464b8c9922e21dcc38b886104ce3122551c46308ca008c66a4a9399e633dc1e68a1294bb066c0cf8918948f448c11b8fc6948b00d41189516948716348644a41806a08dca648e2e87bf0f7c9924a3fa64a1d9a3c8c0d90ab219742b78607147e177c3c8418d8ade15640c64a3f8c0e1974a5587ab0c3101867518060947b181c32c848b2d664ea2213c44707b21224213933c9477199418282bf0b86529c41b4a3998aa31346c08a6c93ff4e3ca2b84e889a312ec64b44b3911a4e3a13bd6d7029509d628286f52ba624b41fd40b3a95e1b0c3658695005e1bb410e89170166144426880650016011c13a8277052e0b5c10593c5221e08c47e840b3922e27fca5784b30d961a5400094af0d8619e4365869509fa00bc362867d2a1a02cc05c869b0422200c80f8ebb111a40641b6938e946f4f142a1802304da28f434d49ff9a221abc892850723aa084491e8eba922f245c688900f0d5e14b428391d4922f07d4476c0230d37)) (q (ReplayFast.packedGroup 6 0x3aec02382492ac2150c00f8211278a419c99282890a0a0a0c82e40c9a01e437c11b91fe813b012411540518046071c077805127c2121c24e809d019203f46338cf9142633b433080ca81fb014413081c700a24f8424e9423192a032404e81c700a24f8424384c908ae508c33780ef004603f4095865b020d04ae0289423013a3122083c13b11922bd207ec605020e03645088a0913ba19542e081b11c8e4f74386855128821dd2064c0512846072453d409d84ce01460e48051283629eca44849d013a32740d38c9880a3027402880ef0392032454b8a9514e22a6432a83cb036a29ec54488b126ce0fc43d684870c6e2a3c54885c101fa0c6c047932281fb2a643028a71060a036438687750b124f72064c09d0192319c67b86650796327466388b10f5a121c67680cb8276232458b40c98192032c7238c62819702740648e470196244457440cb8192027406583cb02561eb47238c5e8193027402880ef0e221c3c3cf878f0192032c32b83cb02561eb464a8c5f19d622c41f8848701f904ae0118cbf085e040e24e88b0819733a424e88b119310326387878f0e2a1c2c35b813b09264e24b12837b078203244268c6281930f5c24981af00460f2c21788f318ae11849b38e150c6e33ec9ed80b500660324972849f0846040c65e409d81de072401189651422284c0958a0b032e506c04e80ca832f008c4f640cb8046284c06589648257008c507849d0f5a22c421740cb8046065a04ec4930c0a1c3c3c792f480a3072401180cb12ca284c50787e9132e067c2b783ab013a10bca0d88b113ba121c24e81b11c8e282c38a870d093e33ec9ed86b70dc2156470a8243048a00cc06280510d31032e07781c901b2079ca0d88b1090e12740658a97152a29c45268a99152215bc3028a3b10f22992065c10701b2032c6338cf716da33b41e5937d198e5a6c672813b013206bc38a818f020a21e460c40cba6ce194c07780cb19d2317c67583cb1c8e32fc388870f2d361e7c3c780fd99ba17043278bcc8197041c9b386530276032c5b48c6301323a5424f80e301fa04aa083c30506162d42065c3cb0c0a06bc9b3865301de03640658b6b16c62d44b4d8e4727b62d9438685891101032e04c813b035e032c662892118ca5a6c9be8cfb27b63a5424f8ce30e2a021406281030e16108c9c440cb8c0a04ec0d780cb0f564bd2065c56f01321814370875d0d121dd496387a1271211c42e085c329f601440658735020d079e0e48023193a29ec64c842f0f5a069e64a891115e9067e01189fb14261eb45058605033e2824b4d89ec833f008c50789970ade0c2c50980ef142219540e4896501b217043ba870d13da506c0cbce4713b9044e089861881e71ae43a7408d9a3e1afa024c08d1a4603cc151804904fa065c0cf8d69034e37f41ce8dab02e24aac93e8960834f35a4151804904fa34bca7c8df709f234bc0f7927d034d03ce0798d2324ca0a8c024827d0a160d346ac8e4b1a5234e400884fd051a07b4365869f05f23494151804904fa34a41878313044e079c6958d3481e70a8c691850b00920d3407982f9948a530c66b40f380920a8c691926504fa0c3c0cb819f061a079c0b880f305f236ca0f3c2a3073a2b2a079c1e71cf21b2c34f84fd005e0c3c18980f31ca235d40aa94cb10ee3884a818e4c81e739e4362867d0d861d040f78517054603cc1fc83990c86367a1fcc2a30a1601246ca834d002619140cf8d8b09060fe46c784051b3903ce063828d1cf21b2c35584fd05460124285834d002600bc0f7804d0c8a067c25587311d8e120c0aa83f901e6101475f47319cf21b1433e82a3073207ec68441e7805e0a8c024827d1b8239546cc828d018e079c36586ab0e623bc40aa80ea8e630a8c1ce83971df61cc47654d239c0234f46b08d231e0608dc6d24d3d9ac2348c69e8f029a47348c70e8e3d05b2369269eceff1cf21b1433e81ef0a2e190a695d4cb02aa3552691c4fd1dfd2916008830f062608dc11982271ae1108e198806f084501260249544811b2b2c56d82a280934aaca5992ab03de0a8c0fa94b50a0e348c02480b9005607bc02680630d221a7495594b50b0a084c70e80b9005607bc0468dad148a38d2046ce1d017200ac6e8806d011a530c6fd4d23ab460852024d2ab296a0a8c0248d2525560db46ab8d591c3a34d4a5985851a461e0c3668d3d1a5634ba69ec4fd0462370a691c1ef1d1e14bc27e85e31a5e084c69e40499a4a0c3c1898d232a0638740f78d491a9a01246ae4d239a9234d40f78d791a9a356469195351ab9348e1cc82a29a1307bc0268d9f260637f2139c8b904e61a62151d4c305452b2e01194b48c5b13ec56542a39a12348c70e8d412a8a18b40f7852d1bde02e41518df69a67008c4d14d099a12348e2a28de89a1334246bd8d2319ae37f2691c2371bb53426aa2862d006e3a0c6848dfd2abe1b2c3918d1189f63a82684c62d061e0c4c68485330a7208a43248dd09a1318b401b8db11d05335e0f08dfb1d0d33562169522999b19a49cd4c9f91ee0efa5f5c5a11be90d16196804f068901de198807717d532362259652990b163405c8d668a331464b348405244124fe97b8e051b8a24fa63ad18d12e2124451140e182de0382152c2a50dc9188e2b782448227188c089492780461d9c077918e80eb013c03a41a99d3a) (q (ReplayFast.packedGroup 6 0x81c43442b1a4e60dac28f82b08d7b333c2a240f58272086407a462f8c56090a2f3d41d0d7902b6011859525ba4ba425a40218da602b4010457b84de3712089c6570af61e7c08985e70f6618bcb16457b8cae1e543d8857a8f5f0b4c3d7475983221d625b1c3f728424a5a5aac635064a0bc25a8d169206a08c487f4685838a043434244b1972212c200bc4811876005a47ac26111e92cd66878214962f04ec0c74ae784d2005463b4a978336064c0d196f30331288e6018baf185a09c410e43bb8aee0e2c1dd842d26a121de9ab84a48fc706ecb20427584d2005417d82751c3d123624687e28fcf4f3c233448d8fce288c2468a28855b0a3c05941ab855a06aa100c2010285089e037887729b61334a9340d7952e0fe400f822701ad077e46281de959726ac50282c106ad2afe7098960844f092c11348b784d2005445b4a99801e00642574a97849a5792319c11b0285036606c86328c2303643084a9181b24b023bbc0d90eed2a3e06c94aa8d7b036435e418f81b2063a344c0d90d111ee606c87b88ef703643bd477981b21de23bac0d90ee907760dd870503b918f60dd863c95130134a804a7181f2095a532c10d04ad29660118986949b036408283090eda1da43aa86892b061712522ca45196a2a0424d8c96948b3b3c6f58c9c947716742494a0986da4e724fdc1c924bd265eadc925d127f05342d9492daba6248624183fa923300dc96142a5854a1e82175c369076e0baa3ffc3ad0ffd23d642883e291e706ec9a648d9859e28d2463c0a704d922060d783ea906b1c5cb41451385a2144a419c4630991025e04b8b54904706ec952459584da0b4c2f58214812f008c4cb809716d2208c07783cd16cd025e4118669012e56f42ca40979046119404b856505aa232a411c833104620cc41a8b6728462d5241acb5510662dac011899707922d8c0d28b6516da112cb0a8b34906728d45aa941b16d22d9c01183cd132d208e1338b50901f078411c47ffaaa6013c93747fd948e3e9a3f9d45919e11fb6573897a8fd324fcb1e425184a209b23f2c7c9046a08dc81e47c1801e4a223a7d0cd0e8b02cc146821c8e834b540594735814a06c40d7897a8a3314640594731a95e00bca8442878aee20d2024c049050d0a4e02482928e0b01243fe4179809205e2381c0491fad1b2602487ec81c3012407046bf80924bca28dc0490a3514c602485308143012405044038092100a353c049216510ce0248432837b01240de469380924c6233fc0492009193e024930c8c8b01246f8463b80921ffa0b4c04902d118660248bf68b4b012490940ed809203b22d1c0492005161e0248c8681af012406b41678092059a2b1c0491a39152602488328a7b012466c452d80921522276c049123113660248cfc896f012447a44b580922f72258c049125912ae02488d880b3012402c449f80921f920ccc0490331001e0248006892701242b1448380921c12238c0490d91110602486a6885f01243494423809219fa202c0490c750fe602485a4863701242d143138092161a17cc04909b10bce02484b485d701243a242e1809212c2067c049019d06b602481ac835701240d542cdac7a25fa154c66f093a4f3a151c9ed15ea021c53d4279a32e467c86183472339083e1078e910fe6396212cc28b043908b6144828f20c107ce1479082827b012466c801f230d045e08b8afc808f03a40234117810e2a0a030c13d267e0184adb801303e6006c00f95b90b42045c3a191d704de04346cb82cd0b9a008c00a825912164e3ca9b8d6b045a0be412b880f2ce22b740528ae50e062c0212cc1170e860a8a030c061027b045c3a1827880c34cfc13d85b700c2143412c81170e8605344118d97267e0b342e680230bb64d54334890b2ae212dc94c845d05d612949c7963d027901860248117059a3b742328823029a142c6cb845d271e143432084dd04b204342e685db04a250dc6a1806102460274154963d094a37e2030c6410046005498b82f32bea004403083a884b34cfc13d8d97059a008c00a82590a3a20a429e850509e90966166933f04f60b8408b87431b2e008c12c84b685c354dcb7f42598cd24d5208bc30f022e01243f287fa822f4cfc187811710d656e4189411780920c3c0e2866d021a365c99f82cd0b9a0b845cb81ab04b212dc17c95bd04ce1fec13e8d6b022e0ee41d143138ff60c3e181830d829a0bea09ec68302790be60ca94f68547365c141c02326a909e62e68d97059a008c276935484eb18fc2204257809206ec463422b869e58a20fdc01304f239ca0f7c04904e907b67708a7883cf103405941a7a9da49a49a0419fa8ae381412b4107a0f6011e0839041008e41f47cd812b83f64fa47174107a0f6011c83e80fd20e63c7c083812b06da41d40278d870f021a546b18f9a8257011c83e858d0426419c78f84f920f25b243c08695000202e47cd410781fa0ccc83940fd9e3e00c4023907d258603f4820820d265e413a07ec04720fa19247cd40cb84664a4a023cf1f1f3641ec0239041019641cc1068709209d032e0238ccf2081011e02380b2812321a4a764047817241ec023850709fa07840158a59012241d403a839920ed024683d8091209e233c2c286ae8123150c04895610a461e9c03e84f5157e3992023d07b09fa07840489073017214b43e0904f14b2) (ReplayFast.packedGroup 6 0x8c00a805d14e24d0266bccc7023a335c10094ec99af07240118cc3198e0db408e805f07c62b2a663ccc3270a331c66b8cd9999e085266bc0f701f24d0435194ec998f0de4661c1c908ce3f649c28cc2998b4e3c08780f701f2008c00a805d2d7629c647b8a70998748740604201804600541004143999e0de202fc0f701f2008c00a88f700be095a055c023002a02ac0a14cbf94064c046f24cbd9c0a408264fc445025d2f163338e7495cf0ffc698851894bb2a4c8e147f18aee2b9a065c50101951cce08581288e07092438144f389e61fc2019c733006507ee00f81fa9477142ca6b44038322297200ec19d0805006e00d801c8a1f0b24287494d8b66469a2ddc04d0b750f160d183c49183191c4a6487d8942230223fd35d08fd1916275864490af2a4c8d840b5835e02d211ac23517891fc626f887c83cf079c81740a182420282201c19108051a8e35192ea8557215c15587f08e9f02cc10e828b0e9d166e2cd8a3a990f53fc0a54a439486432a63bc3131d9931d618f89779ffa2a4c7e0441393160af44bb40f381e6104a632c6e125ad317ea498e4698af021c11e4c2da55a5a0a613c1c52c81306612e820a98073c3c79482371ee117d628585f481fb0a3c07e4bfd873a01da445c899079a222a5fbd32b0ba2356a445c88b17fa2e9c15e8c7e9117309c44547e5863a4dec3f24bdd863a4dec77c4bd3836206d44ad45a5a06608c48b342b38c7e2e5c2d282b2979b57ec30c4b9197462eacb128a5296db3b249074b6bac0e005464f4b6990d239b4795802b1f6129ee25283a094d3136c2738a6889ef19a427b48b78a16168445b403397523ec40199042947f32d439b8c5481eb1b8437f80f485630ac48e248e3993a312453d8cfb192922d60da87ce811b508404695a68da300c427f94c50da11f3e32d87ce86a3038c243815506a121661de8c9f01a616b23ccd325231d173e6868b068b3f243c2fd8a3e8a7f0e34782443f820e5804147828b21750d7601f812e86b7008c23c43278e8616cc96592a71fb247ca18dc59f2d550bd60868ef2835316b49b54081810201dcadd8213024a34c424f831a810302042c98591024a008c00a96bf024201dc07c80f71a62127c193831f02c6028417d8c5b11ee0b240d48cff21ee0bd41ff4327824a01dc698849f04260c6e1088f7323aa451486f81d3224903364fc896113e61e644ec4081824a5afc090802300ee0204a5288d92d7e0f04057858126c60e642a088d90482008c16782111a6e519442c40818242008cadd831f01f203dc46380a080ef01dc092837680ef008c0a480410a0e0e6400a836d093e01dc705835d06b6033494085cb0d5e3adc040843e819b161c0668593064d03360a4849f0b0e01042838015019a13ac23885d70b72150c29f81d718260ade10791f883af0c7c70f40cd8ad213d42c8831b0b9d01de03b8b690aca098408d8121013901de5b48591004605242c9863b06da161c77e839904ce084415b914101ee4e1416a8857093e01dc2fc8b0d245101de03b8dbf11c61b0203bd24b07c22dac78b88b5043a408c8138fe31fa23f040eb80cd0b3214ec0f281e300ed2dae05c8f4904623cda5b4c0230292141c35796792ba60b3c9bf92fc9253008c0b5486d983e1fbc53947a789263e542334729a6e25292384c5b301650ac654990fe83b7083489287091ee503060608f5c832703bca5240c1a37e03048e08b69222e08347fa812b218903065b491171fea02e4436837906ee030489f9637041a4312060c3990a4649b4494854300ba076c124956118b61e9ca76807d247e0ac469f9273259a1b4c0c9839d01821ca4b1d85ac90db3fd405c802b16d2445c10690c509fa2dac89f85ab05de46e43ff919f236621b46614b6b85b23fd25b4ce3116d62da48e0804d1fea00ac05c806f00c61a4434b869d0e4a022c68891a916da0e748de4b6d82aa55f41884b6ba37201345b58ff5005602e403186970e4a34441cc91a896d72da48e04a31805613e45184b6983ea085428b86430f021c8c70b8ccf23512d9e1c5970e908b00ec01c93048fcb198432d8d188f931f943e490490462416206ec0dd2b411fc60d682e307f10eb67bf83ad1ef50c9e1938674801308dc00447eba64a243c3b3464bacf23adc757458786f20e74b5f45758c7e531a1afc0351b590ade2c885930292084c2b28399073a0d2c283801504222d9c9c0830310fa13d43f58575298e18fc3f8836d06be380c0a7864b07ee161c422801f056e0dc426c90550d412d9e181814904260e745b38b6921b2452c8fa900917a658da5b4c8b10d052d9e0a48213073a207c3f5820e92d3463463a849b12d11fae0a4839d116117e62fc87eb16212c56adf8b1495b70b8c17f48a39146226a375c6eb0f71236ea95955286233e6478e906d0172236c8348b6720de141c56d903f042a13f45b58d8d20d60b645b4905304c216442c9831127892dae2c28b6995b640fc27e88db20d22d9c837850705b21abc8294adb91b641a45b38adb20dd2d9e05c802b0b1a04ac27c903f119e2d9a46dc8db1f312d9e106904c91b741b478e84fb256d224e22d88da8a1f008c00a84db09ca143a395c681075a224c3954b65836a4d82434c037006200f478447bf8f7e0ab47b147bf9e4e373c78c4009817214046e187bf0d9600249314795a842)))) (q (q (ReplayFast.packedGroup 6 0x15c04f845d08ca053407b80f90392008c00a866907f24cfc0cd84db09ca30ec480419b90725b6c4ff8b228283015c04f84650bb6072449385771071027e0a08057029a008c60092e91ad6027c76e8659040a181c5c689a503360f3430f8b950aa25b6a102cedd0cb2005430d819b134e0f345d388cb2db5066e3db871703720c720bfc8350f6d027e07c81c90376027a0a0c1c900ae05042328bb4828307245d2865b00ae05345c98607004626cc07c81bb25d25a0c387878f0c36027e24383e1272612ba02fd2dd05f1015e07b80f9039206ec011801500ae017c0fa809f09e2111408e80ab07fa583411a819b02fe2ed44d98ba5166e591c5ec85c12a5a22641028a65028222fc29888f700f62f0c6f686010c0a181c5f08b9319fe09ecabf417f888a07240118247173e2ee40bf4247888a03dc07c81c9004606e41238257135a2ebc1e68bd108d6503c3f84257892a38343148de6848f06e422280f701f2008c00a82bf048e23dc12b817f0ba1095e12b83c91779095e0dc817f892a05fa123c11d088a03e40e481bb0046005425b825708e6051c1028b7f07c20b720cdc235039213c408e844500be03dc07c8023002a2fb45d5852911ee066c12b8205026108d60e483fd00ae13c408e80ab00be111404f81f50b6603dc07c81bb004600542f89647048e0cd41f689e9046a584c1028a6511ee31721f6c023039213c4222805f07fa06ec0fa809f00ae047405585f12c8e091c19a85b3058246dc7b191c91ffa013c01580650d1a19e474694bc866b31f451483ed2a5a3412123c1bb0046072402f81f5013e13c42228057023a02ac1fe85f12c8e16cc12383350582062c94691cb036a55f45828ead130d0cd62788445086207241fe960d00ae0474055809f00be07d407b80f9004600545a98c6b0b820cd41028a65028222fc29888f700f631642b887490f565aa46398947285255fc1fb84eb09be34ea3a4cb5306161dd45478605185631cc67f923f0fa50cd62e0889917f650d495f424787fa06ec01181c900be07d404f84f1088a015c08e80ab0be2591cb06872f048e12543a989df0b821d244dd89a3286a0cd23a4c02313260c2c07b80f9002a08145328141117e14c447b807b13b615c43a486170f1e1dea3a4c6010c0a181c4f0874913951d4e04f84f1088a0ff43978247092a06dc0bf42478392017c2d980f701f2008c00a824708ea081453288f70fb11d26abf923f19fd17c62d987530be21d243978c488ea731544fc82c104691d262f884950e5e27645a79171036e1da46f386e10c561e82397c1b9031517c6627923913e50ff6278844503920ff464d8c5319664d4c65d43fd8ece015c278811d0156017c2d980f7039206ec01196470be255f413685910b2618ec1b9839d0732450435182ab0562342c1fe46a381f206ec91e8c1325f25b1a2f8c05f09e203e40dd8023002a1a8c0b68163088217c41d246a3813e16cc8ff45f180b23b52278c05703764a941bb8cc2886307240dd8023192e2f3c6788c61141a591c637409f813e015c2d991b71ec647247fe804f0056019434b87831b0d091e01189dd046b44447b1419b80ae030408e805f01ee03e40e481bb0046005447b84b704ae11cc0a38205256a066c5c2895283371cdc49e924a813f017c02b85b301f207240118015013e491410288bf0a622994035807b046a0fb4123819a87db2fb463e82c11a2d091e11a8023002a03dc07c809f00be081453288f7048e354c66d42478046017c04f9245088a005407b80f9040a299447b823503922f142948431117e01ec0358531021a16cc07181bb02a60b0462a89e907da591c0db82470e92121c475915109e114a65e483c9137110c65ea8cf90582319a11ac023002a017c04f8205117e03e4532807b01ee23dc03592450a62111402b85b301c607240a984310be22f1411a83ed048e14a493a94588a5306e40db89e6848f154412342358046005407b80f9040a299447b81ff046a0814298844500460fb400a8205117e01ac07181530a522ba44bd849512950fb62a8823707d914a62a887530c9214a41f6c7cb0d7a4d5211ac445058208d49a98bbc848f1d4c294423583720b0422281f501c6008c1e485d1131e12541f694f50e921da401b86e1046a091a2f8c023002a03dc07c809f00be081453288f703fe07d40e492710be21d9c5e18ba5166e5834616935a8be30724011927100ae017c0fa809f248a07fc1028531002a22fc03580f701f2299447b807b086216cc2f88cd318f62ddc9ad865b185917c61608c5901720eb22e8c9ad14220b044ee44318b66066e397901f20723c5c81192ff11b5027e02b80e3039206ec011921d134611d444c9647036e2f1404f8131092a1d2419e8372826317c43e382bb058230a202fc05701f206ec10a8b2300be330c35e80f701f2008c1368ccf014e02ac1ba819b096d017e2d9964728420ccc90e91b71e8e46c47b1804f1b6d015e2d980f90376015c0879647254a10c466282b5042a2c8c90e83331d71015e661805714e203e407b81bb021a148c011801500ba050417c86a32681015e02b8cc30b6603dc07c8023042a1af402f81310d4609b2098c0f91b7a136c92c405f81ee03e40dd80230262231c22091a680af330c663811d19ae143c538805f26564e7c1b585d100ae4d2a538c0f701f2) (ReplayFast.packedGroup 6 0x26240968b1b036e111c59794f50ed61e3c0128ae30c0e2292012c159014a2c4c0118989036e04b458d8447165e53d43b4875d0eda1d5425c897f029a2cb42e08025164208be250938282b32c4c0118989036e04b458d8447165e53d43b6874b097225fc1178b2107164ef457193c102b22b22117cb13092e008c25c897f13120f240968b1b088e06dc09d822f165a018456b8105098210dc3a88769264d08be09d812d16360f6424b84470c1617043e187bb0eda1da41a787550dc21d74a2b842908de172455d81890f5218ba012c3d9088e125401241ed83da3aaa056c66d038a0974056412d962604b45939155045e03bc596422f95da008c4c481c9014a06bc597849b1c8e1c443e786f11642091c564830301d20b042bd8294825b2cbc0968495162504b65898b2f025a095c052822f059a2cb4226825a859b12e40878023070625fa12dc45b057218c43b987171c8e4a9c5764257814a2cbc589822f04ae2bb43d78b2d089a573a117c023097211e2096c023131206dc09682b9045e2bb416982c5165a2b5c9b08b12825b06ec00c80230972043c096845b08f1095e24c822e848f02945978aed0cb606c45718865159108be39b822f1636111c589422f8e6e08bc596844d162508be25c85cb15fa008c5f2897e84030c8c13641dd86e6076e1cc83bd06e6141cae941d7892e126c5f641758a12158a0b4c1db257a1184199846308ae099c0e68673269a05a41d196791d6e14242ec856282d34af4230833303ae115c0ed81cd105e19cc133948904ba05a424e867f269a08340e4802307363d1c21980b302ea087451b82a3051628020ebc1db039a1ccc0e692bd08ae52240ed8461105e04a423184b925120e3c1cd83ab0666097410683c50b663d1c0eb41dba57a118419981c90046073425c94cd27da55f401f842104ba08347a384dd179a56041d581d782ea0f447c88f491f1e3cfc2c6851711a105d680c8f171b723f420b5c8e50bf905a629696aa82cb2c0457b8aff15ea3a6457c41639c8e524c9c5415987ae390a079c0f302b1052600c8370828f006431e414580323a2a0a0c1b513e5046e41484f681f3403c41091251ee6437c1af91fc81ef474488e85bb1ec902ae225946926523232053c1bb292a3f62050c4730c9d027e25b85fa80f72a4c3e54057907a169411982371fbd006607b80f90392008c02b82d5024a046c167807b003205a4053809f014216cc1ce957d029237cc5b480ab017e595c108826d0bee03762c28d6c8157388c8f9409f81ee03e402b811b003205a405381bb0e0a08bc04f40a180ae0b3c07b80f9023600640b480a7004609b403d82c905aa072447e809f05da02042d98ac510423a4a040c2132c79006602b8081003201ec02b82d5039223f410982610b66027c05081472c7a17e48fc40a180f606ec0ba409f80f6015c08d82c9024a03dc07c81bb03ba108c2758145226e0bc200cc05711b2027c02b82cf023603dc07c81bb00460054053863304020a4c2398019028e0e94b4c8d6f2b7e34da04fc08100ad01ee02b81bb004600540b681630142027c00388bf00f602041d2409f80ae05b407b80f90142029c040809f00f6008c00a88f7059e0b2446c8e0511fa375c0eb84eb0e020e5204fc0f900ae05b409283772d21015e02b825d01ba02ac02b809f064e4e149d9409f81ba02ac0dd809f270a085402f94ed09b6399a04fc05705ee05b406e80ab013e16cc07b81bb270a4a9410a942500be53b427383751056288a06ec0ab00ae027c2d980f703764fb466784df01ba05b417b8d5b270a4a9441583791445037602b8ccf06f20c9a055c0ab01ba0854667809f0b6647540ed91fc81bb02ac0a0805703760cac31b811d013e16cc13381c9004653b410681650b72423c91d842326e658f4b3c816b05f20374b2741658156015c1068141023a027c2d98267039206ec01184e709d63adc17c809d2c7a05943519372828306ec02b832b0c6e099c07b80f90392008c00a939f1a864edc106853114ca207447b8d5b1d6e0b32055c11d00ae0bdc055814117ee0ad20a0c0ab0046005407b80f90376110447b8057023a0bdc211816302da027c2d982670392016445f807b041a0c9429e8b07285a050211ac02312fd05064d5868b056102ae0b1805704ce03e40dd80ab164659e417c40ab80ae008c00a80f701f206ec22088f702da099c0e494a52c8e152c07c81bb0882015c17b816302da008c00a8215064a0be402c85b1096a22fc31d861500f6380a04fc05704ce03dc07c81c90376008c00a8743013e119422088f72949027e02b80610e8609740dd8c0114d2050202bc0f700ae027c0558c010376008c07c8edd254a2a64a6682ef002a29a40e48261046a4e641bb423584b6171a04fc23500ae027c0118edd2db609b211ac057013e30040118d6b002a08164658fd2833727e465a83cd197105060b182f907e9027e08e802300ae027c0a681c90376018417d8423284a050461d94cd042a127c17c8165028e58f42fc8aa0828324cc35e826c813f015c04f814108ca2eea0a0c141013e015c0a681bb180229a4adc933f171635ac02f8b3d17322b3417d82290432442489a82992275050604f81c900462fb44dc83cd04c22fc2055c0f701f20474232845d040202ac12d821505b6077204fc057013e11942ed89270282)) (q (ReplayFast.packedGroup 6 0x2b605680ef01f102b667780f9054e2a540bb8c99015a318a07fc7632702115c7028e2c81f333dc67a8051054e2a540128023141e33bc24c80ff01f2318c359870f10c10a9e0e48cef19ee0a9c0118a0f094233a40db848701fe1f3c63142238032088a153c2a718c60064167863c854f33dc0e48cef0046283c0db833b054e33a424587ce854f008c18a936304d905de67b849902a6008c64c84b906762f440bb8ce1054e12941c5857f12562fe448e834b06924acc2198370854f19640118a0f09720cec1538c15267e09bc1c187150e1a0b4c37f8ce929164e0c61c438380465a0c50742d38ede1adc99e80b510110a9e1828023141e12e419d81b7101652a4082871518721adc9c180b5162e33a20bbc10f070503fe1538a9517a205dc00c805119de32640568cf501fe1fdc61c40ff99ee181c0118a0f036e03fc9dd8c15088a1a120bbc2a7152a008c0288cef0676009467b848b19d24d8c0bb8096854f014467782a7093233da153c02500a233bc64c80ad19ea0b4c07cc023141e021c67794d518720cec0d782a71e4a060c09a8ce90c2603e41c58ce1090a1704646844b266d0b4e359876b0d621d740118a0f035e12e419d8c99015a33d4b298c8d088a33841aa843b01f25c3c1eb8ee319d102b6169846500c202b207cc02301f20cea149c0e3269905de0e48cef19ee006416787f70c7a30e42508219147a33a207ccb671931028600c930a80ef01dc07c8935014103e624f8077042605dc108858501f105de03b891f00ee02841ce807717fa099c0bb8d7d1122201a0f7d02b1f720f9c7e54077852624d401182130732141c00a842100ee102c1ce834b1d6e1abc37a95d303de2ff4a638bc70a320cec76183c107ca083c0be881e88170a4c49a850708420b5416782c92cf23adc2b48675112611c203bc29308b6102c14989350046108421b83ff06760e7403b8518886f008c149840b05aa24d42838015282a169a205c2d5052624d4011842114760ffc4d5833b073a0d2c22d8293126a10cc059802304260e64283801506ee382c4e388430816424a219c019171d0ffe1aa81dc852707bc10983ff0842008c16794a508660844136937f2d3202bc49182df0526463c5b48df30ebe05843bf8a89256e3f42219c42100465294167839926e10ffe167802308420ffc1cc872887ff108401194a505920b3c011826d07824dfc1ff8421231d0ffe62d8023084210cc00e9297085e0e6c1ff8ddc8867084c210881b073604948fc91f3228a1342210c02303de1082218c3cb191110862068421073a10c4a4485072ba61abc219843708721eb415144378842141c1ce94890d5e4dfc210839d0732141c35795d31d6e10c4219834d0026003cb3c82130dea0d9c44394a1086e3974983443788fa2e043a08b25010e488c11889691d664564398916c886752244488d368863141c03b96ee88430b3c21044238a2e18b2210c1c90606475410982110e7e3dcc6dc9124881b11842c343fd95ca2c049ed8af887f329b454393db14fd0a8e15188e287cb24ac27743c58922021c50f42eb9092301a0b7c01911f1033600c8b3a800f001c17540a18426099c06683c503760ff41f281c905aa0b241fc840d02de3a94050440d83760ff402282fb05c657e416f85670aca07240dd8023002a05c41cd87a725290ff61ce968687f302cc16a82c904ce161415c8023043a0fe43b38b9b13522e0c5dd8bb516ca2eba1fcc8451be6346c0b083ed851a08446b690a487cb0b542cd92da878b164c16a83c50b2213621e2c267042608442c2816b860603e2066c1250992008c00c855104ce0ae416a80cd0606164c2c884d9104103ae2118e1b0139019633892b08077071498e400b8cda05aa002c6cd2a8200ec35680eb0016001420695330d2e0f941e280651f110f160328f31078a3d421f2c6cd2a8200ec35680eb0186002c00284072a661a5c1fc83ed007601947998f2f09f6548c66a841907ca3cb21f6c6970d5a001401d953301d6002c1fc80c3080e0f141fe952319aa10640328f5307da3d321fec0651e9d0fe6203803b043a0fe40328f8087f300ec1fb8419085a01947c78f7b07db13ec1f2c51506a619e438d83ee878b1434ad24393a8424e7c31b85cd0fcd0d96245917086bf0d7c2648cb486bf113464e416582720e4a079c0ef02ca31a4079416581de008c0b289f918aa32ec543866106bb04ec24888c9160105961ae80ef0046123c0b295fd251e0d7c45a89ee86bf317c74241658c0a05945428a7d0b8209ac97a4165804605947428e990eca314c4fb871710c10d7622b930f0c6e5c120b2cc4b03621f3a079c023257a455422280f30c0a05944f78ca514fa06bc32a813b28fa2ec20b2c60506ba04ec54286550b8209ac0b2435d87b218149ac875d0f560d74542865502cb0594b54435d87b24d643b087650d721d2c0118e4313525ab456140f3888a008c4fc8ca7150e0f640d7813b177603a4079808716010596234826725ea32dc542855902c90cd66518cab1d3232da176c01907c90b764a78aab088e2a7a16dc7cb046e1f82166c5012cc101a603484590bf50a561b1836509ce369a12dc35d2825095e22d83f6848f28343c2896482b3034c00c80fa825b4aa499c402595fa2cbc0128b2701de2cb40e480a5162604b458d88b1093a20ea012cb130046) (q (ReplayFast.packedGroup 6 0xdcc98a85231225014e13480150aca159c02988e500ee242a029d42303220d2c1ce83990aca159c13493810b22164c26884f308aa014c130836d278a072c10685d30aea14920e5d381002a01dc0e582811bfe095c104419183ae0e740c841d789a20e7410781d723f1014e1cc834b00ee159c13480150aca014c59140918a4601dc2c8859304c20242102c2ff1199075e1ce82670606064603b814680a7164c2c8847d00ee0ddc291826109ea082c17092731ba63f92009c191002634c419981930a0e11e4ad282948027141c0c8834d002634c41998193073a0e6475b805327020a12029c1911a620ccc0c989c7073a141cae986f505fa5224102805315ce0a8a029d6790a0e06441a6800f07320e74a44826d07820d9c69883330326271cae986f505fa1abc102807700a621ec7c1805108c62e040eb80b911550bf61fd84832dd108161ce85072ba606441cc8d3111221b4c0e494a483230e7428395d3073201dc10293af03210816206820483af1d048e281d712d1081617e85070dea574c00a897f052a0fec241820485fb141c1a59258852b0e6428386f5073a0a549c886af2ba60bf43698891008205640e542fd8d162d4214ac39d0a0e1bd4ae98399052a083c9768a8c852b141c357839d16a1098e446934083af02e47fc8ff11fe61cac7ea41cb852a10340c98433052a008c00a839d0082007c28381cb088a0db41cc8859135611ac2b2801902463af4353861904c6075c9a18303103e12fa0e5c295032601dc2198023002a007c2838399039626ac2d6819083970e640c980770866008c00a85070aca34ec2d381ca852b34c40c94275936a308401241a380ee04ba0c9c295032601dc24f801f0a0e164c0d18377042a148c1338261111a374c13a859e834709a42c9836d073a014c0d180b920723f04398901e8347068c9189217216243fa0d1c9b9135a125424d89b3272e256a0c9c295032619bc1ce93ce83270a5400f88390732159403b850726a20f04b7981a31a7e53b40c9429580460a5400f968d052a0e741cc801f07825a148c74295873a141c75b86f509c60e6400f8023069610344d583ff178e0a52178c0230b290b2e5a0935b1821076e03b855122c23e7421a81b1036a06e431e896a832701dc10a401f80ee007c3a781931fa5007e0c98fd308660e740c9850700ee48f4158801f2dde0db41cc802303b625dc23f82cb29121abc37a8e1e859725fc19d801912c63bdc1e2401f873a01dc158923d086601040c985071a62008c2c38015073211fc34583c1035209b400f90ac832716442c98193062654da0c9c077247a1d3c00c891e8323349c369401780920484091801704fa17ea0b1c96113b227e40b189f0802f01240918121008206ec0e28195032201a42628023002a064c285925d0866396c00b94cd05964ba418182f08597497c76e837714d20dac3698399041e0bf486c91f723ea04ac80441938092048c09085fa80930b54024837103260104024814905e5072e2608376832701242328d26809301240c9800f0022004c0208043267e04bc4179317039611740b88d030785072e22e80690c8e18e432088290a36142ca918481039635bc2b183a48397190431c94571669064e024933f069a0ccc9ce84db0bf611744148023032627fc10a41718046064a024c44305aa01a498b8171105e5a04094810b00d2072c22e83f7262e012428682cb08ca0ccc26280231a061e640c98e0f25120f0c1cc86470c721b2418d450d80d2131410740498902523c2d480488637015c23c42cb839611742328333004600542fa850b0b4220bc0c98d031d55072e93d8c010b4244da034c2d50a1a11942fd8edd0a16146400c84d7073a0e5c1bb8d270da601a418d8a6924be396c1b5406988ca008c00a821526820b2c124810f039601a228ccddf0a1b14342fd827d025d143622e85190a5220bc29683970a1914b6414939d072e1f02294d6ef04fa136c1cb88292c3914661ce8333004600540c98669199a5b6c47e811b116e15cc9ce850b1a76003c59a450d8da65874470882e89ef313c4f98cb3176a5854650418f8272063a278c5c30ef1100620080b289df395c87d40dda3da2c3c156912b140201dc09980232cb22ea491280dd0d35088611086c889b3226c451889e89af01044cb44d18a0e16bc2cd83fa8983085423e852326820f0410544af849e082a23ec05d06ed081603b82050b6511c624e96be888701040ac417d804605f2216cb1d0e221e7c1d943adad760f04259437f8172138214ac44314f108c678585e31ddd089e2a485051259068642f90ca80fb0a3c144906280a701dc78b80530f7e3cdc03e836d073a0e647c580b31efe05541bf806f11063e04118842d1e925a3c14a8c5b0022068203ecf3700a63c1c03b8f17073a0e642838f631f163dec05983ad1efe055411382311e92150c7c784fd0a2a321c2c2856880a73cdc03b8f631e2e00d428396ef06da01041cc8f8f1ef63dfc0298f3f00fa1ce4366871902b243f203ec3991efe141cb77836d075a53ec7a4956118b601f425b44698d2a17fa22cc02328a508166b58204887715342be4439818e19ea21bc5af09d616742d08ede8843006418142dd85ba1f72205c1b50372261a1c6c4eb071a135a1f2c88b13450e0e027867a85a700d4ab44177890e4e0a07cd25f0e65) (ReplayFast.packedGroup 6 0x1c7c3c4871d0e761c843ad872309760cb46ec8451089e10642e0836721ba0e7c27f8351218607f486f858d0bc2453c1e783d5213a026c05e938f0b564344855841b0a2a107c1d881d50a72435435d829b27ee037c301810721762a44063807306890d9e03b90c306a3178c0fe431386a207f427c831321ae3ca4904858d06ce430c78096c886cf07f47d78f291462084484e43139f5e0c4c1a8c33521b90c4e0fe8f290aa228c484e8313020e0d9c869839721b216ac1a8436783fa3ca4518909d0b1a48246b290d106da5aec1d583d286270c4c868836d06cd0c4e0fe8f290b1a13e4904831286cf09f486f4361804625c21a8d63d06a10d769c08c6d1aee4db2189c02b012507f61ae91fb03fa0c4c86d435d83fa154418d434d80a647ec7b78261069a14dc29c91e31c0a45321a6c05323f607f486d85851dde223a0fecccf041a3dbc8e882132016448402691a301723b6cb6284cb0d1a1a5c8fe925b0e4a53340fe8897020e0a64203917f16c647aa009c05300250cd6029802300250c6e86d91fb0a02402c18d914d05b23dba18dd1fb2016436c777831b224214047b780b90ac10c6e86d91fb0a02402c01a8e2f1dde539c2d591e28627402c02980230026474428192b71edd0bf65758aef26c22ba2175c7ed16122c0c20794df0e221c543cf876f10c60ecc56a42e19fd20fba15fd0bd1fce08dc8c842b59f4208dc84a42a985be49e4153c2df01ad0a9602996da8547014c47e4295820a0a92143c0532561031602580c50ced0a163eb84cf11ad081636895548123024407c41d7849239f20e1cb87038619546298267196d070e62a82671971064e4fb89f313f227b40dc844d092a563a0aec10f0046070c47e819314c60724176815d07760baa0e1ca8303920a9caee8cb08327121c47e94270046121c0c98813050e2afa0c9c01911e505760ae8c97091e32a20aec9cf2b2232520a0c4f719690466303881681f3392415c921d268e071c0e480f9028207fc9958023008604640ae80a90582323c16089f7079632da0aec0af2052007441641198046010ca2b968c8123010c011808f09722a8c4ec40439c9e057408c8b0b243a143c0868091008609a415c808f22c236a46298c4b189e15dcb0e86bd273e112c2d580a106fe0e2c536947318990576134808f13b1046615c921d00865b346d7808f02b9024690e82b90232010c1348e3f1616023c4ec8c4f108e23f462a80a114da02440c988811899064e9ab83bb1a4d0246134809082bb31240e482a901e631320a0d38f06d2147c9cf408f8046023c0a094530582463a0a0c261243a043415c80a1008636a49cf81f50046023c5858141196627dc5af8a852886026438781730f1e18ac65d86091935050690e810d0572028401182c1146e0c0c2d9900e811f008c0e4808f058227dc65d8a85036a391c38a86b703922a140288141287232b2047c023011e05744fb408f8572487402881630cc207240478a8703260d74657419380460aa43d69222811f01440e481c70046023c243849b091e4f8453f87ad110d023e0288661036a0c74387878f0e1a1b84388879f03924bd43e7861f0c5218ac2a8808f0c6e175c9e79705093a11142f2858d14fe36a419a408f821a023c15a81f50f422cca0b1c023135105760da81c919762a1432d831d0e1e1e3c0a0884d1959050601182a90f5a5172048c8fb15c9014e029804382ba09a40a080770086024406080150aca232ca1f816305d6159c2c9859103ad02462b38077008609a400a81410aca232c2c985910122372c7ec416384d20afc133916082bb02442c883c3008601dc69341418b26010cb8240bb83161cbc0a04043888a01dc0218267028e4f7c04882690aa2121c1cd84a126a238247ce916110e218140a093dc8087010c33793cf0086099c0c982690aa2121c1cd849d02c61644249860103b602ec65793dd189902ee133855104d2058c0ed83f9017602449a882610cde159c00a81c3027632445b0815d040a1ac46328a6083b706bc0da8a6c83871804133855104d2058c05d93dd147203bc629416392c227644fc89f103624f6a08dcbad13f1010e0c9809104d21544021848707364d4455f8f9d04ce45843f793dd0c02124a021c59100860e841bd8269002a01dc2a882670386176c334811b090631dc2a286010a222da40ed838b1026058c05d90310c5a404a0edcabf1f3a45843f784348387010c1d0837b032615942b3844504d2005403b8551038634ec0ed838b157e3e748b0943f0fde062c41c41db84d2154440981630176124c56d900883870e841bd826900ee15440e1881302c6151405d8ff720263eec1428eba817702ec1fc808707f9070e134838b157e0bac8b0943f0fde170c15f9506832715942b38269002a18dc2ea8f9511ca099c2338091088a09a43f3849d00a21be40e180f3195e313453f83611809010e2b396ef0b22164c02182e10666064a021c593073a11549e7859304ce0e642b396ef073a076c021969083b709a4048839926a20e7403b821507d218040ed428580a601dc48a849f0235081e27382070b710a060e4820980321f8a0ebc0770a1e244a0e5c05d2be5064622d93408123014c03b8091271e0f8c03b8091271e22ea048c09100ee2b02048c5670121014e029854504c2164c2c885650ace09a400a807707c6))))) (q (q (q (ReplayFast.packedGroup 6 0xdae011896a86cf008c4b0435f804628aa1a8c02313890d360118a2c868b008c4ce43418046277a196c02313c50c3601189e685b7008c4b342c5804628a2136c023143909a601189e884cb008c4d842318046287a10fc02313c10056011801483b71f6cac941a185ee48ec19c418f860e063a03ec93100fa06820c9c2ef1c09057605c8276806300c40fe80c72011050601f8158817f156407f401382823d940fe8013017e3ca41068f3b1ee63a24a66924c81ff010c042401383fa16347b8833500263d2c0fe858d1ee201dc7ab80bf1e52083479d82990a2e03fc083828b0a123d9427d924d0c5a3dcc1a185db0e361bb44fe94d71ed103fe05f8f29299a3dca009c0bf1e52004c01f80ff03fa1634a098f7081ff02fc79481fd041a3cec28b80ff1eca234c78740ff8886004e0fe80131ee205047b2924d017e3ca406f80fe828302fc6678f288027008c0098f65249a07f40a080131eca02fc794842301fd050605f8f290a12176ca1e8f7280e3050409b80710bcd050629b8389070e04ec1d785e6817f3c3c01a80bf02820cd40f08c0303263dc40fe84fd02ba539c1308e051ecd064e0fe8141066a3dc42c681e1180600920a0c0bf02823dc402985431d623dca0a0c1e10aa2300c3438f64817f05047b281e1017e1a1a0a0c141066a3dc20a0cf4303c2364429c81fd09fa16342af878d0d9a0572063c12b066a13f47b880b929720cd47b880b9006a0784b1e81930d1a19e4063836d23b6067c3ff94bd23ca10643f4807f0a9a0e5c1ca83f70c1d031e0f0833503261a5c3c1868d24b658f40118f7101720ddc06381db042a08c4177814104da4a7ca7641db83c200d41088a47043e555412088d883270cd47b880b90001057627e8e791b863c3a0a0c5850a5e0d32068c4f912321c7433e864901a23d5c7b58f291c6603fe1068f3a81a313e495b40a78f960b6c22f40738cc210b458e87110f3e51a460e89c10792303a023c10d0141010e35e826101a2099413480ff008e0c5402193df0326011c9ef82c504d203fc18a8043014e05047ce82fb147e08bc0394141888a0d7a053c01927be0b140a980ff061a050422280a6828309a407f8047062a010c0ed870f0f1e1c443cf80530b0a0504ac283b302b90c36023831500a606d49ef82c511fa09a407f804303b61c543b78863061a1cdc039879b21ed0c3613480ff008e0c5402181db0e2a1dbc162886305f64f7c25d87cf21ee08bc64a42c584d203fc0238315008632ec17d81c9287e32cc117959119590aee2228019014d09960688047062a0c0a104c4fd0411087e0298585119e36b4104c4f921b9076e58e8317036a27da068c0ff008e0c5402180530b0a08240688fed21864694854913a81a3014c104963d0b0a034485590dd062614e45b487d7219d03460fe858509fa0aec6e180350d8a076c33e80d104c908262c28e0503fa087c10484fd057600d40ed8e2f1da2099215dc1fd09fa16141088f0f1f8e00bc6b642658b0a189a10fc047062a03fc02180530b0a3fb486191a510b6466a104c1fd0b0a0c4c1088b69219e3a2484e41db80a607f42c282111ee235b489141c397d60e8a0b9c1b703b60724627404782e6099c5cd80ff008631249ef8a6d060607f44a68047024a13220b9c0ff04ce3154629826913b2010c62789cf189101ce0398ca90386325a07fc17301fd070e2478cb482e7099c16a811780320c3447c40ff9066099c07f866904d2291418182d500c2043c2fe844504ca4c6c4f98afb180e2a0415d80871fd9043e0298da881ff19a4143826704d2458205ac2112395021607f80ef197202d4658810f18a248d4387878f0e2a1adc3b787110e96008c07f89f5015a199c162849522e211142238ca31cb60f5c4118a83176e03a4304815f0c3e105429a8087010a1f5a087ccb1004627d4056810f022e2a0c24b8cb922e21dac359832d176d02d665882c5015a02d400c8cb9092a045c628931b088a111c69387590956328a08bc0ad01fe008c65c8495029a30c430389f5036e043c9dd40b5996202d45db80ad150603a408780ad1506125c01189f5036e045c0af86b30ed653d465c410f81fe19b416280ad088a111c10f8ca2816b32c40568a83092e008c4fa81b701fe0b146288667294a4c6c18e8445088e1c5465186b7021e02d46938bb7057650e46048cab087a5a7492881f516ba15ac0b940ff815a32dc1048a8301fe31440e18cb1089a4cea0e1cbb701fe314401189f5196e0b1405683371c7e328a07fc25d04122a0c1a0802313ea045c0d782c525960c5465c830103860fac655849d01fd0d066588bb7004627d40568cb704122a0c305876b0d66125c196c0e9022e057a104c1c904120b161a28a8305720b14658832d06810d1615c82c519620cb462892350e2a1dbc056860b05aa32da162c2c5039256ea196c31f058b0cb454182b9015a008c0e489f5196206dc1a28743058a32dc604936119710d161968a83039232c415c834198a248d438a870f0ede1e3c65c802313ea072465881b7015a22944318607196e0534618432d82a6008c4fa8117176e01dc57e900d1e1e084c46c96711f5e09240f281e31f8e35b40fe429b8cea168a0eac4f900562a9a06fc58d1d11031e803812b23e101ce774917680633ca4018831306f100c686c8313219e435c20480310682) (ReplayFast.packedGroup 6 0xb740d1837500a628d495e85d28347096c1ba849f00ee068c029923d146a0854100838e8767297487d438f80ee014c94f967900bd0dd612d825d00ee127c0d18375247a10843a743758bf61d9c09780190606243a0d1c1a304b701dc12d41a385ba0e3c0d1960906e9068e06981a286eb01dc2fd8375270a0dd40298eb71de60bb21bac0531d6e0dd21c7c07700a6085494f828286eb01dc1ba832706ea01dc02982150fd60a0c2dc437580ee08541818323064a097494f86be86bb2d6c1e6847e85bb0cd41bc421f8f7a087a143c423018108c602985692ba6351a0bdc47d16b632a4617817b15f507b655184c4813f014c75b841b0cae15442648639057a07141ff810d04ba132c582830b0ade1e4428382f7172e209404f86210f561ecc3cb858f0bbe11f43ba86052c8e08c43e9839b1c59027e1b5849b07dd0126029841b0aa2012426481130a4e3d8c9e8833523610126029852900c20c3c0e28049013e07b43a785eb08f907b694b8a0107dd027e03080531d6e00642dc957d060207b42a193431a5a027a0f6c52919fe123425282b083c70c7c00941df858a077c0f18267065a0c0c187865b0632006426487110f3e0b241ff83b3088a129c21141e383c6077c16284c90caa099c19683030632011c00c871107fe1e7c64f83b283c7077c133830e83bf07b429482c500a616148ff91a70ab6084c86f81e30422077cb1f41ed80a607b473d86bd1e15095e18990ce83db099c181893f05f50696702835c82d70bec08340fd8b3a16da032c12f002e0dd200dc1a528460a1c02985771b5223f4032801b025e20bc98b92b52e0e0db41f188f5037621dc13086bd09d23b6418193b704ae041c240820f239e47a407e92d88037006c02982870b0a1af41088e7102d63b640f68585050e014c0328e711db20b741b9811f05f61aa41db83a283db00cc0f642dd80660c0c0f6c1fd03bf004c6b6912482d7006c73882110d7a014c032858502d6006c2bb8287114e0e5c1e1401b80a6019400d9423050e4e841bc96f30426077c1cb814483bf014c181887703bd006e222828727425bccb2280532dba508c2118b0d25c215dc00d8349069649440f6838f072e009c2b98e770c120b741078087206917a605c8f311f0a04ac7c343c3850e0db444892b4850f0a1c02996dd078616cc0fe8ccf0626031c807428780a60a1c337801925f50f0e1438671084109c642a90a6836306c434585e8836306c43d283c30d0a0eec16286a304e11a6e0e282cf254909c632f82708bd307ac16283bb0d4609a41dd866103621e941e1868504e3170c2f441eb83920c0a0d8c3c30d0a0eec38b81eb04d2537c91a81b1058a07241b041eb8d160b1437d83c30d0a0eec34d84c108b609b4228939503d609c43d183610ede182a34dc69b0d471134228469b863e0302138c2f70a6a09c427f468ba57a1184260468587760af429a40fd81fa436414791a081fb420482380fd062102a60da836a8047008c0544073804601ca175c02305d5046e011811a8177008c05d467f80462c22334c0232d1909d60118274881f008c2074015802a34ea205c02308150e3600a838c8cb3008c77b43e580460f92327c023259d002e00a800a8077005401d464b802a192a326c02324e1066e011819a848f008c12342018046080231ec02317a518e601192608c6f008c56545cf802a173a046c0150119104e01184128c67005442c453f802a14fa317c02310d918b601187ec8c57008c6ee41a9802a06a230dc02325411236011848c8c33008c39a425180460942309c0230c99183e01187f2827b008c09e41ed802a07b2306c0231429182600a8b1e82f300540bc45b5802a16d2301c02310fd180600a880c8bfb008c9bf45f980462b7a235c02308d517de0118ad28beb008c306435780460d5a2f8c01525cd179e00a8ffa8bc3005460b45d9802a39a2129c02304a5175601192ba8ba7008c8c745d1802a4aca2e6c0232445169e00a85a68b97008c30c45c9802a4a522e3c0151f2916c601188fa8b5f005477045ad804622222d4c02325dd16960118a0686df008c1b745a3804626aa2cfc02312c50cee011833a8b3700543524595802a24122c9c0230fdd053e00a814e8b23008cb4c4587802a23722bec023289515ee011945c8aeb008c5024573802a22ca058c023016115c601187d48acf008c3e84565804626422afc0230ff1153601187f48a8b008c3e6453d804626b229ac023137114c601189a68a5b008c4d74529804626ca013c015004d1496011898c8a3f008c4ba451b804625ea28cc0231315143e01189d28a1b008c4ea450780462742281c02312f113fe01189d689ef008c4e644f5802a13d2279c02312b1138e011897289a3008c4c744cf80462682265c023133513260118a26898b008c4ec44c1804627e225fc023137912ae011897c8927008c4f84483804627aa23fc023132911f601189f288f3008c50b445f8046286a22ac02312c911460118a12889f008c4df443d8046284221ac023141510b601189dc8847008c360441f8046286220dc0231449105601189e48813008c4da43ff8046270a1fec02313090fe601189f687df008c50643eb804626621e9c023133d0f3e0118982878b008c4ad43c3804627221ddc023145d0ec6011895e873b008c4b64389804625721c3c02312dd)) (q (ReplayFast.packedGroup 6 0xb7613082ba85a700acacd42bb80a6161481b8f131f7a223c29c8537197a3f82159cf33046e3c4a158c6bd04290a6e02986bd17fd0a068d690c9238e19247fc427b86f2096e22d94c084530db476d90e083bb505411441218502010428581dd003224e414d837704b6048466585cb1b060bcc2da92ae84b724e414d83770502533410a934104b609ea14dc12502460a0402094cd00320bcc43d85ca8503533449c950b06f20dcc0c8821483bb077449c427b802e142ca0a85a684b710cc1bc41f1804a2bcc1e584aa83271404169403783e23c9c01b8f59066a3d847af858d04f600dc7ac833503e2096c7b0853703263d6a13dc6271e19096e78681f11e4e00dc7ac83351ec23d0429c8f5f0b1a189a0f8c037199e3d6201bc0371ec206a60d68020806f00dc19e81a8806f083419e8f391ebe3c347ac803701bd06a67938f0d0c923d6208ac4872d7d04460d4837080ff14c41228ba7079609145d38531079a2e940e48b9f14a62e741228b9b174e14c41e68ba52d362e8403f87670b8219743d68ba3089212441ec936708c219ac5d58b910c0a09ac38586171dda16243bc407f848a2e9c29883cd01de2e92013c1150b0202bc0ff8f8307825c1c2c8843b00fe0444013825b03e20bba12dc4f504f6179a122c24528462e6a122cba5173614c41e483cd173a006c5d34231876229cc1e483cd14da29bc00d8a74844f15ac12241fb8246172a09acac7026a147a0f7c5910b45077600b8bf88353005c1bc416782ce0e9a055c65f015504f60d4813c810301dc04041458c6a05120dec45b0d3505ce0da8172835b1034024406989ba01a20d4c0530a91066e02492fa8333012458a417f87be1d3a0a6c0530c95051632082b281e300ac078408da1fa3d8a003c007033102162eb808c80d313ac29f405b857206ec00c82ed2742129c0a2810d0942101402d8085029a01a43ef8804810b016c0218085028a121c15c81c900920aec1098211147e3e2487d922d245644b42ac85ba80b700641768ea50376051425093a1094e1014243810d02120ae40e4804905aa016c2c2801b1c220ddc47e82610d7a139427385231bae54e4783817f03361a840f785e90bf1066e2778f071a36210c0b086f318e235b409584011f9105fe783804902fe346c421816118e235b421180b91fa1016e0e486750376051425080192742129c20282ed1d4a042c086810906ee0de41a48397069617240de81a900b63844b0581ad05ce18520bfc46b003628820bbc4e71bad05d618181fc81770064097408f861213c2024c0770092023c05d882f046104f60d18053124104d61e680248153164c05440dd8cc2199c68940a9983e02a431740bb8a0a142404781a30042014c05d892901ba012403b82152cf20f04100885081bb068c010804900a6077403b80bb12520db40478eb7076a16bc1c5839b008a17c406e863f25a60b8c0fd874f262a09741f082dc81bb068c010804900a607741b683b5011e01142f88077042a16ac1cd835906aa3adc06e9315040220942ca830081bb09740ff829a8177068c2328020811f00840d18465011d027e3c5848c811f068c010805307f624a4047804903ba3adca58957d01c60db41d5807700320e841c583b7041e12dc09a934f04b60ac45109207206a175499a83d0811f0124029802103ba3adc0d194b106da05b41cd8a7b27820c02010c0490346014c03b8551011e027ca448673039a59e475b8487094612741cd95370782008405d864702ea021409e80dd13f6085422b8051251207d49c7809501e62be46578b591da6506431140dd866a01dc3a789c700a20bd4a7b80dc827b18343b340bb8092027c029808f2cf252241cd91552c3900864148020813f068c0298227011e012402980772cf2027c33687fb10525af44ff961d0a82480c2b4409f811e027c19280531d6e01240d18077017614242b495d30dea08c429f86450f2a386205dc08f04ba027c19180532cf201dc10a885103ea014c042835b0092068c222855101c6006409e830106ba02ec1b3847d02e306cc6e640bb8ade0f343d08a810dd2021c48886b7195205dc0af409f866a47547b981fd09f620849e8408f8346014c047809f0ba6014c8f084450aa202140f6813d02e202ec2f6845882e3014c2828562813f023c1ba85b2811f023c02880530c55023e02480530aa2023c0b18bbb0ba62e6c0da87ad1766123c9ed408f83461114047809f08c6014c0428551148a07b40cd931b0cca187c0bf847c813f027c047413d996a045e1e684c0813f01dc08b408f811e014c0428b870092154462a84c5154605cc3d68c4d2d521ed435b81c9287229b2047c08f013e01dc140409f80ee0c0c8d3404980a601dc0248669013e15ec2d9813d02e24a340114171827a014c02481eb127104f602980491272068c028845703925224b3c849d06c6021407984310925027e02981710093068c23280531d6e54dc09e838f0346111403b855108c2169411a833b0aea167c494849b0c4203a43da876f0d6e18c40af8087013e012209ec38f00a63adc19a81a300ee54dc0a481c9003206ec22d833b0e1224a409e893b140212841f9413d8c6e0a2c19282f7027a08721c7c053034611842d1413d84ba04f21bac46303450b7602981a3088a01dc15890c7126e34cc1e6889884b71d9c55282b08347) (q (ReplayFast.packedGroup 6 0xcc4642853700de362420184b7208a352c00084d50d1a1a4406287270e7a1a743c488df2aa20f54045855d075e1f12036c9170ee1013e02982610d7a010c01e837300c602e4015800d0b0a013c03a80932d8a13e434890f10d3a381485b806d2a2e03c4b1e81530605018e00680530b0a22f47df8fb3065e379428a804f197e1df47c986790d020d4c7da84191c0a3ea4715859726123edc2cc8fc109ae3eaa01ec0390562010c00d81908073010c23286bd006a0ae422280430036014c130800d0b0a508c738845b007a0b2401c8c7104de018c04280c3246a0c5c05e81de81871c4438686f10dc2030c0658d6d005a00bc14840cb8e221bdc9ca829f2c660a840c18b73053a117a061cdbb059601cc30795dd1845021620582ea807b111435e804300360a8c0298261001a1614a1184651ce2116c01a803918e200f415c8125024e0b2408f80630de6206c70f84ed042e03ac382809d0c9e194c2998d210632379428a870f0f02352c36d95310d2a02e42ff802f0471018e0398766807b014c35e800d18e2010c01a801b04c2161415894c104c600f41818313247a1cc48ee403d82a600640dd874f10a21444384852b043a00b4b0c95328073010c00d805304c200342c2862d00720de45b483a31c0a1bbc744825b09b100e602180630086006c1a4862d00a6098401c803d0b66029c70282df074a0c0c10e8053001a31c401a858502da09143848f0707da1d3a01ec437019100e6021801b0c5a014c13082fb2c7a0774064403580260bec16b806b02a600f402182a300a60d2c1a480351c3e0564ad28f071e2e00e47c8403580a601ac1308e0505f60b7c02183a502da00d403185b2806b006c0298261001a31c40b08f37001a014c2c28f17006a04ac38c83e70d8a3cf433e82631bca3de2035c303002500f6021806b284600f2035c04300c756f4152403d801a014c2c2806b00c63cd401e80851d123cf2042c04306f2006c12d406380d6010c1b9837900a63b6400d800d0b0a018c43480df11ae3c8c28881ca80c71114006858500c602142d98f48810b014c1308e05074501ae0298f2b001a3dd40958f1080c708cc29c840f0cfe18b420581e9019623a43c385bf2a2900e636b8f48801b1af401c8f33001a43a4027806321de01d47de40638072014c35e9101223242d45198fbc801b010c00682b104c2006c291805d04c64d04af9845b0696056409740398b0a03fc0358053007240dc04282e3001a0984158806322d614ec14d803500360d2c16c80b900ea0b3445c921914120b5c1319267034d02160298039206e018c1bd800d056209847c6806b010a0a8c06180752a8e006c90c826306da271c0d3408580d600e40298f8d001a099c13082b1206e018c03a92190a4653b4061801b06960d241b682632682069c04295b3044a0bfc0fe40c3801a0ac402980391f1a40dc03180752432148c035837b2d760eb454b96f3032a110c094406b80a6018c1bd83a2807307f413383030a021614031885b001a3fe40618fa109a61b2c35580390a6e01ac0f4829b03fa0984649837b02a6551c44e9533204a271c7f340c38b0a018c29b806b03d207f414d885b04ce0984649837b060605b49ef954707c240c2035c585001a018c42d850100d60a3c14480c3250a1e34366953b20723e847f384d72029030e2c2800d00c601ac144828f03fa216c029829b056a40e43968fe680d7216c7fc406383fa00340298063238e487c88c916b00d60e5c917829b206e01b4061909502aa520ca6982cd0512135c8c8415580a602e47c640c3851e1942035c06300a6482c90f911905361a1a031c58500c64464061829b00d6032c29c878d0c4e1b34a9d901480d7446403540c38186099c88c82a30536055429c916d09ae387a0aac26103c2161431382ba81874464280800d0b0a030c1cb829b02aa14e431381e91ff20a3c7d041558536459482b8fe102aa51fc05c8f448187078488c85010b0a0a6c01992410d8e1e24949806b8d0e454a031c063046e4082031c585204238bc31386cb0a6614e434f915d253a01ac9458f7c801b003402993b500c6064c0e8800d00a60e940c9806300a60984702821105c602e42a280c30a020b642b0910a818700d48b5912f2906534c02684cd059a09cc34c88b92322030c16b95b683a3014c14d82372232487a0c9c06303c2064c81082610576381414d4193801a014c9da40638452018c6678fbc80c7018c35e8f3280c71af40068053220209841d282111c0a428485a804d14650036006805304521af41338fbd1e6602e41cb90ef00de0844850804d00c63bbc181815305a5018e02680b90056097ca6e400d80c608a435e8397001a3c4c15981931ef90036114805304c207f4006829b00c608dc1088fcd0d7a099cad682bf05ba01341cb9021066200bc0e8830302da10e47d042dd80d657d415285b320710036031850104521af413083970b0a0b74447819301720b642998a41001a4572031c58501fe014c1148397243e3e3481b8211225e013403783310d7a44040e880b92946099c1a582d300c6054c34686910cee1a74061885d01f60a6c77782b52b5a10e415f422980a608a41d142e380a616147c690a91e8908a602982110426098476c8e0505360b7417180430d0e0de41b98f3304524282171c0530b0a482c8a990a921c1) (ReplayFast.packedGroup 6 0xd541c685c72bdd000e001814f0bb600643844003826a0dec0a7815300ce04c413285290a7a113402485710ace19742ed85b30a6a1814113858d0b1215642aa8553000a3a9c80c87770b7a000a002c0e311864b0c0028724844f1814244920f1816101c3da870b08d904d6033853d0a5204c4132848904de01242ed83c109a215bc09a85b30a6a15643028f91241e1e4c29393d0829f019c29e852902620994244844d04de0a7414f860b03661db43b487550dc21d740a7837b078213442b7970f0a5a17041ec87bb08520d3c0c483bd044e35e4121414f827614a4244826f053a1ef4237852d07ae0d54a05413180ce14a429e826f053a012432e838b02620e7c250829f0a6a182c3b6876b0f3e1e3cb8782ff0a5904c614e826f071624ac2bf8529089a012419e834b0692053c43e859b0ba20a7c24383d70c161db43a5841080cf176c1e68131053a09bc17a838b0afe24ac5e78317067a0d2c1a4814f0b36174424383d708665c3c4538bd90d42161c20880670e8e2dac3a8822a862f0124606826e85eb04c417a831700fe06f414e4317826209bc14e82f507e20c2618a825285eb04c41e68bcf0bb61a845ec85c117c219745f6826b2d52156456341318cba0cbc198813100862ec43d685c117660c5c03f92bd1236111452a8baf1d0a09ac3b096a90f3e0bd2098c33b03920cc43d6832f0bb616cc02884611162068c0988be717ae296c2e084491c8e48b4388879f061104c62ed834517be1124a96831510f204c21a2c48711690cc619783cb17922efc19884a3093a295c5e08e9917790ceea0d807e866322c4b45432f87960cbcb458bc92da6114c03f967b14ae0cc42388bc08663391c387878f0c0a205c5de432fad361eb45d9831722aa01fa18bc043039215b452a43098b1a23ba17fc5c1102a112417ac58d0bc90bc6ad28e6085db01bc0438108854f014413341c79aa20a3c3e4418780920e6ca444175a9da0aca08bc019030d01ce12d8073054103ce0ff839280e70ae41648072817f02fc021c117196a03bc0e38c55008632ec1608bba808705d40e38c55022e32d40e484c101fe20dc3888755008603bc65d80510f5a32bc71f8ca708920f642e08425069e03ca0bac2a7038e045c65a81c902e90a9e1538b61038e315426080ff057220dc38786db022e32d40e48a8704222c041e58c912052085c2c68c56854f0bac0e3c4c1022e32d416792cb03922a1c58080870ce6071c0108bbb05da16cc0b480a7054e31d2176c11701de32d2175c24104a5045e08b80fe85cf54bc30e85b285c7009427183cd157109de134849b04ed048623b84aa8003000409041f1800207c209ac0010269027e000809e83df00040f741ed800207b206ec00101b901960008064804f0004013411180020442011c001004509d6000827485bb000422c42d98002196216bc00107c902b600080ac84030004100417d800205f2012c00100490b4e0008bdc859700043f242bf80022362128c00104a10aee00082f0856b00041ad428380020a0a159c00111d90ac60008602854b00042fe42a380022e22150c00106ad0a7e00085d4853b00042e9429b800230d2148c001115909de00085a484e700041b7426f8002168a134c0010b3d099e000833a846b000411a425580020952131c0012ce90986000893884bf00042be425b800215d2129c0011469091600086748473000452f42338002143a114c001172908960008a6a8447000461f420980022ce20fdc00119a107a60008d0083bf000455441dd80022dc20e8c0011879072e000841e8357000420d41a7800210520ccc00108110656000839c8327000453a419180022f6a0bbc00118fd05860008be882ab000463c410f80022dea084c00106bd03c6000835081d700041a640df80020d1206ac00117e9032e0008b4a818f00045f840c58002341a061c00116e902f60008a50816f0004533409380022cfa045c00112890216000894081030004689407580022a72038c001156101be0008aae80db000464040638002345202dc001188901660008b7c80a7000468c404f80022f8a021c0010b9900f65988ab3077500e65b580d50c6500d600c81fa806309a4578808714ed005e000801680570ab4882401b824601042e5400184ce0002006c25300b206ac68740018086508c35e804300020de401a810f0036033426183030d7a0034029858504120c4c01780c71ada3f1c1088433025d006e35e804300020ddc1bc803500360a8c087800d00a64d041588e6f005600c417682231b7a04240bb4031860608241898081018e22147e3402b8086006c0008377268209846cd810f1cde000435e804306f2006c130802b044607640cc84a5006100ae00082b105aa0c0c004c5b300b5000635e8035001a161400084fd005e00246f284690f010026004800d000213f4021803d00720ac400d805304c23fc46c2901d00563814129901b20020e9420184b7090e3e7c147814b1cc609dc361804b017a02dc39380708057014c80e86bd0b0a3f6c42090f28013003400084fd0d7a010c01e80390562006c02982610b0a02e40048d8d236a09dc844802b1c0a2104a5c402b80a64844437884104a6476c20184b680031af4021803d06e600e415884450036014c130800d0b0a018c01580b9009e43ac6f184f900da42bc702825321ce)))) (q (q (ReplayFast.packedGroup 6 0x90405a8303017e06a400090a3220203941738c8281fb094c0d4800101fa040c12684b1246603948994103835200045ff80e509b103f60d48f9109c217cc2f7822081eb2a4c8e540f3851e041a076c09d01d901ee03d8d50805700ac8e540ed85ba000442540e584a6090428b8e3a816b06a400081fd002602fc86e912310221b3caaa409d8426017203fd4cd0d1a496ca1982970532389c10e405d84c2010c05f81e101fe000402e8253015e1604814821700fe07b41e6925103720e04249407f81fe010c32b80bf189e11f411d968280bb017403f8333033501fe2898019184d017602e8ccf0335017612e804301fe06a417b8ccf00ba11fc27b818d090e0ea202ec25d199e03fc0d483cd07460e2c0bd405580020852022c219047a03d436c403b815a20c421e400184220834000805502c2000407785b3000600ec0228055041a02fc8828a9301690156010804580aa06b40224055800209241298673039a4b2c649840310f212d2022c20d02c2000201dc001049200ec965825280770b7c38195ac801b118c2d940018076011400680490002000c02e825304a20844141820d049e080c08187c90516015405385a1115e3bcc181854f02ce142c27a405d841a011418f800300760034024800102061f2414580550386029a02ac1c704e201f2005c4db09ca002c6c1403b801a012402e831500aa08340818fdd007600a402086ef04ba597c5ff80fd0686178ca768725052e1bf4161403b80aa011402e800d00020c7c01d4055808a01741918325063e0034000805500fe02740ac85e10a42306204ec07f0092003401f804108ca11749c780fc80ff011402e832300920004192831f001a01fc04e804902b22c1c22092730b9e18fc323819d0c76119c1a48485003212941d34055801e0154220407f808a0174191820d01ca01fc60c800f0881039602e800d009214746c18130813b01041d1405d8842011202bc20f00ad0116022800d849208341298211001a01740eb854701ca027400380ed01b62f2c19483e881cb139c2758ee4813b16e40d0925f1996353c105405d84920844106800d00ba001c03385a1009237d4400405d80c20924106821100920034129810d038a0274a0a8003247a110c400400d8492094c38182df04020c9464983e908060be40248001074600341d6836d253d0116024820d2c790036124819f1926100c129820104aa0c9400689b6800f10fc0014001841a0004003807700920e6c1cc814d2912019c1588045060607042ca4007800216ac08182b909c21f24b1e814f262e2ffc0728841000e1bbc76c8e1727a21c941bf86cd0296029c7df8e71017d001e291805d05720e5c1b6881906d2001c72d81c5040203cc90e40e59406145434886970d1e1a7439287830d8a385c321814b0dde42dc7df839701ca015a0a7c5ab0002250c08140fd8dde2ffc2708e170e4a1a5c5b485ff1081000600c85ab0002053c024963d031e0c8c07e80cf0716058c07d40fd829e01242d5800117fe58f40c7832507560edc1dc884109c2554c33c871b1c2e1bbc053850b04fa03f40bc8376831f16ac0a78049031d058e2528852829f16ac0b1814f2836063e210963c829f053c0b1c0210b560582000c5ab00020084130816181de16cc053414f873622c2000c00104f504c6b1e83250206000c09880d300f5000600085ab07320d2c081815900f6000a000c5ab04f60e641a583970a16265cb1e800101fa522470f4131820658f400182ab00f5040e1088d50818f0e2c130407f80aa12ba033d3250005013e55683cd00e1000e027807f00064af4033846101fd013e0b1814f02c206d40018131018e02b411c849b0f9e040c02741638392000a0a7c13101fd000e0988002827f1db43aa93bf069e0efc1de80950c82293209dc631088e02b2001c0250006094c03f8131029e0a74137936328ae0fc4027834f0322109c056400382761d9c12e814f026206640db8003038a031c09f8863015904fe15f816f0ed61acc3b481990412026411c8275093203d40b1815f04520a4c0ec413b8e86000e098826f027e054c0cc814f0366000c12e82090616026414e818f009e058c09d86b10d661a243ae876b018e58941138364831f054c13a8199029e0e2c05684970602031c9e083d72e1e06441fb844719fe21d48b8819f03061db41a7962e827f04c40cc814f00060c7c11c80c705ee08a4303818f04de097410481ef009e122c09f94550c221c1c3b7870b06ca4d6414e8227888a0f5c20e8385032107be0cc879b015a1254478876725d211149dd418f829e06dc0b0c1310331000e001816082c709d411c837d009d05860a7807f28861c5435b8253026209bc14f819926c63c940274003800608440a7807f28861c543b786670372058425e826f03de08bc1f0416184a6053c098829d04de0fc418782a28007053c03f94430e2a1dbc187876705f6000c22280ba8007053c33381b9097a000c13780c7045e122c027414f8262058209ac1af031d04c6033829d00061d9c232811080cf000c07787668007019c0b1800308c2019c00185350a7a59ec95e83c500fe126c31e96bf093a1f3c13240058f3a1eac92a858d1815000e0338529053a14f4226813104ca1224001833d069214d430280050a5a17041ec826b0822302c3a6858d0f464952002c26f053a) (q (ReplayFast.packedGroup 6 0x12541c4838705b60c1c30385c10951018e2ac8170809f02b424a804f0c621dac3c780630212046411940638c621dac35981b3010e3c940af93690536088c07181d1071621ac09f80d4809f089403781950c0e23c2026c04f06c10116230825d00020aec04880450352000416782c500c6345c6798087000639c40748fd120763ff478b80b30aae0af4026811d184a36dc15784432031012e252804b098d02460228085155901160228461010a0b3c04840a38ade0c2c32b86070dd64eb2048c1df06d600041e58a8b19b2066a022c461008902260748708810755d4025ce0516dd0116025855b008a06ac04380030002111473880ad093603a40af86b51fa23c5c3a5804d1b6e105a025c0450356021c0d48e712075011612e82bf000252ec051845b008a11e42e0854d0abe156404880850352111406380830112184c40a87b10eaa040402585b31f21031e0228559047e1b743d9881507dd01161e58559010e097422d8001059e0114a5d823e808b156448880870db21b7437087b3102a025c6738cc101320114963838b186e085c71293c081470244042800104b6066c167834906964fc2048c25d00020aea045c1e3006d021612e80850352022cb1e81bf00320382045c085042605ba042c2f7010a03e412e8c46810b02140d480a7010a06a4001831f011605b40488c1b013709640594091811605b417b886b299d022e18f8146810b39c4a9080b480db0004b44403d804e094c00e8445007a0ae4036808508ca116c67883ef18c254b466f4085815a1114331947304a60f3421a936304cd01b601e8125000603a41818106807b02a40138253003a1114048803d065a119422d84c908f217043269506807b009c0548091007a094c00e808508b631ac15083c100da0dec36f870b0f7a4d8c6394085810a009c0548091007a094c00e84450796199418e87110e2a1c3c3aa86b70db601b4232845b19a633242e0808b030a06244648da102ad022e2e088ff120602a418e87150d6e1c443aa80a2810b009c0548091007a094c00e8445011606ac0aa808508ca116c16980dd010207a438887150e1e17043aa86b70db601b40fd809b01474de413b81011192057c0c1813701ce0e0c2154091807a094c00e84452676125c051846502ee0244b2940a3888a4cec331932701231dac36d806d054100f6056803d04ce01b612980012052085c40782ee807b1b74389937b227a10b2013c253003a1114036808708ca118401e8613085a031c15382b9004e11d201ec253003a01b404384610152119401e845b0112020c22281030226028c04883c10c164cec1bd87690eba4d8c10f411386824cec23c410380da06a41098125000603a43e480e5020d028e05480870112020c048933b054102462e081ab065a157c2a6937b0e221d54080804b0c9a00da025c67b0146012c215406d84a6007403680910206184c539846508b600f454d83370005040e129846100390246230836a80db094c00e8445097201b41d8826908aa4c6c2c0809080db12e4129844500da08c425c83cd263609a49b18262818f12e40438253246e1cdc1339363048d0246243860105b101b61e680ac807b111417685a90c3600f41e6933b070d00f61e6830c806309040d48001199e01ac18181fd006240347e382051ffd00c6036830303fa01ac6678003003a0904048855900620b042f5803c812306a4000832080db0c0c0fe806b000600740368091034e031c0438192818f09040d48001201a3f1c2ad93a2812307f400e824100020b04048406d80da0b042f58052812314bc3be925b2aaa3f1c2f582ec804707f40098107005a2554892401d84ba02440638173017e007405a802303da0f041c5967b0b6228e2048c04301fe02d42ed8091018e20dc387878f02e6044c0819506822703fc089858b016a031c1e680bf0bb6024441b871707960c1400e865d0bba1ee40ed8605022a322c9b18ca8822702fc07f80b50bb6024408940c7817e007405a85db012203fc26280c708fa010c0988113163a1c3c3c7871700860c1407f865d0bba162c3dc811b03020d9c40a8196826302d42628b1d0e1e1e3c388879f10cd031e07f84c5016a176c0489235078e120c387878f26c604c200ec0b50bb60244222801d0046010c05a80ff163a1c44387879f0f1e040c95f401d800240a407f83c1018e13141e6801c818f02d42ed809101fe197418c870f0f1e007425c83cd018e04c624993d30085040e314884e803b097400e81eb0006097422280b5189e11f40da80bf0316010a00ec0b50bb6007412e8090803b092c1208103042610bc092801d00063aa40d4800118063c1c4aa8a472139040e0d480bf234903f642b90e481f30c7c02a40ed80020fd2072c2530496249421740b98352095c7ff823723a502d607f80ed008602d405c80ef0ce6039419c8c3304ba2d7c634818c81cb03b407783f9008603fc5428911079632b43d68c8e8173000405a8215017e06a405c801303fa448c07284fb0666474a05cc001016a08540f080ff01da010c32b80bf01f20c3c1fc8c5302e602e49bb40f984a612e401b830f01f102d607680b503c6072403540b5816a0b3c1fc80bf01fe314c0b982cb07961c3c64786db054a085c05c823c816b02fc16882530426090400180b505f6040c0f280fc820703b4168821304a6) (ReplayFast.packedGroup 6 0x15bc0de82cf005a043494f80a100761a0c5958b2915c22c6432b84ac805b06f41678049007200b45708c41004e156409780ed129100b601c8041005a2b5461195df014500b604c86070cae15bc185802d165220fc58c95df011e03643ab86e70c464b1c5888b0d03f207dc10d8777277e171429383db0796239a016c0270432028c05d802d0b862aaa020c039099229640138791050d00e61628d05184a310c5958099020a4eb401386e9017604d4556402da58e2fcc9f14029805a094ca0d803904a600a4222809708922d5c15f92a680532adc01682530052008400180ef03920afc96581690b66029c16f817f002a0eca01cc02d01de02d455e402d807200b4171403f85a2018423285eb02ea019201cc03f008201a401c4041957201041848b530052132c06180490ab240340438a4f008b00643fb4041812e0c245a980290996030c17b8a4f16f2000c55c8087093603a40af93ab1da500e601f8b78805300a401c80ef05c500e6014803f1572506c55b402d8002176c02c40298052021416780ba805301140008029016a0aec0208b768053011401485db007e00e45bc84cb0186293c0d780870ab200b45f74045839212e401492bd008a2d8425c8045012e016c05a81390232126c3da86b72d5a11fa034c0ef16f1016e25c80a5008a292a014c05b007e2d2401481c9149100a62b28b4d00d22d0c0d7805b007e2d240148b47093a22c45a24069968a016c01f8b49156a011495e405b8bb62ad40008059857602d2014c029012d010608783cd008100fe020803f079a016202bc0c1002a0c42020c4cf007f00fc1e984e304a6010406f85590972012402b817109e5015e04295e28083112c23f81bd07d500fe01f804104a60b3c55e808501750106129803f036e00643fb83cd0196181cb0d8096807f00fc1e680bc807f094c00183cd093206dc08780ff037a077405582bd012600f64358015253d00e632e865500b100d6001881b252e47b2016c49b012d00a624d87ce803b013c0f8401b859a490200ac003003204940918015003600fc66793ed02821a4c10684dd265606749a18029006a007412e8ad115ca21cc18188a115b900a6057825302d2066a00dc015024a006ca1d8001271e38fc15a401b824a000c00d8029008250ec000802d0072023407e8df306861c9434b9345152617fc8764039802a003415a402da876000400a8af50032029400d8041024a000c0168aff0072000457f80250cba12ac0fa81ff156e15bc1e687a115f61b943718e3f0f3e1e3c58082ff15ed00e69248ad1057a4d12016c00108c60ad200dd43b003203ec09182f302b2497c00a811d024a000c127825300365bbc9ce84db09ba48f460c9343028a2094180401b82460064179824f024a056446085cb04a6000c1de818700da00340cd401588c2009c00c8015033608d200ac01508c2009c0918041005a08d200ac4610092009c012846508b6049400c800300720e941d4834906da110c667805700360854034809507160b8c12f81f5002a17d42b783cd15aa577c58c82bd052900e623280190b6600f4020834906da006c1cb8038807b016c01e406d826602344bb92b701f9016e00c925f1996118418084a503360544036403d84a6006492f8ccb08c2009c0918125065618d4738868323f2129402d819b007a01b605884b680b7010421983970bb1015e00c81230d4d013e00e8252809b094c00e82b480970f34292403d8092129423d83a280632ca40db8518805b02bc2c080cf0be1009e01d802d007a009c1818030804f00f401d80268063084c12980311fd900f601d802d08c2119400c81bb269a16cc1098ccf05ae015c01b402d88c2119401d8253048206a4000804b048a00f400c81bb1ce2000c17d816b03fa206c8ff8013005a255406b8db4807b00ec129804b00da118401e82688097000410a845b08c2119401d8253088a047c093804b08e602bc039404b807639c4230803d04d2000c0928253000240a405780e5085e0ba440d403b809600ec042831f0116000c738804d009e05fc6678057862246c401681a900020b8439286971c72446a027c1a918350136192831f007606a402682a902823542026c04d1ce20c9418f8465008a12e422d808500024cac04884b700f233fc252804e8077071402680450972116c042804b064a00ec252815100ae047425b805b19fe209c125863b2409016e02b804b1ce20c940d480010552050422184e109b21bbc0998db880af011425c8085057200ec2528e71038a21ac41781290216015c06d8909039e139c03d40578136000a01dc2b9009639c4001832508ca0714022845b010a015c435882f0136000c154870101b601c426f8ccf05e202b402d803a80af01340258325008a12e422d80850352031c15481411c5a015a063c04d0572012c738832508ca116c000932b012212dc027807980f224bc9a1404f800606a42a5804e8123000c2bc82e5009d012e738804b010a011425c804d08b6243415b404b809a011425c845b010a012a03dc38b2be501c60d480a6809709740254063805a255202dc3cd057a113a027c1a900f50136022845b010a11142328291009e013403880eb015a016c0438164809b116c0228465009e01341e683bb09fe114409c94750005013625c80850099013e25c8085088a013c0318273079a))) (q (ReplayFast.packedGroup 6 0x4412e81e10646003c02b800b0429003e00880030036001c009825d003e00aa003c01104ba006c00781e1002e001c00a8032802f078400d8215002209740018323002e00b40d180570017002c01e805e805b000c00a804f006a0004007800512ae12cc0164017800200940018017025e00e400fc00504f9005e00181e1001e007c00a8052802300440fe80030036004400980150346005c00781e104a6015c10a80ed05de0a0c02c88950501004e00780448023005c00d8003001e078427e82150002015400380150346004c73c802f0d86090417786d500220a242c19181115244d2017c1e1001e48f40038215000200bc73c86cb0d2a17fc02d8289233209e444693f680b700bc0f08215000239e43658723001e45ec961918080ab108402a4059a5d2387a02bc00f03c225dc07a864901f901560f0801b042a000c0078001004a07843a78251027a014e2c6807c809f00d40078037051e3c6a00bc01703fa000c007801b002e1084022402b801e2a4c8e44017803600ac001800f03c2001c00b923c8057006c001800f03c200ac01b90fd05120a3c78d8017802e16ca015c421005500e60f0800f003e25dc09580f4806b0a241468310805b003c82f828f22e500ae0f0800f0006007c00d807d042a000473c86c50cfa00ac2ed90908057078400780030b661d3a00dce7b00350086013804e8037084403b81e100360c7c010401b80ee08440f0801b00430c6c0099125019216ea00dc42100061d14007c021001e078400d802b005a006e00d825d03c20c8c19282b3007a1afa00dc01b004316846fa800e8037006c010802d842201dc807801303fa47fc11b85bb2249006e21080210422094c12082c903c23c1c03b8035014e009400d86cb0d2a00b40f08f0700ee029c00d86c324b616347c89555226500d616f827e805b02cc7c796d1226100ae22180668043000c00783350886078401582ad1ffa04ac8e4401d804a00740168ace803b009401682fd15e1003e0108241001e0074108803500ee078405c8eef180640b4523403580a64a5c00e8211001e015473d807703c200d400a922700720e4202ac01d0422003c19f80f680a70b2400ec02104ba003c0f08215000207fc00e9297002a49248f985fb23aa0d1c44a91ba807319249068f770b76449a010c2bf004100ce1298039064d008600782532596078410a8001004a00e4090401d800603cc008c1e1217d003e00e80d3001e00540d18211006616e4a12929709d60b7c010902902b20044add816d1c0e0e541d340338592003a010c17d001f007400a8379004216cc00e81e1042a081c00a8159001e00cc94f8c188067007400a81e1042a00040108033252e487446a8af48067078414182148043007400a81e1042a17ec92482c705050076019831f2b5a008400e4033825e0086010952f03c201543438021120e000c0198053004e015c01240538042241c07f800300ae00ce0f081f305010076152837900390086010837900420184019402180420c7c02786870067008418f8f7703c200cc9068211224e094c1208954804306a402d802103c201840298059067e1efc156802b000208dc0e98fc480c3009c343405ba3be000a010c1e100060ab4010802b236219247fe405980a639fa02bc58d235e421480b815d1ee9014e0f3864916d9012e0e4804c808b07841168ed680830f34927403b800200ec10a81530076021c1678303009222f4129824100021ff46018eef27461634806403b8076009c0a1403f84ba0012014c25d005100ee05a85db010e012405f85b3207500e600282528033006457540318a3629642d69237130100b620583cd00332ca49488ad4800b001401f8742800b0b3c0028025004e4a7c05d81bd283600640ef806f00ea00e405b4019859e00140128027025e03b4016803100a600640754031859e0094013812f01c602ec0de849900620bb4062815f0d661dac09d4031804a0b3c013812f01da4a7c0de8031039603c401cc44b01820af40014031804e0062016c2cf000a0094013812f01da506c0d580810033021c4014005859e506c0028019008a00b455682c51a2e2cac0438027025e03b4401402d808a0b3c024802d004e156409780ed006216a481d40318ab2009c0248948805b01140528b29037a0b3c5868003007a2b5415e805701d22c4200cc005037a506c00c802d00620f3428c844b079d00c61e681bd059e00c44c0803905ee000c00a8089014900e64c083cf02de020c052940307f900c6167929f0182104c001402d837a0b3c02480270ab204bc076922d079a108a00cc1bd059e0714024804b004e04bc94f92dd00320f34136844b077500661e681b1065623147138b54800b00a4a0d802d000a012c1678027025e4a7c0768019079a06c44874019879a0eea002c029283600b40028019079a140a00cc005059e01240138559025e03b41e689490a1900161678049005200140138559031a086405d84870976027c0d29162800b00e40de82cf0076029400c9317000a121c08b4005961a181c331856f00b206dc0188041151e001202cc6630ade0f743b48a8f079a01062fb8518807700e4331856f037a0b3c0d98499027200ec09780e302b61ac41e6825f0bee2a3a01dc4450c4900e616781c5021a4d3494f80a101c6111401d80a50d0618c40d9812c805b) (q (ReplayFast.packedGroup 4 0xc0c00581a300120042005c0030002072418180150042118408380a501d22bd2000c04900120074026800b017604bc000800f841a333c03581fd001e007c009802700fe2542000c0090016000c10a80010506044456c801a803b0bac024802b0016007410680151ce2008a00ec21505061184232816f004200942228619014a00c4020801c8057008415a4027a3a607547ff401fa24644740688fc6800b09040024007800e440200dc0072185006600390ca802f001c87c4013a00e473406891f08023001c0fe825721ba03447d7400f9fda07f48d280d1232d002e00585eb0016003c1298003060609041068009004e0054738804715b202cc88d803700c64722007c1430017000c0048215061e001c129800103fe00940048ad914850026167800b0012012a005c30305aa001c2d9821321bd00261678213001200547838027001600241b6800f0022515c15f401188ca03340e4844500e5002e108800a8013003c0a48008801f0b3c008400b9db2002c00740118022009c22282b908c2119405482c9004a029400c83cd006100461678379000e084c181831280173b640058011000e3ef47998edb2141003e0038fbf1e6a003c85140118b1a0a12007cedb21c5002e0038f2b213e43845188fb0800f001c0fe80030036001c00980150346) (ReplayFast.packedGroup 3 0x1a90012002c07f800100064af40034003800e00040028085000600540064007808600140d48559000e027400c40078002001405a800700060af401e84be800f001c005c03f0001001e000800700164af2003c04301fe001405a8559001e02740d480070031003e0028559001606a402e8016801700040028003002a0214005800d801a05a40bf8070801703fc0008005007602141e68a80800b000400292bd0006001400a81c9001a029405980e900a1001e2f18006800b00040148025000a0482000c00103920c0c00581a3001204bc00780010392)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35634 : (runProg 6 (evenMask 217) (s35634,get4 s35634 0) p35634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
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
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h36 h40 h58 h68 h70 h76 h84 h86 h88 h90 h102 h104 h106 h116 h126
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35634 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4046 u126 126),(R (R Z6983 u30 30) u70 70),(R u1 Z3 1)⟩,⟨(R u84 Z949 84),Z4879,(R Z7740 u58 58),(R u84 Z949 84)⟩,⟨Z2140,(R Z5609 u36 36),Z2140,Z2140⟩,⟨Z3124,(R Z6230 u58 58),Z3124,Z3124⟩⟩,⟨⟨(R Z244 u70 70),(R Z4408 u90 90),Z7133,(R Z244 u70 70)⟩,⟨(R Z1283 u90 90),(R Z5153 u36 36),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2344,(R Z5751 u126 126),Z2344,Z2344⟩,⟨Z3322,(R Z6516 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z525 15),Z4634,(R Z7290 u116 116),(R u15 Z525 15)⟩,⟨(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z5381 u36 36) u86 86) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126)⟩,⟨(R u49 Z2548 49),Z5857,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3591,(R (R Z6708 u58 58) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4792 u86 86) u106 106),(R Z7586 u30 30),(R u15 Z730 15)⟩,⟨Z1891,(R Z5510 u90 90),Z1891,Z1891⟩,⟨(R u127 Z2852 127),(R Z6063 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3799,(R (R Z6873 u58 58) u68 68),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4176,(R (R Z7013 u70 70) u116 116),(R u65 Z29 65)⟩,⟨Z1063,Z4895,(R Z7836 u58 58),Z1063⟩,⟨Z2203,Z5643,Z2203,Z2203⟩,⟨(R (R Z3203 u30 30) u58 58),Z6298,(R (R Z3203 u30 30) u58 58),(R (R Z3203 u30 30) u58 58)⟩⟩,⟨⟨(R u79 Z331 79),Z4484,(R Z7185 u116 116),(R u79 Z331 79)⟩,⟨Z1363,Z5183,Z1363,Z1363⟩,⟨(R u102 Z2383 102),(R Z5775 u36 36),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3380,(R Z6560 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z603 76),(R Z4665 u106 106),(R (R Z7350 u30 30) u116 116),(R u76 Z603 76)⟩,⟨Z1645,(R Z5409 u86 86),Z1645,Z1645⟩,⟨(R u113 Z2635 113),Z5918,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3637,(R (R Z6747 u58 58) u68 68),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z750 79),(R Z4812 u126 126),(R Z7639 u30 30),(R u79 Z750 79)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),(R Z5536 u90 90),(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,⟨(R u113 Z2947 113),(R Z6095 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3861,(R (R Z6898 u70 70) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4298 u86 86),(R Z7042 u30 30),(R u65 Z70 65)⟩,⟨Z1129,(R Z5084 u86 86),Z1129,Z1129⟩,⟨Z2240,Z5703,Z2240,Z2240⟩,⟨(R u127 Z3254 127),Z6404,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),(R Z4526 u106 106),(R Z7226 u58 58),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨Z1407,(R (R Z5329 u86 86) u90 90),Z1407,Z1407⟩,⟨(R Z2501 u104 104),(R Z5819 u106 106),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3465,Z6607,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z645 79),Z4709,(R Z7431 u116 116),(R u79 Z645 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5442 u126 126),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2732 113),(R (R Z5986 u30 30) u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3697,(R Z6781 u68 68),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z788 79),Z4832,Z7680,(R u79 Z788 79)⟩,⟨(R Z2027 u104 104),(R Z5561 u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3024 63),(R Z6158 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3884,(R (R Z6916 u58 58) u70 70),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4352,(R Z7104 u116 116),(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5113 u90 90),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u76 Z2286 76),(R Z5734 u106 106),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 Z3271 63),(R Z6448 u58 58),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z455,(R (R Z4564 u36 36) u106 106),(R Z7254 u116 116),Z455⟩,⟨Z1479,(R Z5359 u86 86),Z1479,Z1479⟩,⟨(R u113 Z2528 113),(R Z5840 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3536,(R Z6669 u58 58),Z3536,Z3536⟩⟩,⟨⟨(R Z697 u30 30),(R Z4758 u36 36),Z7479,(R Z697 u30 30)⟩,⟨Z1808,(R (R Z5472 u36 36) u126 126),Z1808,Z1808⟩,⟨(R Z2777 u38 38),(R (R Z6026 u58 58) u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3737,(R Z6827 u68 68),Z3737,Z3737⟩⟩,⟨⟨Z864,Z4854,(R Z7708 u30 30),Z864⟩,⟨Z2096,(R Z5577 u90 90),Z2096,Z2096⟩,⟨Z3088,Z6196,Z3088,Z3088⟩,⟨(R Z4010 u36 36),(R (R Z6943 u70 70) u116 116),(R Z4010 u36 36),(R Z4010 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4132,(R (R Z6988 u30 30) u70 70),(R u1 Z8 1)⟩,⟨Z963,(R Z4883 u106 106),(R Z7765 u58 58),Z963⟩,⟨Z2147,(R Z5614 u36 36),Z2147,Z2147⟩,⟨(R u63 Z3140 63),Z6248,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z264,(R (R Z4420 u90 90) u126 126),Z7143,Z264⟩,⟨Z1290,(R Z5165 u106 106),Z1290,Z1290⟩,⟨Z2349,(R Z5763 u36 36),Z2349,Z2349⟩,⟨Z3327,(R Z6527 u30 30),Z3327,Z3327⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4638,(R Z7296 u30 30),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5395 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2574 113),Z5863,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3596,(R (R Z6714 u68 68) u70 70),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z735 15),(R Z4796 u86 86),(R Z7604 u58 58),(R u15 Z735 15)⟩,⟨(R Z1896 u38 38),(R Z5518 u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u40 Z2862 40),(R Z6068 u70 70),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3813,(R (R Z6877 u58 58) u68 68),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z35,(R Z4188 u126 126),(R Z7027 u70 70),Z35⟩,⟨(R Z1071 u86 86),(R Z4900 u126 126),(R Z7845 u58 58),(R Z1071 u86 86)⟩,⟨Z2212,(R Z5652 u126 126),Z2212,Z2212⟩,⟨(R u63 Z3237 63),Z6310,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4496,Z7190,(R u79 Z341 79)⟩,⟨Z1381,Z5187,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5779 u36 36),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3417,(R Z6566 u58 58),Z3417,Z3417⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4676,Z7368,(R u76 (R Z612 u68 68) 76)⟩,⟨(R u88 Z1652 88),(R Z5413 u86 86),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R Z2668 u36 36),(R Z5958 u68 68),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3644,(R (R Z6753 u30 30) u68 68),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4816 u36 36) u90 90),Z7647,(R u79 Z754 79)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),(R Z5540 u90 90),(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,⟨(R u113 Z2956 113),(R (R Z6100 u58 58) u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3868,(R Z6902 u70 70),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4310 u86 86) u126 126),Z7051,(R u1 Z89 1)⟩,⟨(R u88 Z1156 88),Z5090,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2245,(R (R Z5710 u36 36) u106 106),Z2245,Z2245⟩,⟨(R u127 Z3258 127),Z6412,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4536,(R Z7235 u116 116),(R u1 Z415 1)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5337 u86 86) u90 90),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2505 u104 104),Z5824,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3493,Z6616,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z656 79),Z4716,(R Z7439 u30 30),(R u79 Z656 79)⟩,⟨(R u102 Z1750 102),Z5450,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2743 113),(R Z5994 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3708,(R (R Z6792 u58 58) u68 68),Z3708,Z3708⟩⟩,⟨⟨(R u79 Z792 79),(R Z4837 u126 126),(R (R Z7686 u58 58) u116 116),(R u79 Z792 79)⟩,⟨(R u40 Z2039 40),(R (R Z5565 u90 90) u126 126),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3049 127),(R Z6166 u58 58),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3978,(R Z6926 u70 70),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z4364,Z7108,(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5128 u36 36),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2295,Z5738,Z2295,Z2295⟩,⟨(R u127 Z3295 127),Z6456,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z478,(R Z4576 u36 36),(R Z7262 u116 116),Z478⟩,⟨Z1490,(R (R Z5366 u86 86) u106 106),Z1490,Z1490⟩,⟨(R u113 Z2533 113),(R Z5844 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3542,Z6683,Z3542,Z3542⟩⟩,⟨⟨Z710,Z4763,(R Z7485 u58 58),Z710⟩,⟨Z1815,(R Z5491 u106 106),Z1815,Z1815⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z6034 u70 70),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3758,(R (R Z6833 u30 30) u68 68),Z3758,Z3758⟩⟩,⟨⟨(R Z886 u20 20),(R Z4858 u126 126),(R Z7719 u30 30),(R Z886 u20 20)⟩,⟨Z2108,(R Z5581 u90 90),Z2108,Z2108⟩,⟨(R Z3094 u58 58),Z6202,(R Z3094 u58 58),(R Z3094 u58 58)⟩,⟨(R Z4023 u106 106),(R Z6969 u70 70),(R Z4023 u106 106),(R Z4023 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4148,(R Z6996 u70 70),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4887 u106 106),Z7774,(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2157 u58 58),(R Z5631 u126 126),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u127 Z3165 127),Z6264,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4432 u36 36),(R Z7166 u58 58),(R Z272 u38 38)⟩,⟨(R Z1309 u30 30),(R Z5173 u106 106),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2355,(R (R Z5767 u36 36) u126 126),Z2355,Z2355⟩,⟨Z3353,Z6536,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z550 79),(R Z4648 u126 126),(R Z7321 u30 30),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5399 u86 86) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,(R Z5868 u126 126),Z2594,Z2594⟩,⟨Z3616,(R (R Z6721 u68 68) u70 70),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z742 79),Z4801,(R Z7630 u116 116),(R u79 Z742 79)⟩,⟨(R u102 Z1906 102),(R (R Z5525 u90 90) u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u88 Z2889 88),(R Z6080 u70 70),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3826,(R (R Z6883 u58 58) u68 68),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4266 u86 86),(R (R Z7031 u70 70) u116 116),(R u1 Z39 1)⟩,⟨Z1082,(R (R Z5074 u86 86) u90 90),(R (R Z7850 u58 58) u116 116),Z1082⟩,⟨Z2223,(R Z5669 u36 36),Z2223,Z2223⟩,⟨(R u63 Z3242 63),Z6334,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z349,Z4506,Z7197,Z349⟩,⟨Z1389,(R Z5191 u126 126),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5783 u36 36),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3451,Z6584,Z3451,Z3451⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),(R Z4692 u126 126),(R (R Z7396 u58 58) u116 116),(R u76 (R Z616 u68 68) 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5417 u86 86) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z5964 u68 68),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3661,(R Z6759 u68 68),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z761 15),(R Z4821 u90 90),(R Z7651 u58 58),(R u15 Z761 15)⟩,⟨(R u40 Z1983 40),(R (R Z5545 u36 36) u90 90),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R (R Z3013 u90 90) u126 126),Z6112,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,⟨Z3876,(R Z6907 u70 70),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4322,(R Z7067 u58 58),(R u1 Z102 1)⟩,⟨(R u88 Z1162 88),Z5099,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5714 u36 36),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u127 Z3263 127),Z6434,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4544,(R Z7239 u30 30),(R u65 Z437 65)⟩,⟨(R u84 Z1438 84),(R (R Z5342 u36 36) u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2515 49),Z5832,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3505,Z6623,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z660 79),(R Z4726 u126 126),(R (R Z7443 u30 30) u58 58),(R u79 Z660 79)⟩,⟨(R Z1788 u36 36),(R Z5457 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2753,(R Z6008 u68 68),Z2753,Z2753⟩,⟨Z3716,(R Z6813 u68 68),Z3716,Z3716⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4845,(R (R Z7694 u30 30) u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R Z5569 u90 90) u106 106),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u127 Z3057 127),Z6174,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z3993 u90 90),(R (R Z6931 u58 58) u70 70),(R Z3993 u90 90),(R Z3993 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4380 u90 90),(R Z7117 u58 58),(R u1 Z207 1)⟩,⟨Z1236,(R Z5141 u106 106),Z1236,Z1236⟩,⟨Z2318,(R Z5742 u126 126),Z2318,Z2318⟩,⟨(R u127 Z3299 127),(R Z6484 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4588 u36 36) u126 126),Z7270,(R Z483 u12 12)⟩,⟨Z1496,(R (R Z5372 u86 86) u126 126),Z1496,Z1496⟩,⟨(R u113 Z2537 113),(R Z5848 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3566,(R Z6690 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R Z719 u70 70),(R Z4767 u126 126),(R Z7567 u30 30),(R Z719 u70 70)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5496,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u63 Z2826 63),(R Z6042 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3763,(R (R Z6837 u30 30) u68 68),Z3763,Z3763⟩⟩,⟨⟨(R u84 Z906 84),(R Z4863 u36 36),(R Z7725 u30 30),(R u84 Z906 84)⟩,⟨Z2128,(R (R Z5585 u90 90) u126 126),Z2128,Z2128⟩,⟨Z3109,Z6216,Z3109,Z3109⟩,⟨Z4030,(R Z6973 u70 70),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4164 u106 106),(R (R Z7000 u58 58) u70 70),(R u65 Z24 65)⟩,⟨Z1025,Z4891,(R Z7794 u116 116),Z1025⟩,⟨Z2189,(R (R Z5637 u106 106) u126 126),Z2189,Z2189⟩,⟨(R (R Z3199 u30 30) u58 58),(R Z6284 u116 116),(R (R Z3199 u30 30) u58 58),(R (R Z3199 u30 30) u58 58)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4466 u126 126),(R Z7172 u58 58),(R u15 Z308 15)⟩,⟨Z1343,(R (R Z5177 u106 106) u126 126),Z1343,Z1343⟩,⟨Z2364,(R (R Z5771 u36 36) u106 106),Z2364,Z2364⟩,⟨Z3372,Z6552,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z557 79),(R Z4658 u106 106),Z7341,(R u79 Z557 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5404 u86 86),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2610 49),(R Z5872 u126 126),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3620,(R Z6731 u68 68),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z746 79),Z4807,(R Z7634 u30 30),(R u79 Z746 79)⟩,⟨(R u102 Z1956 102),(R (R Z5531 u90 90) u126 126),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2932 49),(R (R Z6090 u70 70) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3830,(R Z6889 u70 70),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4286 u86 86) u106 106),(R (R (R Z7035 u58 58) u70 70) u116 116),(R u1 Z43 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5080 u86 86),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2235,(R Z5690 u106 106),Z2235,Z2235⟩,⟨(R u127 Z3250 127),Z6342,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4514 u36 36),(R Z7201 u58 58),(R u40 Z366 40)⟩,⟨Z1394,(R Z5323 u86 86),Z1394,Z1394⟩,⟨Z2454,(R (R Z5787 u36 36) u126 126),Z2454,Z2454⟩,⟨Z3458,Z6596,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z621 15),Z4700,(R Z7422 u58 58),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5428 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),(R Z5978 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3670,(R Z6767 u68 68),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4825 u90 90) u126 126),Z7662,(R u15 Z768 15)⟩,⟨Z2019,(R (R Z5549 u36 36) u90 90),Z2019,Z2019⟩,⟨(R (R (R Z3017 u90 90) u106 106) u126 126),Z6136,(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R Z3017 u90 90) u106 106) u126 126)⟩,⟨Z3880,(R Z6912 u70 70),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4342 u106 106),Z7080,(R u65 Z128 65)⟩,⟨Z1174,(R (R Z5108 u90 90) u106 106),Z1174,Z1174⟩,⟨Z2276,Z5728,Z2276,Z2276⟩,⟨(R u63 Z3267 63),(R Z6440 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4552 u126 126),(R Z7244 u30 30),(R u65 Z447 65)⟩,⟨(R Z1469 u30 30),(R Z5350 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2524 49),(R Z5836 u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3527,Z6660,Z3527,Z3527⟩⟩,⟨⟨Z693,Z4753,Z7457,Z693⟩,⟨Z1798,(R Z5468 u36 36),Z1798,Z1798⟩,⟨Z2768,(R (R Z6018 u68 68) u116 116),Z2768,Z2768⟩,⟨Z3726,(R Z6819 u68 68),Z3726,Z3726⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4849 u36 36),(R Z7701 u30 30),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2084,(R Z5573 u90 90),Z2084,Z2084⟩,⟨Z3068,(R Z6189 u30 30),Z3068,Z3068⟩,⟨Z4002,(R Z6936 u70 70),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4396 u90 90) u106 106),(R Z7123 u30 30),(R u65 Z232 65)⟩,⟨Z1273,(R Z5149 u36 36),Z1273,Z1273⟩,⟨Z2329,Z5747,Z2329,Z2329⟩,⟨Z3318,(R Z6496 u30 30),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z496 76),Z4628,Z7285,(R u76 Z496 76)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5377 u36 36) u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2542 49),(R (R Z5852 u106 106) u126 126),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3578,(R Z6700 u58 58),Z3578,Z3578⟩⟩,⟨⟨(R Z723 u70 70),(R Z4787 u86 86),(R Z7577 u58 58),(R Z723 u70 70)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5505 u126 126),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2841 127),(R Z6056 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3773,(R Z6854 u68 68),Z3773,Z3773⟩⟩,⟨⟨Z935,(R (R Z4867 u36 36) u126 126),(R (R Z7729 u30 30) u58 58),Z935⟩,⟨(R Z2134 u106 106),(R Z5601 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3119 u116 116),(R Z6223 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,⟨Z4035,(R (R Z6979 u70 70) u116 116),Z4035,Z4035⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4126 u86 86),(R (R Z6984 u30 30) u70 70),(R u1 Z4 1)⟩,⟨(R u84 Z950 84),Z4880,(R Z7747 u58 58),(R u84 Z950 84)⟩,⟨Z2141,(R (R Z5610 u36 36) u106 106),Z2141,Z2141⟩,⟨(R u63 Z3125 63),(R Z6232 u58 58),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z255,(R Z4410 u90 90),(R Z7134 u116 116),Z255⟩,⟨(R Z1285 u90 90),(R Z5154 u36 36),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2345,(R Z5752 u126 126),Z2345,Z2345⟩,⟨Z3324,(R (R Z6522 u30 30) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z530 15),Z4635,(R (R Z7291 u58 58) u116 116),(R u15 Z530 15)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R Z5390 u86 86) u106 106),(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R (R Z1552 u86 86) u90 90) u126 126)⟩,⟨(R u49 Z2551 49),Z5858,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3593,(R Z6710 u58 58),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z731 15),(R Z4793 u86 86),(R (R Z7587 u30 30) u58 58),(R u15 Z731 15)⟩,⟨(R Z1892 u38 38),(R (R Z5511 u36 36) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2855,(R Z6064 u70 70),Z2855,Z2855⟩,⟨Z3800,(R Z6874 u68 68),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4178,(R (R Z7015 u58 58) u70 70),(R u65 Z31 65)⟩,⟨Z1064,(R Z4897 u126 126),(R Z7839 u58 58),Z1064⟩,⟨Z2204,Z5648,Z2204,Z2204⟩,⟨(R u63 Z3232 63),Z6304,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4486 u106 106),Z7186,(R u79 Z334 79)⟩,⟨Z1364,Z5184,Z1364,Z1364⟩,⟨(R u102 Z2389 102),(R Z5776 u36 36),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3397,Z6563,Z3397,Z3397⟩⟩,⟨⟨(R u76 Z604 76),(R Z4668 u106 106),(R Z7351 u30 30),(R u76 Z604 76)⟩,⟨(R u88 Z1646 88),(R Z5410 u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2636 113),(R Z5942 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3639,(R Z6748 u68 68),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z751 79),(R Z4813 u90 90),(R (R Z7640 u30 30) u116 116),(R u79 Z751 79)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R Z5537 u90 90),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨(R u113 Z2952 113),(R Z6096 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3863,(R Z6899 u70 70),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4302 u86 86),Z7043,(R u65 Z71 65)⟩,⟨(R Z1153 u24 24),(R Z5085 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,(R Z5704 u126 126),Z2241,Z2241⟩,⟨(R u127 Z3255 127),(R Z6406 u30 30),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z406,(R Z4528 u106 106),(R Z7227 u30 30),Z406⟩,⟨(R (R Z1419 u12 12) u20 20),(R (R (R Z5330 u36 36) u86 86) u90 90),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R Z2502 u104 104),(R Z5820 u106 106),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3488,Z6608,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z646 79),Z4710,Z7432,(R u79 Z646 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5443,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2733 113),(R (R Z5988 u30 30) u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3701,(R (R Z6782 u30 30) u68 68),Z3701,Z3701⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4834,(R Z7681 u58 58),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z2028 u104 104),(R Z5562 u90 90),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3025 63),(R Z6160 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3885,(R Z6917 u70 70),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4354,Z7105,(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 Z1217 88),(R Z5117 u36 36),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u76 Z2287 76),(R Z5735 u106 106),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3272 63),(R Z6450 u30 30),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z459,(R Z4568 u36 36),Z7255,Z459⟩,⟨Z1480,(R Z5360 u86 86),Z1480,Z1480⟩,⟨(R u113 Z2529 113),(R Z5841 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3538,(R Z6672 u58 58),Z3538,Z3538⟩⟩,⟨⟨Z703,Z4760,Z7481,Z703⟩,⟨Z1812,(R Z5481 u106 106),Z1812,Z1812⟩,⟨(R Z2779 u38 38),(R (R Z6027 u58 58) u68 68),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3739,(R (R Z6828 u58 58) u68 68),Z3739,Z3739⟩⟩,⟨⟨Z881,Z4855,(R (R Z7709 u30 30) u116 116),Z881⟩,⟨Z2102,(R Z5578 u90 90),Z2102,Z2102⟩,⟨Z3091,Z6197,Z3091,Z3091⟩,⟨(R Z4012 u36 36),(R (R Z6945 u58 58) u70 70),(R Z4012 u36 36),(R Z4012 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4134 u90 90),(R (R (R Z6989 u30 30) u70 70) u116 116),(R u1 Z9 1)⟩,⟨Z969,(R Z4884 u106 106),(R Z7766 u116 116),Z969⟩,⟨Z2149,(R Z5615 u36 36),Z2149,Z2149⟩,⟨(R u127 Z3162 127),(R Z6252 u30 30),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4422,(R Z7144 u58 58),(R Z269 u38 38)⟩,⟨Z1291,Z5168,Z1291,Z1291⟩,⟨Z2351,(R Z5764 u36 36),Z2351,Z2351⟩,⟨Z3328,(R Z6528 u30 30),Z3328,Z3328⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4640,(R Z7304 u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5396 u86 86) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),Z5864,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3613,(R (R Z6716 u68 68) u70 70),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z737 15),(R Z4797 u86 86),(R Z7611 u58 58),(R u15 Z737 15)⟩,⟨(R u102 Z1899 102),(R (R Z5520 u90 90) u126 126),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u40 Z2865 40),(R Z6070 u70 70),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3816,(R (R Z6880 u58 58) u68 68),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4254 u86 86),(R (R Z7028 u70 70) u116 116),(R u1 Z36 1)⟩,⟨(R Z1072 u86 86),Z4901,(R (R Z7847 u58 58) u116 116),(R Z1072 u86 86)⟩,⟨Z2214,Z5659,Z2214,Z2214⟩,⟨(R u63 Z3238 63),Z6312,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4498,(R Z7191 u30 30),(R u79 Z343 79)⟩,⟨Z1382,Z5188,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5780 u36 36),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3418,(R Z6568 u58 58),Z3418,Z3418⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4680,(R Z7387 u58 58),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1655,(R (R Z5414 u86 86) u126 126),Z1655,Z1655⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z5959 u68 68),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3645,(R Z6754 u68 68),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z755 79),(R Z4818 u90 90),Z7648,(R u79 Z755 79)⟩,⟨Z1977,(R (R Z5541 u90 90) u126 126),Z1977,Z1977⟩,⟨(R u113 Z2958 113),Z6102,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3873,(R Z6904 u70 70),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4314 u90 90),(R Z7052 u58 58),(R u1 Z90 1)⟩,⟨(R u88 Z1158 88),(R Z5092 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2248,(R Z5711 u36 36),Z2248,Z2248⟩,⟨(R u127 Z3259 127),Z6416,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4538,Z7236,(R u1 Z421 1)⟩,⟨(R u84 Z1429 84),(R (R Z5338 u86 86) u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2509 49),Z5825,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3495,(R Z6618 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z657 79),(R Z4718 u126 126),(R Z7440 u30 30),(R u79 Z657 79)⟩,⟨(R u102 Z1751 102),Z5451,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2744 113),(R Z5996 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3710,(R (R Z6807 u30 30) u68 68),Z3710,Z3710⟩⟩,⟨⟨(R u79 Z793 79),Z4838,(R Z7687 u58 58),(R u79 Z793 79)⟩,⟨(R u40 Z2040 40),(R (R Z5566 u90 90) u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3050 127),(R Z6168 u58 58),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R Z3986 u86 86),(R Z6927 u70 70),(R Z3986 u86 86),(R Z3986 u86 86)⟩⟩⟩,⟨⟨⟨Z194,(R Z4366 u126 126),Z7109,Z194⟩,⟨(R u88 Z1228 88),Z5135,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2300,Z5739,Z2300,Z2300⟩,⟨(R u127 Z3296 127),Z6460,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4578 u36 36),Z7263,(R Z480 u12 12)⟩,⟨Z1491,(R Z5369 u86 86),Z1491,Z1491⟩,⟨(R u113 Z2534 113),(R Z5845 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3543,Z6684,Z3543,Z3543⟩⟩,⟨⟨Z713,Z4764,(R Z7486 u116 116),Z713⟩,⟨Z1817,(R Z5492 u106 106),Z1817,Z1817⟩,⟨Z2806,(R Z6035 u70 70),Z2806,Z2806⟩,⟨Z3759,(R (R Z6834 u30 30) u68 68),Z3759,Z3759⟩⟩,⟨⟨(R Z887 u20 20),(R Z4860 u36 36),(R (R Z7720 u30 30) u116 116),(R Z887 u20 20)⟩,⟨Z2109,(R Z5582 u90 90),Z2109,Z2109⟩,⟨(R Z3095 u58 58),Z6203,(R Z3095 u58 58),(R Z3095 u58 58)⟩,⟨(R Z4024 u106 106),(R (R Z6970 u58 58) u70 70),(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4152 u36 36),(R Z6997 u70 70),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z4888 u106 106) u126 126),(R Z7775 u58 58),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R Z2159 u58 58),(R Z5634 u106 106),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u127 Z3166 127),Z6272,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4444 u106 106),(R Z7169 u58 58),(R Z273 u38 38)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5174 u106 106),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2358,(R (R Z5768 u36 36) u106 106),Z2358,Z2358⟩,⟨Z3355,Z6539,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z551 79),(R Z4652 u106 106),(R Z7331 u58 58),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5400 u86 86) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2596 49),Z5869,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3617,(R (R (R Z6728 u68 68) u70 70) u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z743 79),Z4802,(R (R Z7631 u58 58) u116 116),(R u79 Z743 79)⟩,⟨Z1911,(R Z5528 u90 90),Z1911,Z1911⟩,⟨(R u88 Z2900 88),(R Z6084 u70 70),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3827,(R Z6884 u70 70),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4270 u86 86),(R Z7032 u70 70),(R u1 Z40 1)⟩,⟨Z1083,(R Z5075 u86 86),(R (R Z7852 u58 58) u116 116),Z1083⟩,⟨Z2224,(R Z5670 u36 36),Z2224,Z2224⟩,⟨(R u63 Z3247 63),Z6336,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z353,Z4508,Z7198,Z353⟩,⟨Z1390,(R Z5192 u126 126),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5784 u36 36),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3452,Z6588,Z3452,Z3452⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),Z4694,(R Z7397 u58 58),(R u76 (R Z617 u68 68) 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5421 u36 36) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,(R Z5968 u68 68),Z2700,Z2700⟩,⟨Z3663,(R (R Z6761 u68 68) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z762 15),(R Z4822 u90 90),Z7655,(R u15 Z762 15)⟩,⟨Z1989,(R (R Z5546 u36 36) u90 90),Z1989,Z1989⟩,⟨(R (R (R Z3014 u90 90) u106 106) u126 126),(R Z6126 u30 30),(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R Z3014 u90 90) u106 106) u126 126)⟩,⟨Z3877,(R Z6908 u70 70),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4326,Z7070,(R u1 Z104 1)⟩,⟨Z1167,(R Z5104 u90 90),Z1167,Z1167⟩,⟨Z2273,(R Z5715 u36 36),Z2273,Z2273⟩,⟨Z3264,Z6436,Z3264,Z3264⟩⟩,⟨⟨(R u65 Z440 65),Z4546,(R Z7240 u30 30),(R u65 Z440 65)⟩,⟨(R u76 Z1439 76),(R (R Z5345 u86 86) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2516 49),Z5833,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3506,Z6624,Z3506,Z3506⟩⟩,⟨⟨Z671,(R Z4730 u126 126),(R Z7450 u116 116),Z671⟩,⟨(R Z1789 u36 36),Z5460,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2755,(R Z6012 u68 68),Z2755,Z2755⟩,⟨Z3718,(R (R Z6815 u68 68) u116 116),Z3718,Z3718⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4846,(R Z7695 u30 30),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z5570 u90 90) u106 106),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u127 Z3061 127),Z6176,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z3994 u90 90),(R Z6933 u70 70),(R Z3994 u90 90),(R Z3994 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4381 u36 36) u90 90),(R Z7118 u30 30),(R u1 Z211 1)⟩,⟨Z1241,Z5144,Z1241,Z1241⟩,⟨Z2319,Z5743,Z2319,Z2319⟩,⟨(R u127 Z3300 127),Z6488,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z484,(R Z4621 u106 106),(R Z7271 u58 58),Z484⟩,⟨Z1497,(R (R Z5374 u36 36) u86 86),Z1497,Z1497⟩,⟨(R u113 Z2538 113),(R (R Z5849 u106 106) u126 126),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3572,(R Z6692 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z720,(R Z4784 u86 86),Z7569,Z720⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5497,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2834 127),(R Z6044 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3764,(R (R (R Z6838 u30 30) u58 58) u68 68),Z3764,Z3764⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4864 u36 36),(R (R Z7726 u30 30) u58 58),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2130 u106 106),(R (R Z5586 u90 90) u126 126),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3110,Z6218,Z3110,Z3110⟩,⟨Z4032,(R Z6974 u70 70),Z4032,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4170,(R Z7001 u70 70),(R u65 Z25 65)⟩,⟨Z1038,Z4892,(R Z7807 u58 58),Z1038⟩,⟨Z2191,Z5638,Z2191,Z2191⟩,⟨(R (R Z3200 u30 30) u58 58),Z6288,(R (R Z3200 u30 30) u58 58),(R (R Z3200 u30 30) u58 58)⟩⟩,⟨⟨(R u15 Z309 15),Z4470,Z7173,(R u15 Z309 15)⟩,⟨Z1355,Z5179,Z1355,Z1355⟩,⟨Z2367,(R (R Z5772 u36 36) u106 106),Z2367,Z2367⟩,⟨Z3373,Z6556,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z594 76),(R Z4660 u106 106),(R Z7342 u58 58),(R u76 Z594 76)⟩,⟨(R Z1629 u30 30),(R Z5405 u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2632 113),Z5890,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3632,(R Z6735 u68 68),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z747 79),Z4809,(R Z7635 u30 30),(R u79 Z747 79)⟩,⟨(R u102 Z1958 102),(R (R Z5532 u36 36) u90 90),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2940 113),(R (R Z6091 u70 70) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3854,(R (R Z6890 u30 30) u70 70),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4292 u86 86),(R (R Z7036 u58 58) u70 70),(R u1 Z44 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5081 u86 86) u106 106),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2236,Z5694,Z2236,Z2236⟩,⟨(R u127 Z3251 127),Z6344,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4516 u36 36),(R Z7216 u30 30),(R u40 Z368 40)⟩,⟨Z1395,(R Z5324 u86 86),Z1395,Z1395⟩,⟨(R u40 Z2465 40),(R (R Z5788 u36 36) u126 126),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3460,(R Z6598 u58 58),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z622 15),Z4704,(R Z7423 u30 30),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5429 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R Z5980 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3690,(R (R Z6768 u30 30) u68 68),Z3690,Z3690⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4827,(R Z7677 u58 58),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2022,(R (R (R Z5550 u36 36) u90 90) u126 126),Z2022,Z2022⟩,⟨Z3018,Z6140,Z3018,Z3018⟩,⟨Z3881,(R Z6913 u70 70),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4344 u106 106),(R Z7081 u58 58),(R u65 Z129 65)⟩,⟨Z1181,(R Z5110 u90 90),Z1181,Z1181⟩,⟨(R u76 Z2277 76),Z5729,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3268 63),Z6443,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4558 u36 36),(R (R Z7245 u30 30) u116 116),(R u65 Z449 65)⟩,⟨(R Z1470 u30 30),(R Z5352 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2525 113),(R Z5837 u126 126),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3528,(R Z6664 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R Z694 u30 30),(R Z4754 u90 90),Z7459,(R Z694 u30 30)⟩,⟨Z1799,(R Z5469 u36 36),Z1799,Z1799⟩,⟨Z2771,(R (R Z6020 u68 68) u116 116),Z2771,Z2771⟩,⟨Z3729,(R Z6821 u68 68),Z3729,Z3729⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4851,(R Z7703 u30 30),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2086,(R Z5574 u90 90),Z2086,Z2086⟩,⟨Z3071,(R Z6190 u30 30),Z3071,Z3071⟩,⟨Z4004,(R Z6937 u70 70),Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4400 u90 90),(R (R Z7125 u30 30) u116 116),(R u65 Z233 65)⟩,⟨Z1274,(R (R Z5150 u36 36) u106 106),Z1274,Z1274⟩,⟨Z2330,Z5748,Z2330,Z2330⟩,⟨Z3319,(R Z6498 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4630,(R Z7286 u58 58),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R Z5378 u36 36) u86 86),(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨(R u49 Z2544 49),Z5853,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3579,(R Z6702 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z726 15),(R Z4788 u86 86),(R Z7578 u30 30),(R u15 Z726 15)⟩,⟨Z1871,Z5506,Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R (R Z6058 u30 30) u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3774,(R (R Z6855 u58 58) u68 68),Z3774,Z3774⟩⟩,⟨⟨(R Z940 u20 20),(R Z4876 u106 106),(R (R Z7730 u30 30) u116 116),(R Z940 u20 20)⟩,⟨Z2135,Z5604,Z2135,Z2135⟩,⟨(R Z3121 u116 116),(R Z6224 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩,⟨Z4038,(R Z6980 u70 70),Z4038,Z4038⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4128 u86 86),(R (R Z6986 u30 30) u70 70),(R u1 Z5 1)⟩,⟨(R u84 Z951 84),Z4881,(R Z7758 u58 58),(R u84 Z951 84)⟩,⟨Z2143,(R Z5612 u36 36),Z2143,Z2143⟩,⟨(R u63 Z3127 63),Z6236,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z258,(R Z4416 u90 90),Z7135,Z258⟩,⟨(R Z1286 u90 90),(R Z5155 u36 36),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2347,(R (R Z5761 u36 36) u106 106),Z2347,Z2347⟩,⟨Z3325,(R (R Z6524 u30 30) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z531 15),Z4636,(R Z7292 u58 58),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5393 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2572 113),(R Z5859 u126 126),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3594,(R Z6712 u58 58),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z732 15),(R Z4794 u86 86),(R Z7596 u58 58),(R u15 Z732 15)⟩,⟨(R Z1893 u38 38),(R (R Z5514 u90 90) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2859,(R Z6065 u70 70),Z2859,Z2859⟩,⟨Z3810,(R (R Z6875 u68 68) u116 116),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4184,(R (R Z7024 u70 70) u116 116),(R u65 Z32 65)⟩,⟨Z1069,Z4898,(R (R Z7841 u58 58) u116 116),Z1069⟩,⟨Z2210,(R Z5649 u126 126),Z2210,Z2210⟩,⟨(R u63 Z3233 63),(R Z6306 u30 30),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4488 u106 106),(R Z7187 u58 58),(R u79 Z335 79)⟩,⟨Z1366,Z5185,Z1366,Z1366⟩,⟨(R (R Z2397 u106 106) u126 126),(R Z5777 u36 36),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3412,Z6564,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4670 u106 106) u126 126),(R (R Z7352 u30 30) u58 58),(R u76 Z607 76)⟩,⟨(R u88 Z1647 88),(R (R Z5411 u86 86) u126 126),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2645 u116 116),(R (R Z5954 u68 68) u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3641,(R Z6749 u68 68),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z752 79),(R Z4814 u90 90),(R Z7641 u30 30),(R u79 Z752 79)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),(R Z5538 u90 90),(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z6098 u58 58) u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3864,(R (R Z6900 u58 58) u70 70),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R Z4306 u86 86),Z7044,(R (R Z87 u68 68) u70 70)⟩,⟨(R Z1154 u24 24),(R Z5086 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2242,(R Z5706 u126 126),Z2242,Z2242⟩,⟨(R u127 Z3256 127),(R Z6408 u30 30),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4532,Z7233,(R u1 Z408 1)⟩,⟨(R u76 Z1426 76),(R (R (R Z5333 u86 86) u90 90) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2503,(R Z5821 u106 106),Z2503,Z2503⟩,⟨Z3489,Z6612,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z647 79),Z4711,(R Z7433 u58 58),(R u79 Z647 79)⟩,⟨(R Z1736 u36 36),(R Z5444 u36 36),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2738 113),(R Z5990 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3703,(R (R Z6790 u68 68) u116 116),Z3703,Z3703⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4835,(R Z7684 u58 58),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2029,(R Z5563 u90 90),Z2029,Z2029⟩,⟨(R u63 Z3037 63),Z6163,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3886,(R Z6920 u70 70),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4356,(R Z7106 u58 58),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5120 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u76 Z2288 76),(R Z5736 u106 106),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u63 Z3273 63),(R Z6452 u30 30),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z469,(R Z4572 u36 36),(R Z7256 u58 58),Z469⟩,⟨Z1481,(R (R Z5363 u36 36) u86 86),Z1481,Z1481⟩,⟨(R u113 Z2530 113),(R (R Z5842 u106 106) u126 126),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3539,Z6676,Z3539,Z3539⟩⟩,⟨⟨Z704,(R Z4761 u106 106),(R Z7483 u116 116),Z704⟩,⟨Z1813,(R Z5488 u106 106),Z1813,Z1813⟩,⟨(R u102 Z2782 102),(R (R Z6028 u58 58) u68 68),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3741,(R (R Z6829 u30 30) u68 68),Z3741,Z3741⟩⟩,⟨⟨Z882,Z4856,(R Z7710 u30 30),Z882⟩,⟨Z2105,(R Z5579 u90 90),Z2105,Z2105⟩,⟨(R Z3092 u58 58),Z6198,(R Z3092 u58 58),(R Z3092 u58 58)⟩,⟨Z4018,(R (R Z6960 u30 30) u70 70),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4142,(R (R Z6990 u30 30) u70 70),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4885 u106 106),(R (R Z7767 u58 58) u116 116),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2151,(R Z5625 u106 106),Z2151,Z2151⟩,⟨(R u127 Z3163 127),Z6256,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4426,(R Z7151 u58 58),(R Z270 u38 38)⟩,⟨Z1296,Z5169,Z1296,Z1296⟩,⟨Z2352,(R Z5765 u36 36),Z2352,Z2352⟩,⟨Z3351,(R (R Z6532 u30 30) u58 58),Z3351,Z3351⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4644,Z7305,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5397 u86 86) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2576 113),(R Z5865 u126 126),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3614,(R (R Z6719 u68 68) u70 70),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4798 u86 86) u126 126),(R Z7626 u58 58),(R u15 Z738 15)⟩,⟨(R u102 Z1900 102),(R Z5521 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u40 Z2871 40),(R Z6072 u70 70),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3817,(R (R Z6881 u68 68) u116 116),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4258 u86 86) u90 90),(R Z7029 u70 70),(R u1 Z37 1)⟩,⟨(R Z1074 u86 86),(R Z4902 u126 126),(R Z7848 u58 58),(R Z1074 u86 86)⟩,⟨Z2217,(R (R Z5665 u36 36) u106 106),Z2217,Z2217⟩,⟨(R u63 Z3239 63),Z6314,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4500,Z7192,(R u79 Z344 79)⟩,⟨Z1387,(R Z5189 u126 126),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5781 u36 36),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3420,Z6572,Z3420,Z3420⟩⟩,⟨⟨(R u76 Z614 76),Z4684,(R Z7391 u58 58),(R u76 Z614 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5415 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z5960 u68 68),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3649,(R Z6755 u68 68),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4819 u90 90) u106 106),(R Z7649 u116 116),(R u79 Z757 79)⟩,⟨(R u40 Z1978 40),(R (R Z5543 u36 36) u90 90),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2961,Z6104,Z2961,Z2961⟩,⟨Z3874,(R Z6905 u70 70),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4318,Z7056,(R u1 Z91 1)⟩,⟨(R u88 Z1159 88),(R Z5095 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2254,(R Z5712 u36 36),Z2254,Z2254⟩,⟨(R u127 Z3260 127),Z6418,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4540,(R Z7237 u58 58),(R u1 Z426 1)⟩,⟨(R u76 Z1430 76),(R (R (R Z5339 u86 86) u90 90) u126 126),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2510 49),Z5828,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3496,(R Z6619 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z658 79),(R Z4720 u126 126),(R (R Z7441 u30 30) u116 116),(R u79 Z658 79)⟩,⟨(R Z1762 u106 106),(R Z5453 u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2745 113),(R Z5998 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3713,(R Z6809 u68 68),Z3713,Z3713⟩⟩,⟨⟨(R u79 Z794 79),(R Z4839 u36 36),(R Z7692 u30 30),(R u79 Z794 79)⟩,⟨(R u40 Z2050 40),(R (R Z5567 u90 90) u106 106),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3051 127),Z6170,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨(R Z3987 u86 86),(R (R Z6929 u70 70) u116 116),(R Z3987 u86 86),(R Z3987 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4374 u90 90),(R Z7115 u116 116),(R u1 Z200 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5138 u36 36),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2316,Z5740,Z2316,Z2316⟩,⟨(R u127 Z3297 127),Z6464,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4580 u36 36),(R Z7264 u58 58),(R Z481 u12 12)⟩,⟨Z1494,(R Z5370 u86 86),Z1494,Z1494⟩,⟨(R u113 Z2535 113),(R (R Z5846 u106 106) u126 126),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3553,(R Z6685 u58 58),Z3553,Z3553⟩⟩,⟨⟨Z716,Z4765,(R (R Z7487 u58 58) u116 116),Z716⟩,⟨Z1846,(R (R Z5493 u106 106) u126 126),Z1846,Z1846⟩,⟨(R u63 Z2814 63),(R Z6036 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3760,(R (R Z6835 u30 30) u68 68),Z3760,Z3760⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z4861 u36 36) u106 106),(R (R Z7722 u30 30) u58 58),(R Z888 u20 20)⟩,⟨Z2122,(R (R Z5583 u90 90) u126 126),Z2122,Z2122⟩,⟨Z3100,Z6204,Z3100,Z3100⟩,⟨Z4026,(R (R Z6971 u30 30) u70 70),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4158,(R (R Z6998 u70 70) u116 116),(R u65 Z22 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z4889,(R Z7786 u58 58),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R Z2161 u58 58),(R Z5635 u106 106),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3175 u126 126),Z6276,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z300,Z4448,(R Z7170 u116 116),Z300⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5175 u106 106),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2360,(R (R Z5769 u36 36) u106 106),Z2360,Z2360⟩,⟨Z3357,Z6547,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z555 79),(R Z4654 u106 106),(R Z7332 u30 30),(R u79 Z555 79)⟩,⟨Z1606,(R (R Z5401 u86 86) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2597 49),(R Z5870 u126 126),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3618,(R (R Z6729 u68 68) u70 70),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z744 79),(R Z4803 u36 36),(R Z7632 u58 58),(R u79 Z744 79)⟩,⟨Z1923,(R Z5529 u90 90),Z1923,Z1923⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6086 u70 70),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3828,(R Z6885 u70 70),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4272 u86 86),(R (R Z7033 u58 58) u70 70),(R u1 Z41 1)⟩,⟨Z1086,(R Z5077 u86 86),Z1086,Z1086⟩,⟨Z2229,Z5684,Z2229,Z2229⟩,⟨(R u127 Z3248 127),(R Z6338 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4510 u126 126),(R Z7199 u116 116),(R u40 Z357 40)⟩,⟨Z1392,(R Z5315 u86 86),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5785 u36 36) u126 126),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3454,(R Z6590 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z618,Z4696,(R Z7412 u30 30),Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5424 u90 90) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2705 49),(R Z5970 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3665,(R Z6762 u68 68),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z766 15),(R Z4823 u90 90),Z7658,(R u15 Z766 15)⟩,⟨Z2015,(R (R Z5547 u36 36) u90 90),Z2015,Z2015⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6128 u30 30),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3878,(R Z6909 u70 70),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4328,(R Z7071 u30 30),(R u65 Z126 65)⟩,⟨Z1168,(R (R Z5105 u36 36) u90 90),Z1168,Z1168⟩,⟨Z2274,(R (R Z5716 u36 36) u126 126),Z2274,Z2274⟩,⟨(R u63 Z3265 63),(R Z6438 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4548,(R Z7242 u30 30),(R u65 Z441 65)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5348 u86 86),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u49 Z2517 49),(R Z5834 u126 126),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3517,(R Z6628 u58 58),Z3517,Z3517⟩⟩,⟨⟨Z689,(R Z4732 u126 126),Z7451,Z689⟩,⟨Z1796,(R (R Z5466 u36 36) u106 106),Z1796,Z1796⟩,⟨Z2764,(R Z6014 u68 68),Z2764,Z2764⟩,⟨Z3719,(R (R Z6817 u58 58) u68 68),Z3719,Z3719⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4847,(R (R Z7696 u30 30) u58 58),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R (R (R Z5571 u90 90) u106 106) u126 126),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u127 Z3062 127),Z6184,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z3995 u90 90),(R Z6934 u70 70),(R Z3995 u90 90),(R Z3995 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4384 u36 36) u90 90),(R Z7119 u30 30),(R u1 Z212 1)⟩,⟨Z1259,Z5145,Z1259,Z1259⟩,⟨Z2326,Z5744,Z2326,Z2326⟩,⟨(R Z3316 u126 126),(R Z6492 u58 58),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4622 u106 106),(R Z7282 u58 58),(R Z485 u12 12)⟩,⟨Z1499,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2540 113),(R Z5850 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3574,Z6695,Z3574,Z3574⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z4785 u86 86) u90 90),(R Z7575 u116 116),(R Z721 u70 70)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5503,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u127 Z2837 127),(R Z6050 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3765,(R Z6846 u68 68),Z3765,Z3765⟩⟩,⟨⟨Z917,(R Z4865 u36 36),(R (R Z7727 u30 30) u116 116),Z917⟩,⟨(R Z2131 u106 106),Z5595,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3113,Z6220,Z3113,Z3113⟩,⟨Z4033,(R Z6977 u70 70),Z4033,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4172,(R Z7007 u70 70),(R u65 Z26 65)⟩,⟨Z1046,(R Z4893 u126 126),(R Z7811 u58 58),Z1046⟩,⟨Z2193,Z5639,Z2193,Z2193⟩,⟨(R Z3201 u30 30),(R Z6290 u58 58),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z320 15),Z4472,(R Z7177 u30 30),(R u15 Z320 15)⟩,⟨Z1361,Z5180,Z1361,Z1361⟩,⟨(R u102 Z2376 102),(R (R (R Z5773 u36 36) u106 106) u126 126),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3375,(R Z6558 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z595 76),(R Z4662 u106 106),(R Z7343 u30 30),(R u76 Z595 76)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5406 u86 86),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2633 113),Z5903,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3633,(R Z6736 u68 68),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z748 79),Z4810,(R Z7637 u30 30),(R u79 Z748 79)⟩,⟨(R u102 Z1967 102),(R Z5534 u90 90),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2943 113),(R (R Z6092 u70 70) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3858,(R Z6891 u70 70),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4294 u86 86),Z7038,(R u1 Z45 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5082 u86 86),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2237,Z5695,Z2237,Z2237⟩,⟨(R u127 Z3252 127),(R Z6346 u58 58),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u40 Z371 40),Z4522,(R Z7224 u116 116),(R u40 Z371 40)⟩,⟨Z1398,(R Z5325 u86 86),Z1398,Z1398⟩,⟨Z2477,(R Z5817 u106 106),Z2477,Z2477⟩,⟨Z3462,(R Z6600 u58 58),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z630 15),(R Z4706 u126 126),Z7424,(R u15 Z630 15)⟩,⟨Z1712,(R (R Z5430 u90 90) u126 126),Z1712,Z1712⟩,⟨(R u113 Z2727 113),(R Z5982 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3691,(R Z6777 u68 68),Z3691,Z3691⟩⟩,⟨⟨(R u79 Z786 79),(R Z4828 u36 36),Z7678,(R u79 Z786 79)⟩,⟨(R Z2024 u104 104),(R (R Z5559 u90 90) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3019 63),Z6148,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3882,(R (R Z6914 u70 70) u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4348,(R Z7096 u30 30),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5111 u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u76 Z2278 76),(R Z5731 u126 126),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3269 63),Z6444,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4560 u36 36),(R Z7246 u30 30),(R u65 Z450 65)⟩,⟨(R Z1471 u30 30),(R (R Z5353 u36 36) u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2526 113),(R Z5838 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3531,Z6667,Z3531,Z3531⟩⟩,⟨⟨(R Z695 u30 30),Z4756,(R Z7465 u116 116),(R Z695 u30 30)⟩,⟨Z1800,(R Z5470 u36 36),Z1800,Z1800⟩,⟨(R Z2774 u38 38),(R Z6022 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3733,(R Z6824 u68 68),Z3733,Z3733⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4852 u106 106),(R (R Z7704 u30 30) u58 58),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2087,(R Z5575 u90 90),Z2087,Z2087⟩,⟨Z3079,(R Z6192 u30 30),Z3079,Z3079⟩,⟨Z4006,(R Z6941 u70 70),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4402 u90 90),(R Z7126 u30 30),(R u65 Z237 65)⟩,⟨Z1277,(R Z5151 u36 36),Z1277,Z1277⟩,⟨Z2342,(R Z5749 u126 126),Z2342,Z2342⟩,⟨Z3320,(R Z6510 u30 30),Z3320,Z3320⟩⟩,⟨⟨Z512,Z4632,Z7288,Z512⟩,⟨(R (R Z1549 u90 90) u126 126),(R (R Z5379 u36 36) u86 86),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u49 Z2545 49),Z5855,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3587,(R Z6704 u116 116),Z3587,Z3587⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4789 u36 36) u86 86),(R Z7584 u30 30),(R u15 Z727 15)⟩,⟨Z1886,(R Z5507 u126 126),Z1886,Z1886⟩,⟨(R u127 Z2847 127),(R (R Z6060 u30 30) u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3793,(R (R Z6860 u68 68) u116 116),Z3793,Z3793⟩⟩,⟨⟨(R Z941 u20 20),Z4877,(R (R (R Z7731 u30 30) u58 58) u116 116),(R Z941 u20 20)⟩,⟨Z2137,Z5605,Z2137,Z2137⟩,⟨(R Z3122 u116 116),Z6226,(R Z3122 u116 116),(R Z3122 u116 116)⟩,⟨Z4042,(R (R Z6981 u58 58) u70 70),Z4042,Z4042⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4130,(R (R Z6987 u30 30) u70 70),(R u1 Z7 1)⟩,⟨(R u84 Z952 84),(R Z4882 u126 126),(R Z7762 u58 58),(R u84 Z952 84)⟩,⟨Z2145,(R Z5613 u36 36),Z2145,Z2145⟩,⟨(R u63 Z3128 63),Z6244,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z261,(R (R Z4418 u90 90) u126 126),(R Z7136 u58 58),Z261⟩,⟨Z1287,(R (R Z5156 u36 36) u126 126),Z1287,Z1287⟩,⟨Z2348,(R Z5762 u36 36),Z2348,Z2348⟩,⟨Z3326,(R Z6526 u30 30),Z3326,Z3326⟩⟩,⟨⟨(R Z536 u12 12),Z4637,Z7295,(R Z536 u12 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5394 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),Z5860,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3595,(R (R Z6713 u68 68) u70 70),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z734 15),(R Z4795 u86 86),Z7600,(R u15 Z734 15)⟩,⟨(R Z1894 u38 38),(R Z5517 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2860,(R Z6066 u70 70),Z2860,Z2860⟩,⟨Z3811,(R Z6876 u68 68),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4186 u126 126),(R (R Z7026 u58 58) u70 70),(R u65 Z34 65)⟩,⟨(R Z1070 u86 86),Z4899,(R Z7842 u58 58),(R Z1070 u86 86)⟩,⟨Z2211,Z5650,Z2211,Z2211⟩,⟨(R u63 Z3235 63),(R Z6308 u30 30),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4494,Z7189,(R u79 Z340 79)⟩,⟨Z1369,(R Z5186 u126 126),Z1369,Z1369⟩,⟨Z2401,(R (R Z5778 u36 36) u126 126),Z2401,Z2401⟩,⟨Z3413,(R Z6565 u58 58),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z4672 u106 106) u126 126),(R Z7361 u58 58),(R u76 Z610 76)⟩,⟨(R u88 Z1650 88),(R Z5412 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2658,(R (R Z5956 u68 68) u70 70),Z2658,Z2658⟩,⟨Z3642,(R Z6752 u68 68),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z753 79),(R Z4815 u90 90),(R (R Z7642 u30 30) u58 58),(R u79 Z753 79)⟩,⟨(R u102 (R Z1975 u70 70) 102),(R Z5539 u90 90),(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R u113 Z2955 113),(R (R Z6099 u58 58) u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3866,(R Z6901 u70 70),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z88,(R Z4308 u86 86),Z7049,Z88⟩,⟨Z1155,(R (R Z5087 u86 86) u126 126),Z1155,Z1155⟩,⟨Z2243,(R Z5709 u36 36),Z2243,Z2243⟩,⟨(R u127 Z3257 127),Z6410,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4534,Z7234,(R u1 Z414 1)⟩,⟨Z1427,(R (R Z5336 u86 86) u90 90),Z1427,Z1427⟩,⟨(R Z2504 u104 104),(R (R Z5822 u106 106) u126 126),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3491,Z6614,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z648 79),Z4712,(R Z7434 u30 30),(R u79 Z648 79)⟩,⟨(R Z1737 u38 38),Z5449,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2739 113),(R Z5992 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3707,(R Z6791 u68 68),Z3707,Z3707⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4836,(R Z7685 u116 116),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u40 Z2038 40),(R Z5564 u90 90),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z3045 127),Z6164,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R Z3911 u86 86),(R (R Z6921 u30 30) u70 70),(R Z3911 u86 86),(R Z3911 u86 86)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4360,(R Z7107 u30 30),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5124,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2289 u106 106),(R (R Z5737 u106 106) u126 126),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3274 63),Z6454,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z477,(R Z4574 u36 36),Z7257,Z477⟩,⟨Z1482,(R Z5365 u86 86),Z1482,Z1482⟩,⟨(R u113 Z2531 113),(R Z5843 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3540,(R Z6680 u116 116),Z3540,Z3540⟩⟩,⟨⟨Z707,Z4762,Z7484,Z707⟩,⟨Z1814,(R Z5490 u106 106),Z1814,Z1814⟩,⟨(R u102 Z2791 102),(R Z6032 u70 70),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3756,(R (R Z6831 u30 30) u68 68),Z3756,Z3756⟩⟩,⟨⟨(R Z885 u20 20),Z4857,(R (R Z7711 u30 30) u58 58),(R Z885 u20 20)⟩,⟨Z2107,(R (R Z5580 u90 90) u126 126),Z2107,Z2107⟩,⟨(R Z3093 u58 58),Z6200,(R Z3093 u58 58),(R Z3093 u58 58)⟩,⟨(R Z4022 u106 106),(R (R Z6968 u70 70) u116 116),(R Z4022 u106 106),(R Z4022 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4146,(R (R (R Z6991 u30 30) u58 58) u70 70),(R u65 Z19 65)⟩,⟨(R u84 Z998 84),(R Z4886 u106 106),(R Z7768 u58 58),(R u84 Z998 84)⟩,⟨Z2154,Z5626,Z2154,Z2154⟩,⟨(R u127 Z3164 127),Z6260,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z271 u38 38),Z4428,(R Z7162 u58 58),(R Z271 u38 38)⟩,⟨Z1302,(R Z5172 u106 106),Z1302,Z1302⟩,⟨Z2354,(R Z5766 u36 36),Z2354,Z2354⟩,⟨Z3352,Z6534,Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4646 u126 126),(R Z7306 u58 58),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5398 u86 86) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2577 113),(R Z5867 u126 126),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3615,(R (R (R Z6720 u30 30) u68 68) u70 70),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z741 15),(R Z4799 u90 90),(R Z7629 u58 58),(R u15 Z741 15)⟩,⟨(R u102 Z1901 102),(R (R Z5522 u36 36) u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2881 u24 24),(R Z6078 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3823,(R (R (R Z6882 u58 58) u68 68) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4262 u86 86),(R (R Z7030 u58 58) u70 70),(R u1 Z38 1)⟩,⟨Z1075,(R Z4903 u126 126),(R Z7849 u116 116),Z1075⟩,⟨Z2218,(R Z5668 u36 36),Z2218,Z2218⟩,⟨(R u63 Z3241 63),Z6318,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4504,Z7193,(R u79 Z346 79)⟩,⟨Z1388,Z5190,Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5782 u36 36) u126 126),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3425,Z6580,Z3425,Z3425⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z4688,(R Z7395 u116 116),(R u76 (R Z615 u68 68) 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5416 u86 86) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z5962 u68 68),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3651,(R Z6758 u68 68),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z760 15),(R Z4820 u90 90),Z7650,(R u15 Z760 15)⟩,⟨(R u40 Z1981 40),(R (R (R Z5544 u36 36) u90 90) u106 106),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R (R Z3012 u106 106) u126 126),Z6108,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,⟨Z3875,(R (R Z6906 u30 30) u70 70),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4320,(R Z7057 u30 30),(R u1 Z92 1)⟩,⟨(R u88 Z1161 88),Z5098,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5713 u36 36),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u127 Z3261 127),Z6432,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4542,(R Z7238 u30 30),(R u65 Z434 65)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5341 u86 86),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u49 Z2514 49),Z5829,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3498,(R Z6620 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z659 79),Z4724,(R Z7442 u30 30),(R u79 Z659 79)⟩,⟨Z1765,(R Z5454 u36 36),Z1765,Z1765⟩,⟨Z2750,(R Z6000 u68 68),Z2750,Z2750⟩,⟨Z3715,(R Z6812 u68 68),Z3715,Z3715⟩⟩,⟨⟨Z811,(R Z4842 u106 106),(R Z7693 u30 30),Z811⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R (R Z5568 u90 90) u106 106),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u127 Z3056 127),Z6172,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3990,(R Z6930 u70 70),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4378 u90 90),Z7116,(R u1 Z201 1)⟩,⟨Z1235,Z5140,Z1235,Z1235⟩,⟨Z2317,Z5741,Z2317,Z2317⟩,⟨(R u127 Z3298 127),Z6472,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4584 u36 36),(R Z7269 u116 116),(R Z482 u12 12)⟩,⟨Z1495,(R Z5371 u86 86),Z1495,Z1495⟩,⟨(R u113 Z2536 113),(R Z5847 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3563,(R Z6688 u58 58),Z3563,Z3563⟩⟩,⟨⟨(R Z718 u70 70),Z4766,(R Z7488 u58 58),(R Z718 u70 70)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5495,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u63 Z2815 63),(R Z6040 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3762,(R (R (R Z6836 u30 30) u68 68) u116 116),Z3762,Z3762⟩⟩,⟨⟨Z889,(R Z4862 u36 36),(R Z7723 u30 30),Z889⟩,⟨Z2125,(R Z5584 u90 90),Z2125,Z2125⟩,⟨Z3101,Z6212,Z3101,Z3101⟩,⟨Z4028,(R Z6972 u70 70),Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4162 u106 106),(R Z6999 u70 70),(R u65 Z23 65)⟩,⟨Z1023,Z4890,(R Z7793 u58 58),Z1023⟩,⟨(R Z2162 u58 58),(R Z5636 u106 106),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3198 u58 58),Z6280,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u15 Z305 15),Z4456,(R (R Z7171 u58 58) u116 116),(R u15 Z305 15)⟩,⟨Z1341,(R Z5176 u106 106),Z1341,Z1341⟩,⟨Z2361,(R (R Z5770 u36 36) u106 106),Z2361,Z2361⟩,⟨Z3359,Z6548,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z556 79),(R Z4656 u106 106),Z7338,(R u79 Z556 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R (R Z5402 u86 86) u106 106) u126 126),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2598 49),(R Z5871 u126 126),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3619,(R (R (R Z6730 u58 58) u68 68) u70 70),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z745 79),(R Z4806 u106 106),(R Z7633 u30 30),(R u79 Z745 79)⟩,⟨(R u102 Z1955 102),(R Z5530 u90 90),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2912,(R Z6088 u70 70),Z2912,Z2912⟩,⟨Z3829,(R Z6886 u70 70),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4282 u86 86),(R (R Z7034 u70 70) u116 116),(R u1 Z42 1)⟩,⟨Z1095,(R (R Z5078 u36 36) u86 86),Z1095,Z1095⟩,⟨Z2230,(R Z5689 u106 106),Z2230,Z2230⟩,⟨(R u127 Z3249 127),(R Z6340 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4512 u126 126),Z7200,(R u40 Z360 40)⟩,⟨Z1393,(R (R Z5317 u36 36) u86 86),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5786 u36 36),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3456,(R Z6592 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z620 15),Z4698,Z7421,(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5427 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),(R Z5972 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3668,(R (R Z6763 u58 58) u68 68),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z767 15),(R Z4824 u90 90),(R Z7659 u58 58),(R u15 Z767 15)⟩,⟨Z2016,(R (R Z5548 u36 36) u90 90),Z2016,Z2016⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),Z6132,(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩,⟨Z3879,(R Z6911 u70 70),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4340,(R Z7079 u116 116),(R u65 Z127 65)⟩,⟨Z1171,(R Z5107 u90 90),Z1171,Z1171⟩,⟨(R u76 Z2275 76),(R Z5725 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3266 63),(R Z6439 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4550 u126 126),(R Z7243 u30 30),(R u65 Z446 65)⟩,⟨Z1447,(R Z5349 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z5835,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3524,Z6656,Z3524,Z3524⟩⟩,⟨⟨(R Z692 u30 30),(R Z4752 u86 86),(R Z7452 u58 58),(R Z692 u30 30)⟩,⟨Z1797,(R Z5467 u36 36),Z1797,Z1797⟩,⟨Z2766,(R Z6016 u68 68),Z2766,Z2766⟩,⟨Z3722,(R (R Z6818 u30 30) u68 68),Z3722,Z3722⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4848 u126 126),(R Z7700 u30 30),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2083,(R Z5572 u90 90),Z2083,Z2083⟩,⟨(R u127 Z3063 127),Z6188,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3998,(R (R Z6935 u30 30) u70 70),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4390 u90 90),(R Z7120 u30 30),(R u1 Z213 1)⟩,⟨Z1260,(R Z5147 u126 126),Z1260,Z1260⟩,⟨Z2327,(R Z5746 u126 126),Z2327,Z2327⟩,⟨Z3317,(R Z6494 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z486 76),(R Z4624 u106 106),Z7283,(R u76 Z486 76)⟩,⟨Z1529,(R (R Z5376 u36 36) u86 86),Z1529,Z1529⟩,⟨Z2541,(R (R Z5851 u106 106) u126 126),Z2541,Z2541⟩,⟨Z3575,Z6696,Z3575,Z3575⟩⟩,⟨⟨(R Z722 u70 70),(R Z4786 u86 86),Z7576,(R Z722 u70 70)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5504,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2840 127),(R Z6052 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3767,(R (R Z6847 u58 58) u68 68),Z3767,Z3767⟩⟩,⟨⟨Z934,(R Z4866 u36 36),(R Z7728 u30 30),Z934⟩,⟨(R Z2133 u106 106),(R Z5598 u36 36),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3118 u116 116),(R Z6222 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩,⟨Z4034,(R Z6978 u70 70),Z4034,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4174,(R (R Z7008 u58 58) u70 70),(R u65 Z28 65)⟩,⟨Z1048,Z4894,(R Z7815 u116 116),Z1048⟩,⟨Z2198,Z5641,Z2198,Z2198⟩,⟨(R (R Z3202 u30 30) u58 58),(R Z6292 u58 58),(R (R Z3202 u30 30) u58 58),(R (R Z3202 u30 30) u58 58)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4476 u36 36),Z7178,(R u79 Z328 79)⟩,⟨Z1362,Z5181,Z1362,Z1362⟩,⟨Z2378,(R Z5774 u36 36),Z2378,Z2378⟩,⟨Z3378,(R Z6559 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z601 76),(R Z4664 u106 106),(R Z7349 u30 30),(R u76 Z601 76)⟩,⟨(R u88 Z1643 88),(R Z5408 u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2634 113),Z5907,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3635,(R (R Z6737 u30 30) u68 68),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z749 79),Z4811,(R Z7638 u30 30),(R u79 Z749 79)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5535 u90 90) u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2946 113),(R Z6094 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3860,(R Z6892 u70 70),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4297 u86 86),Z7041,(R u65 Z69 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5083 u86 86),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2238,Z5699,Z2238,Z2238⟩,⟨(R u127 Z3253 127),(R Z6348 u58 58),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4524,Z7225,(R Z374 u24 24)⟩,⟨Z1401,(R (R Z5327 u86 86) u90 90),Z1401,Z1401⟩,⟨Z2492,(R Z5818 u106 106),Z2492,Z2492⟩,⟨Z3463,Z6606,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z634 15),(R Z4708 u126 126),Z7429,(R u15 Z634 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5440,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2731 113),(R Z5984 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3696,(R (R Z6778 u58 58) u68 68),Z3696,Z3696⟩⟩,⟨⟨(R u79 Z787 79),(R Z4831 u106 106),(R Z7679 u116 116),(R u79 Z787 79)⟩,⟨(R Z2025 u104 104),(R Z5560 u90 90),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3023 63),Z6156,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3883,(R Z6915 u70 70),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4350,Z7098,(R Z139 u68 68)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5112 u90 90),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2285,(R Z5733 u106 106),Z2285,Z2285⟩,⟨(R u63 Z3270 63),(R Z6446 u58 58),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4562 u36 36) u106 106),(R (R Z7247 u30 30) u58 58),(R u65 Z452 65)⟩,⟨Z1478,(R (R Z5356 u86 86) u106 106),Z1478,Z1478⟩,⟨(R u113 Z2527 113),(R Z5839 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3533,Z6668,Z3533,Z3533⟩⟩,⟨⟨(R Z696 u30 30),Z4757,(R Z7467 u58 58),(R Z696 u30 30)⟩,⟨Z1801,(R Z5471 u36 36),Z1801,Z1801⟩,⟨(R Z2776 u38 38),(R Z6024 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3735,(R (R Z6826 u68 68) u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4853,(R Z7707 u30 30),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2095,(R (R Z5576 u90 90) u126 126),Z2095,Z2095⟩,⟨Z3080,Z6194,Z3080,Z3080⟩,⟨Z4008,(R Z6942 u70 70),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4406 u90 90),(R (R Z7127 u30 30) u58 58),(R u65 Z239 65)⟩,⟨(R Z1282 u90 90),(R Z5152 u36 36),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2343,Z5750,Z2343,Z2343⟩,⟨Z3321,(R Z6514 u30 30),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z524 15),Z4633,(R Z7289 u58 58),(R u15 Z524 15)⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R Z5380 u36 36) u86 86),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u49 Z2547 49),(R Z5856 u126 126),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3589,(R (R Z6706 u58 58) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z728 15),(R Z4791 u86 86),(R (R Z7585 u30 30) u116 116),(R u15 Z728 15)⟩,⟨Z1887,(R Z5509 u90 90),Z1887,Z1887⟩,⟨(R u127 Z2849 127),(R Z6062 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3794,(R (R Z6862 u58 58) u68 68),Z3794,Z3794⟩⟩,⟨⟨(R u84 Z948 84),Z4878,(R (R Z7732 u30 30) u58 58),(R u84 Z948 84)⟩,⟨Z2138,(R Z5607 u126 126),Z2138,Z2138⟩,⟨(R Z3123 u116 116),Z6228,(R Z3123 u116 116),(R Z3123 u116 116)⟩,⟨Z4044,(R (R Z6982 u30 30) u70 70),Z4044,Z4044⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35634 ok35634)
