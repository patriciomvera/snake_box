import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s27099 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 990893079265771576) (lf 57349)) (node (lf 270361) (lf 756690504405811228) (lf 270361) (lf 270361)) (node (lf 43435877294091) (lf 105012487913480) (lf 43435877294091) (lf 43435877294091)) (node (lf 8657969233) (lf 1099000918181838922) (lf 8657969233) (lf 8657969233))) (node (node (lf 92918464454789) (lf 89620667564060) (lf 92918464454789) (lf 92918464454789)) (node (lf 1400875) (lf 9297969753449839362088) (lf 1400875) (lf 1400875)) (node (lf 8929206034056095482002) (lf 1004410478975811604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114361) (lf 666609713080860684) (lf 16712114361) (lf 16712114361))) (node (node (lf 87970662170764) (lf 113262784806990) (lf 87970662170764) (lf 87970662170764)) (node (lf 33538661834789) (lf 981897974504865838) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725987057693) (lf 909832139229970470) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 765693304540315668) (lf 8657969249) (lf 8657969249))) (node (node (lf 6789122479188201341064) (lf 8043744265628499492880) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855786745484361882) (lf 1008926169741606988) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15638241477) (lf 107764957872188) (lf 15638241477) (lf 15638241477)) (node (lf 3408193) (lf 120952453562404) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3506559) (lf 9002956965054864048184) (lf 1597579)) (node (lf 1400995) (lf 1008892084880785436) (lf 1400995) (lf 1400995)) (node (lf 44535388921869) (lf 76972189581324) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224480056519836713138) (lf 1099000918718709842) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624254603) (lf 94568939651116) (lf 13624254603) (lf 13624254603)) (node (lf 3020251149) (lf 94561624244268) (lf 3020251149) (lf 3020251149)) (node (lf 16577650899) (lf 1044957719029415956) (lf 16577650899) (lf 16577650899)) (node (lf 16846315707) (lf 6789167508031340363788) (lf 16846315707) (lf 16846315707))) (node (node (lf 3556941843) (lf 684626311284719632) (lf 3556941843) (lf 3556941843)) (node (lf 93091568007182266614972436) (lf 837768494254080052) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 794719) (lf 882810541734133802) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 81369229656084) (lf 3293449) (lf 3293449))) (node (node (lf 51129237020685) (lf 9150287705672744402968) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107757) (lf 9150593980134220103758) (lf 8389107757) (lf 8389107757)) (node (lf 16040911015) (lf 134148203995196) (lf 16040911015) (lf 16040911015)) (node (lf 3162443) (lf 765703200144965670) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 1008913528579162128) (lf 1098999263142838332) (lf 10000343173)) (node (lf 126455045701766) (lf 963856087936237596) (lf 126455045701766) (lf 126455045701766)) (node (lf 1071978770998051014) (lf 909832137485139980) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9298276040563618513076) (lf 666607515668217864) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 95118293049483) (lf 10939662382) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583686697) (lf 981879282807177260) (lf 7583686697) (lf 7583686697)) (node (lf 51133398278219) (lf 108864469516324) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050845) (lf 891789696731414540) (lf 17249050845) (lf 17249050845))) (node (node (lf 810731505810817156) (lf 774698303832293392) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772813337) (lf 9298167918430513791028) (lf 31339772813337) (lf 31339772813337)) (node (lf 1153045214564941984) (lf 122607492366386) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359007) (lf 990873288056635412) (lf 3359007) (lf 3359007))) (node (node (lf 990879889489084556) (lf 810731499300438040) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663171) (lf 105012756471820) (lf 1663171) (lf 1663171)) (node (lf 15638241449) (lf 1044942878508122180) (lf 15638241449) (lf 15638241449)) (node (lf 3424599) (lf 9002956955159259398182) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355835527) (lf 1008913529116033048) (lf 9002956972751445442630) (lf 13355835527)) (node (lf 57728185999397) (lf 1134992876326748188) (lf 57728185999397) (lf 57728185999397)) (node (lf 12396644407632502292496) (lf 105013292859412) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 66528306077753) (lf 9002812823478508863496) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892722831) (lf 102265521045562) (lf 13892722831) (lf 13892722831)) (node (lf 32439284441139) (lf 102258474139694) (lf 32439284441139) (lf 32439284441139)) (node (lf 1810525) (lf 134153237332004) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 1098955282677628940) (lf 2056431) (lf 2056431))) (node (node (lf 31337759285257) (lf 79169937915920) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614280873) (lf 8265105217603160948794) (lf 136901614280873) (lf 136901614280873)) (node (lf 1892515) (lf 101161445589048) (lf 1892515) (lf 1892515)) (node (lf 3359023) (lf 93463857414180) (lf 3359023) (lf 3359023))) (node (node (lf 1269911) (lf 1008889885857775640) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 122604673597448) (lf 118211393151111) (lf 118211393151111)) (node (lf 138554170441900) (lf 1004423676470984774) (lf 138554170441900) (lf 138554170441900)) (node (lf 3162467) (lf 990889780730888242) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 155659) (lf 3539321) (lf 882806687403638840) (lf 155659)) (node (lf 794657) (lf 774704900902060060) (lf 794657) (lf 794657)) (node (lf 99739700883462732043010058) (lf 990896930509520904) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7852679219) (lf 122610311200848) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268844169) (lf 92369915854888) (lf 10268844169) (lf 10268844169)) (node (lf 90068884478223274941366282) (lf 837761897184313384) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7852417093) (lf 909832138022010900) (lf 7852417093) (lf 7852417093)) (node (lf 16712016057) (lf 7453151215494289850380) (lf 16712016057) (lf 16712016057))) (node (node (lf 3422724115) (lf 1008923977362178134) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412517) (lf 119854284357678) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718491165) (lf 1004418176765280294) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249050849) (lf 9002812830075578630164) (lf 17249050849) (lf 17249050849))) (node (node (lf 6107389979) (lf 8265123208911926280208) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 123152819290188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 122608834625596) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 107757508788260) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 878287698908119056) (lf 107757508788284) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 6862999529118679597084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132727140421) (lf 860280996711710732) (lf 51132727140421) (lf 51132727140421)) (node (lf 68727597867061) (lf 1098999268176199772) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624369291) (lf 13086670894) (lf 13624369291) (lf 13624369291)) (node (lf 4094009381) (lf 94565516558380) (lf 4094009381) (lf 4094009381)) (node (lf 9076798001593970114710) (lf 105014500835364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 801717703512834060) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3557007381) (lf 7600743184681767469072) (lf 3557007381) (lf 3557007381)) (node (lf 134702591025301) (lf 1008905279020564532) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843423) (lf 909832139498405930) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 882786896194338836) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280084) (lf 756688303906160664) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 981902374027870294) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 1004411581708681284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408207) (lf 828753596270444582) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221666949) (lf 878294296514854936) (lf 9002920942854914785348) (lf 13221666949)) (node (lf 22542605918217) (lf 1134992876326453276) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 945860934504169484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461982748852) (lf 747672307484622856) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 95118293049477) (lf 138549404860462) (lf 95118293049477) (lf 95118293049477)) (node (lf 368681) (lf 927836088755142700) (lf 368681) (lf 368681)) (node (lf 104576584825608357357895706) (lf 111057050353700) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 990868890009960460) (lf 1056863) (lf 1056863))) (node (node (lf 1677910023) (lf 837748699420803088) (lf 1677910023) (lf 1677910023)) (node (lf 8120639543) (lf 136347495530550) (lf 8120639543) (lf 8120639543)) (node (lf 843843) (lf 891817741525762098) (lf 843843) (lf 843843)) (node (lf 3178789) (lf 9002956945263654748180) (lf 3178789) (lf 3178789))) (node (node (lf 270351) (lf 1116976278525034520) (lf 270351) (lf 270351)) (node (lf 5167947781) (lf 111063492976714) (lf 5167947781) (lf 5167947781)) (node (lf 8255266891) (lf 1098986069003329604) (lf 8255266891) (lf 8255266891)) (node (lf 3391835) (lf 891806189405831210) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7305658333200028598407) (lf 756694358065217564) (lf 1098989367538090058) (lf 7305658333200028598407)) (node (lf 7046766601) (lf 810740295393460264) (lf 7046766601) (lf 7046766601)) (node (lf 6107619411) (lf 1004393986301149204) (lf 6107619411) (lf 6107619411)) (node (lf 13872528070710259417144) (lf 882780298319200264) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1187857) (lf 117660831105100) (lf 1187857) (lf 1187857)) (node (lf 133603213615283) (lf 136347495350318) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332555816989) (lf 1004396186532397094) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023647) (lf 828743699055018004) (lf 2023647) (lf 2023647))) (node (node (lf 10330428900450345598984) (lf 837748700628860944) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136351858458776) (lf 1135009369001164858) (lf 136351858458776) (lf 136351858458776)) (node (lf 1990851) (lf 1004410481391730744) (lf 1990851) (lf 1990851)) (node (lf 3227955) (lf 97861903990820) (lf 3227955) (lf 3227955))) (node (node (lf 1237135) (lf 8265069170114444247064) (lf 1237135) (lf 1237135)) (node (lf 13356277897) (lf 860285394489851912) (lf 13356277897) (lf 13356277897)) (node (lf 16913301676) (lf 1098987168514957382) (lf 16913301676) (lf 16913301676)) (node (lf 3178857) (lf 9002902918560800620594) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 9002893914660080746552) (lf 1204357)) (node (lf 10805780625) (lf 8264916049926136627228) (lf 10805780625) (lf 10805780625)) (node (lf 120410416439435) (lf 1044909887320743944) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846332147) (lf 990907379560972370) (lf 16846332147) (lf 16846332147))) (node (node (lf 1138699) (lf 92369915920424) (lf 1138699) (lf 1138699)) (node (lf 837764100167843978) (lf 92366493548584) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6241689621) (lf 122605479264276) (lf 6241689621) (lf 6241689621)) (node (lf 8255266875) (lf 765688905285795852) (lf 8255266875) (lf 8255266875))) (node (node (lf 10403094675) (lf 1135026965952036954) (lf 10403094675) (lf 10403094675)) (node (lf 64325524332597) (lf 136347495825454) (lf 64325524332597) (lf 64325524332597)) (node (lf 139103322218653) (lf 1044940128051331110) (lf 139103322218653) (lf 139103322218653)) (node (lf 3187075) (lf 7453313349478921994260) (lf 3187075) (lf 3187075))) (node (node (lf 14698127515) (lf 1116971880479064080) (lf 14698127515) (lf 14698127515)) (node (lf 8389107771) (lf 138546787516492) (lf 8389107771) (lf 8389107771)) (node (lf 7449927751) (lf 115461539381308) (lf 7449927751) (lf 7449927751)) (node (lf 3293509) (lf 111056043720740) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 107212047761424) (lf 111056043720764) (lf 4630585349)) (node (lf 30239724216359) (lf 9297969746852769595420) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 105012756185100) (lf 1695823) (lf 1695823)) (node (lf 112434676557187077582389300) (lf 1099005860212703327) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 24740957921293) (lf 13086851118) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611234445) (lf 9297969755648862617644) (lf 11611234445) (lf 11611234445)) (node (lf 2040023) (lf 122607492284452) (lf 2040023) (lf 2040023)) (node (lf 14020102025499227619388) (lf 7305739392490930634764) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 99516339626131) (lf 6641530507245635469328) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566751380) (lf 927840486801653812) (lf 134152566751380) (lf 134152566751380)) (node (lf 1843297) (lf 990885382885965866) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 9002893894868871446548) (lf 3408153) (lf 3408153))) (node (node (lf 121506572230805) (lf 9150341748868272947224) (lf 121506572230805) (lf 121506572230805)) (node (lf 1441222253529727008) (lf 9150593984532266614870) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 13282160193960349040680) (lf 107764957970500) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211601) (lf 91264834306086) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2617319431) (lf 107212584697880) (lf 8117513256112264724548) (lf 2617319431)) (node (lf 7046766631) (lf 8043744272225569259548) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192783) (lf 990868890211549196) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986667575) (lf 990866690986508296) (lf 7986667575) (lf 7986667575))) (node (node (lf 774704907278172292) (lf 13086851126) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 925741) (lf 9298167914032467279916) (lf 925741) (lf 925741)) (node (lf 121510733373595) (lf 115461539381284) (lf 121510733373595) (lf 121510733373595)) (node (lf 974943) (lf 7748515293456293724172) (lf 974943) (lf 974943))) (node (node (lf 5838921751) (lf 1008885487811018768) (lf 5838921751) (lf 5838921751)) (node (lf 8120639541) (lf 117655261069366) (lf 8120639541) (lf 8120639541)) (node (lf 1892581) (lf 990896933328093234) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 91263491948580) (lf 3309861) (lf 3309861))) (node (node (lf 188431) (lf 810731503327019032) (lf 188431) (lf 188431)) (node (lf 12027736550504854511682) (lf 860264503768612872) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2056427) (lf 1004413780866187334) (lf 2056427) (lf 2056427)) (node (lf 3318163) (lf 1044928579018129450) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9739988966106397196292) (lf 107212853133340) (lf 990907372917112912) (lf 9739988966106397196292)) (node (lf 128104447402121) (lf 92366493302824) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605361377491) (lf 1004400583371014164) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775554745) (lf 7748515291257270468616) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5435957261) (lf 10939662412) (lf 5435957261) (lf 5435957261)) (node (lf 1089973376486105250) (lf 113254932774958) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 68725718605901) (lf 1004403883113906214) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445859000902036996286) (lf 945837291111481364) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12416393367) (lf 981863889644388368) (lf 12416393367) (lf 12416393367)) (node (lf 33539064487979) (lf 113257214492748) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 122607895183416) (lf 7852597349) (lf 7852597349)) (node (lf 3424567) (lf 882806686598234148) (lf 3424567) (lf 3424567))) (node (node (lf 1826959) (lf 9150548914451132366872) (lf 1826959) (lf 1826959)) (node (lf 1908933) (lf 882810539452432392) (lf 1908933) (lf 1908933)) (node (lf 7449960527) (lf 945866978798223434) (lf 7449960527) (lf 7449960527)) (node (lf 3539307) (lf 9002956961756329164850) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 990893079265935416) (lf 1204359)) (node (lf 319523) (lf 810733698323693596) (lf 319523) (lf 319523)) (node (lf 1053962173196812426) (lf 860268902083624972) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880243) (lf 1044950569250971730) (lf 16577880243) (lf 16577880243))) (node (node (lf 80396297311661228071944203) (lf 1008913530189774888) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1053944578863022218) (lf 8265123222106065813544) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1761367) (lf 990873288258060308) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 909804095509135372) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 1135030264486920288) (lf 12013756563) (lf 12013756563)) (node (lf 33538661720085) (lf 1008905279020384308) (lf 33538661720085) (lf 33538661720085)) (node (lf 1135030266232520860) (lf 1099000915765919782) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293443) (lf 9002839851673342902292) (lf 3293443) (lf 3293443))) (node (node (lf 14698111115) (lf 702645107840745496) (lf 14698111115) (lf 14698111115)) (node (lf 4094074925) (lf 9150548944137946316878) (lf 4094074925) (lf 4094074925)) (node (lf 16577798375) (lf 120952655151164) (lf 16577798375) (lf 16577798375)) (node (lf 3227975) (lf 134148203872292) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483200005) (lf 927848735286345744) (lf 127550328799292) (lf 2483200005)) (node (lf 92370185240710) (lf 837755300114546716) (lf 92370185240710) (lf 92370185240710)) (node (lf 100949364644900102929465358) (lf 1004410478438940684) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028069) (lf 6789032397843495747592) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 81000834017446539126980612) (lf 119857706909742) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154436111) (lf 8264979109117012951084) (lf 3154436111) (lf 3154436111)) (node (lf 1843353) (lf 14965768228) (lf 1843353) (lf 1843353)) (node (lf 16980599029) (lf 8117396131735627300876) (lf 16980599029) (lf 16980599029))) (node (node (lf 99516339626117) (lf 6346436645261274316816) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437512781245968695318) (lf 8265123228703135580212) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 106390194929471084095471648) (lf 1098971775352168490) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3391773) (lf 7748542319452104507412) (lf 3391773) (lf 3391773))) (node (node (lf 121506572181645) (lf 8264916047727113371672) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 1008926170815397978) (lf 614467) (lf 614467)) (node (lf 136904835915945) (lf 1004418178778546244) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277139) (lf 9002893904764476096550) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10134560903) (lf 927848735823216664) (lf 9003056050843736145988) (lf 10134560903)) (node (lf 3825541157) (lf 9298140883638609985564) (lf 3825541157) (lf 3825541157)) (node (lf 53331750395921) (lf 1044957718492545036) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880279) (lf 747672310303211528) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301739535) (lf 136352529055798) (lf 5301739535) (lf 5301739535)) (node (lf 7583637521) (lf 837768490630152238) (lf 7583637521) (lf 7583637521)) (node (lf 8191345281055680184474) (lf 120952655151140) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 7748542315054057996300) (lf 2105583) (lf 2105583))) (node (node (lf 14429642899) (lf 810727101388193808) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 1116994970222952506) (lf 8120639529) (lf 8120639529)) (node (lf 1876131) (lf 1098983324385181746) (lf 1876131) (lf 1876131)) (node (lf 3227943) (lf 828755793682972708) (lf 3227943) (lf 3227943))) (node (node (lf 1319063) (lf 1116976278525100056) (lf 1319063) (lf 1319063)) (node (lf 14430101703) (lf 666607518017028104) (lf 14430101703) (lf 14430101703)) (node (lf 15772246187) (lf 945864779774967878) (lf 15772246187) (lf 15772246187)) (node (lf 3473761) (lf 828760191998033970) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9740061028098951421956) (lf 927848736091652124) (lf 9003002015344788996178) (lf 9740061028098951421956)) (node (lf 127554691580040) (lf 7600869298665473605672) (lf 127554691580040) (lf 127554691580040)) (node (lf 1089990970954113218) (lf 105013293056020) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 141303956283625) (lf 990866690986868744) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88520417976457) (lf 963883583041880142) (lf 88520417976457) (lf 88520417976457)) (node (lf 1482805) (lf 7516815406) (lf 1482805) (lf 1482805)) (node (lf 8389402717) (lf 882796792805621798) (lf 8389402717) (lf 8389402717)) (node (lf 1056893) (lf 747678906030800916) (lf 1056893) (lf 1056893))) (node (node (lf 10268876937) (lf 7896134284241535614992) (lf 10268876937) (lf 10268876937)) (node (lf 32439015923739) (lf 1008923970718318668) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564517) (lf 1004423675531460664) (lf 7852564517) (lf 7852564517)) (node (lf 3391803) (lf 107756703416356) (lf 3391803) (lf 3391803))) (node (node (lf 2214830097) (lf 1116976278525575192) (lf 2214830097) (lf 2214830097)) (node (lf 127556637982856) (lf 1004411577682149384) (lf 127556637982856) (lf 127556637982856)) (node (lf 131407344877774) (lf 1044946177043005514) (lf 131407344877774) (lf 131407344877774)) (node (lf 3482023) (lf 891813885987225656) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 1044936275599523896) (lf 90117)) (node (lf 6509830169) (lf 8264898035527627112476) (lf 6509830169) (lf 6509830169)) (node (lf 58829979639883) (lf 945860934235734024) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132323209296) (lf 115461539381328) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9731907717) (lf 107212853608476) (lf 9731907717) (lf 9731907717)) (node (lf 58827831861259) (lf 92364077449256) (lf 58827831861259) (lf 58827831861259)) (node (lf 6241804357) (lf 891817739512496148) (lf 6241804357) (lf 6241804357)) (node (lf 17249018089) (lf 6789068428839538032652) (lf 17249018089) (lf 17249018089))) (node (node (lf 87970662170760) (lf 1135020368882270286) (lf 87970662170760) (lf 87970662170760)) (node (lf 33538661834773) (lf 113257214492718) (lf 33538661834773) (lf 33538661834773)) (node (lf 8389369933) (lf 1004413778718703654) (lf 8389369933) (lf 8389369933)) (node (lf 1056881) (lf 801722101559345172) (lf 1056881) (lf 1056881))) (node (node (lf 1269787) (lf 8265105194513416765456) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 119854284357708) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2007269) (lf 107758515421244) (lf 2007269) (lf 2007269)) (node (lf 3440961) (lf 127550328635428) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3539327) (lf 9003002001051137835064) (lf 1335443)) (node (lf 1466531) (lf 85769423536156) (lf 1466531) (lf 1466531)) (node (lf 51132458688581) (lf 122604942032908) (lf 51132458688581) (lf 51132458688581)) (node (lf 2007157) (lf 1044956072647655516) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 98966985670702) (lf 11476787339) (lf 11476787339)) (node (lf 33538124898341) (lf 837764092583591980) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430134423) (lf 1098983322371915796) (lf 14430134423) (lf 14430134423)) (node (lf 16846250203) (lf 765688906493804556) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004497941) (lf 6641512492847125954576) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740181) (lf 9297996781644673400884) (lf 101716973740181) (lf 101716973740181)) (node (lf 778331) (lf 882798991828877354) (lf 778331) (lf 778331)) (node (lf 3326217) (lf 945837291111677972) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569877) (lf 6346436649659320827928) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107741) (lf 9298167932724164952142) (lf 8389107741) (lf 8389107741)) (node (lf 16577781959) (lf 134155384815676) (lf 16577781959) (lf 16577781959)) (node (lf 3195211) (lf 801731997163995174) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221568645) (lf 89619862257680) (lf 9002902928456405270596) (lf 13221568645)) (node (lf 1384489) (lf 981870486714155036) (lf 1384489) (lf 1384489)) (node (lf 999912930287337614) (lf 909804096918732812) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135043461982863540) (lf 7231790284410349322248) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 86321394720901) (lf 13087146030) (lf 86321394720901) (lf 86321394720901)) (node (lf 385041) (lf 1008900880974053420) (lf 385041) (lf 385041)) (node (lf 67626072694859) (lf 108858027065380) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980549853) (lf 909804095509331980) (lf 16980549853) (lf 16980549853))) (node (node (lf 810733704834072708) (lf 774698308261478416) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279136309) (lf 1116991671688364084) (lf 66524279136309) (lf 66524279136309)) (node (lf 843877) (lf 882810542271004722) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 1098959680724140052) (lf 3440927) (lf 3440927))) (node (node (lf 990878240020267148) (lf 837753097467314200) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1728707) (lf 105013293342740) (lf 1728707) (lf 1728707)) (node (lf 16712016041) (lf 1044942872669577284) (lf 16712016041) (lf 16712016041)) (node (lf 3490135) (lf 801734196187250730) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208417415) (lf 89620399128600) (lf 9003002008747719229510) (lf 11208417415)) (node (lf 57727112224777) (lf 774711497971826728) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396716465226540220432) (lf 81370236092436) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13872528070710259515496) (lf 828737102253850632) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13892706443) (lf 107214866874426) (lf 13892706443) (lf 13892706443)) (node (lf 92487031301390908245950482) (lf 5100716078) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510321755) (lf 134148203995172) (lf 6510321755) (lf 6510321755)) (node (lf 2056415) (lf 8117513225325939146764) (lf 2056415) (lf 2056415))) (node (node (lf 10330320810210796666888) (lf 963849490866290704) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 136901614280857) (lf 981886980865081402) (lf 136901614280857) (lf 136901614280857)) (node (lf 1990891) (lf 122607895019576) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 990885382684229668) (lf 3244337) (lf 3244337))) (node (node (lf 1269903) (lf 83570400526360) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 860278797419986952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15705342124) (lf 1044943978019749958) (lf 15705342124) (lf 15705342124)) (node (lf 3195235) (lf 1098976173398392882) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 7748515317645549535288) (lf 77978150488493595035746308)) (node (lf 10805813401) (lf 6641602571436743295004) (lf 10805813401) (lf 10805813401)) (node (lf 99740291179273090748661770) (lf 990866691188293640) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255332435) (lf 127556167467088) (lf 8255332435) (lf 8255332435))) (node (node (lf 11342585993) (lf 107213658374184) (lf 11342585993) (lf 11342585993)) (node (lf 90068884532266470469812234) (lf 9297996775047603634216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5570600981) (lf 909808494965243924) (lf 5570600981) (lf 5570600981)) (node (lf 9445854497302812360888) (lf 666609716033650700) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5570207763) (lf 117660831318102) (lf 5570207763) (lf 5570207763)) (node (lf 64324987412501) (lf 123152819290158) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103322218715) (lf 990896932522786854) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249018081) (lf 828743699323617300) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537361555) (lf 981863891120898064) (lf 10537361555) (lf 10537361555)) (node (lf 4094124085) (lf 1117015860944044108) (lf 4094124085) (lf 4094124085)) (node (lf 7986815079) (lf 111063492804668) (lf 7986815079) (lf 7986815079)) (node (lf 3178821) (lf 945863679390810148) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 756694357259911184) (lf 990899676335603772) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 810733699934355484) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388872717) (lf 860285394758287372) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121131109) (lf 1098999263142862940) (lf 8121131109) (lf 8121131109))) (node (node (lf 13624500363) (lf 102265520603182) (lf 13624500363) (lf 13624500363)) (node (lf 3020201997) (lf 1116987273641312300) (lf 3020201997) (lf 3020201997)) (node (lf 1843415) (lf 122606686879780) (lf 1843415) (lf 1843415)) (node (lf 2072701) (lf 9002812825677532119052) (lf 2072701) (lf 2072701))) (node (node (lf 83417800140907063963435012) (lf 684626315713904656) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101167217918100) (lf 98963563315252) (lf 101167217918100) (lf 101167217918100)) (node (lf 1827035) (lf 945860936517435434) (lf 1827035) (lf 1827035)) (node (lf 3326221) (lf 7748515297854340235284) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280076) (lf 756688305382555672) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499769) (lf 9150566962934502342742) (lf 499769) (lf 499769)) (node (lf 1908841) (lf 909834889686761540) (lf 1908841) (lf 1908841)) (node (lf 3457359) (lf 8560118003799113007142) (lf 3457359) (lf 3457359)))) (node (node (node (lf 882786900221427845) (lf 89620398587928) (lf 945863679390908484) (lf 882786900221427845)) (node (lf 57727112241189) (lf 7896134290838605381660) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412365) (lf 945832893937762316) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023543) (lf 828737101985251336) (lf 2023543) (lf 2023543))) (node (node (lf 702640716170477700) (lf 837768497676632116) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3020234769) (lf 8265105209906579554348) (lf 3020234769) (lf 3020234769)) (node (lf 121510733439179) (lf 122609103093796) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 1044912086343712780) (lf 1007735) (lf 1007735))) (node (node (lf 3691192343) (lf 79169937850384) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 1008919572671742006) (lf 66524279136281) (lf 66524279136281)) (node (lf 843811) (lf 1004411580500721714) (lf 843811) (lf 843811)) (node (lf 3195173) (lf 9003001981259928535060) (lf 3195173) (lf 3195173))) (node (node (lf 778273) (lf 810731499434704920) (lf 778273) (lf 778273)) (node (lf 11953940561512599404548) (lf 115461539487826) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181262891) (lf 1099000917779185732) (lf 7181262891) (lf 7181262891)) (node (lf 3440987) (lf 909820588183748650) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122313) (lf 878294296783290396) (lf 8117513259410799607882) (lf 1122313)) (node (lf 57728185999369) (lf 837761893560336424) (lf 57728185999369) (lf 57728185999369)) (node (lf 7718232147) (lf 860280997248581652) (lf 7718232147) (lf 7718232147)) (node (lf 13872528070710125199416) (lf 909801896486076424) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1140973577) (lf 119859854393420) (lf 1140973577) (lf 1140973577)) (node (lf 133602810945683) (lf 102259682132014) (lf 133602810945683) (lf 133602810945683)) (node (lf 6241869901) (lf 860285396503117862) (lf 6241869901) (lf 6241869901)) (node (lf 2023615) (lf 81367887282196) (lf 2023615) (lf 2023615))) (node (node (lf 10330428900450345582600) (lf 837748703044780048) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1116994424494424216) (lf 963883575726948428) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1990819) (lf 891817741928415288) (lf 1990819) (lf 1990819)) (node (lf 3277107) (lf 990889780730806308) (lf 3277107) (lf 3277107))) (node (node (lf 1564823) (lf 927825093638864920) (lf 1564823) (lf 1564823)) (node (lf 1908935) (lf 860288693024784392) (lf 1908935) (lf 1908935)) (node (lf 1957999) (lf 1099000917913403462) (lf 1957999) (lf 1957999)) (node (lf 3211625) (lf 9002920932959310135346) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 909828285167910968) (lf 1335429)) (node (lf 15100813465) (lf 774704905331245084) (lf 15100813465) (lf 15100813465)) (node (lf 1053962173398212802) (lf 1098983321566609416) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662547) (lf 990907373118521426) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885787659) (lf 927848736896958504) (lf 2885787659) (lf 2885787659)) (node (lf 1053944578930204834) (lf 1134999473396219944) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7852498965) (lf 945860935041040404) (lf 7852498965) (lf 7852498965)) (node (lf 8255135803) (lf 828739301008506892) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013707411) (lf 123156241973344) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 138546787516462) (lf 31339638464533) (lf 31339638464533)) (node (lf 138553499295962) (lf 1044957720237375526) (lf 138553499295962) (lf 138553499295962)) (node (lf 3195139) (lf 828743700665794580) (lf 3195139) (lf 3195139))) (node (node (lf 12550627475) (lf 1134986279256981520) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504349) (lf 1135043453861691468) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986798663) (lf 115455096930364) (lf 7986798663) (lf 7986798663)) (node (lf 3342661) (lf 115454224498724) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 878300893047848976) (lf 990902974870536252) (lf 1409392645)) (node (lf 30239724199943) (lf 1116978477548355612) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535523139655) (lf 122604942229516) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028083) (lf 1099005867393450088) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 42333143965709) (lf 113262784528430) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611226252) (lf 94565516623916) (lf 11611226252) (lf 11611226252)) (node (lf 1761433) (lf 105015708942372) (lf 1761433) (lf 1761433)) (node (lf 114852675792889672658288700) (lf 7453313345080875483148) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86321931657349) (lf 702640711807500304) (lf 86321931657349) (lf 86321931657349)) (node (lf 134152768102548) (lf 8043744285419708792884) (lf 134152768102548) (lf 134152768102548)) (node (lf 12987084341976450695248) (lf 1044940128319766570) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3424537) (lf 7748524305053594992660) (lf 3424537) (lf 3424537))) (node (node (lf 121506572230797) (lf 774702701878804504) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 9298167937122211463254) (lf 1597507) (lf 1597507)) (node (lf 13282196222757368004648) (lf 122608700489796) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3244369) (lf 1044926379994873894) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4764803079) (lf 878304192119652376) (lf 8560235113882099269700) (lf 4764803079)) (node (lf 31338833174537) (lf 8265105201110486532124) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750412305) (lf 1004423672578670604) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130803) (lf 1044909887320260616) (lf 16712130803) (lf 16712130803))) (node (node (lf 774704907479523460) (lf 113262784528438) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7583670289) (lf 1116987273641852972) (lf 7583670289) (lf 7583670289)) (node (lf 138003407855819) (lf 115455096930340) (lf 138003407855819) (lf 138003407855819)) (node (lf 14093889000144529899614) (lf 8117450174931155845132) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 10268893331) (lf 79172353769488) (lf 10268893331) (lf 10268893331)) (node (lf 31339638497305) (lf 1008926169741606966) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925349) (lf 990889780932476978) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 91264834125860) (lf 3326245) (lf 3326245))) (node (node (lf 778263) (lf 9150395792063801491480) (lf 778263) (lf 778263)) (node (lf 12027664488512300269574) (lf 630578720997998600) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925323) (lf 108864469598278) (lf 1925323) (lf 1925323)) (node (lf 3375457) (lf 1098971775351881770) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740061023700435124228) (lf 837759151358033948) (lf 1098993765584617552) (lf 9740061023700435124228)) (node (lf 128105521160329) (lf 810740295527727144) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410953375891) (lf 860288693830090772) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130793) (lf 8117450172732132589576) (lf 16712130793) (lf 16712130793))) (node (node (lf 5435957257) (lf 13087146060) (lf 5435957257) (lf 5435957257)) (node (lf 1089970077883973778) (lf 117653516156974) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 51133398229021) (lf 105014501015590) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105473) (lf 990873288056274964) (lf 2105473) (lf 2105473))) (node (node (lf 88520954912905) (lf 1008885487811264528) (lf 88520954912905) (lf 88520954912905)) (node (lf 33539064487963) (lf 1117005965339246668) (lf 33539064487963) (lf 33539064487963)) (node (lf 7047258181) (lf 945860937456959544) (lf 7047258181) (lf 7047258181)) (node (lf 3506487) (lf 101160438923300) (lf 3506487) (lf 3506487))) (node (node (lf 8191210140627507527822) (lf 9298122867041077215256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613961) (lf 882780300131205128) (lf 1613961) (lf 1613961)) (node (lf 7449731119) (lf 1004418179181199434) (lf 7449731119) (lf 7449731119)) (node (lf 3285391) (lf 9003001997752602951730) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1044936275599687736) (lf 1597575)) (node (lf 352291) (lf 837755296490569756) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 666609717040283660) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 1044957723190165586) (lf 16846315731) (lf 16846315731))) (node (node (lf 9597722763) (lf 107213658914856) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 1008898683024703528) (lf 1417261) (lf 1417261)) (node (lf 12618104422856248672278) (lf 1004423673115541524) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 76971182948364) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 136352529055856) (lf 14161436819) (lf 14161436819)) (node (lf 64325524299813) (lf 98963563135028) (lf 64325524299813) (lf 64325524299813)) (node (lf 138553297944732) (lf 860285396771553322) (lf 138553297944732) (lf 138553297944732)) (node (lf 3178761) (lf 882786895388966932) (lf 3178761) (lf 3178761))) (node (node (lf 14698373275) (lf 702645108377616408) (lf 14698373275) (lf 14698373275)) (node (lf 4094074909) (lf 9298122896727891165262) (lf 4094074909) (lf 4094074909)) (node (lf 15638257863) (lf 122610311200828) (lf 15638257863) (lf 15638257863)) (node (lf 3260743) (lf 990907372917112868) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630683653) (lf 963877532305375248) (lf 134148203872316) (lf 4630683653)) (node (lf 126455112851618) (lf 9150422815860589019164) (lf 126455112851618) (lf 126455112851618)) (node (lf 131405532717255) (lf 891817738975625228) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028021) (lf 630578718649188360) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 81000834017453136196747268) (lf 119859854393390) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11142328842320922066958) (lf 9150422824656682041388) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 2039961) (lf 107764957872164) (lf 2039961) (lf 2039961)) (node (lf 16980599005) (lf 8560117989505461846028) (lf 16980599005) (lf 16980599005))) (node (node (lf 6641530511650192507012) (lf 756683905322778640) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11437512781245968597014) (lf 981883682330198068) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 12987084341976450596896) (lf 860288695843356722) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3440925) (lf 8117477200926966628372) (lf 3440925) (lf 3440925))) (node (node (lf 720662262378037388) (lf 774702706307989528) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 680003) (lf 9150593986731289870426) (lf 680003) (lf 680003)) (node (lf 15638257833) (lf 990899682979577924) (lf 15638257833) (lf 15638257833)) (node (lf 3490133) (lf 945847186716491814) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11208302727) (lf 963859940656201752) (lf 990900775847329862) (lf 11208302727)) (node (lf 2751766537) (lf 1008892085954936860) (lf 2751766537) (lf 2751766537)) (node (lf 62127843418129) (lf 1098983321835044876) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577781975) (lf 8117315064743311228936) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301985295) (lf 107214866579514) (lf 5301985295) (lf 5301985295)) (node (lf 925713) (lf 98961147199534) (lf 925713) (lf 925713)) (node (lf 9224371956933029675162) (lf 122610311200804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 8117477196528920117260) (lf 2105567) (lf 2105567))) (node (node (lf 14429642887) (lf 810727102864588816) (lf 14429642887) (lf 14429642887)) (node (lf 8120639513) (lf 1135009369000869946) (lf 8120639513) (lf 8120639513)) (node (lf 1925351) (lf 1098976173398679602) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 93462515236900) (lf 3309863) (lf 3309863))) (node (node (lf 1319055) (lf 837753101091291160) (lf 1319055) (lf 1319055)) (node (lf 13893165191) (lf 1004384089891045384) (lf 13893165191) (lf 13893165191)) (node (lf 16980467885) (lf 1004418178912763974) (lf 16980467885) (lf 16980467885)) (node (lf 3490145) (lf 828760193340211250) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9731907719) (lf 963877533110681628) (lf 9003056058540317540434) (lf 9731907719)) (node (lf 1044936279962468488) (lf 7896017203845363302440) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 981902380672499858) (lf 122605479100436) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17249018101) (lf 8117513223126915891208) (lf 17249018101) (lf 17249018101))) (node (node (lf 720655664502898824) (lf 981897981551394894) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33538930286643) (lf 136347495530542) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510321693) (lf 1004410480183771174) (lf 6510321693) (lf 6510321693)) (node (lf 8658034801) (lf 7231871355800711905300) (lf 8658034801) (lf 8658034801))) (node (node (lf 12416393365) (lf 8043708236831480463376) (lf 12416393365) (lf 12416393365)) (node (lf 11585104750433446281242) (lf 117655261069388) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6778560549) (lf 1044940129259290680) (lf 6778560549) (lf 6778560549)) (node (lf 3277117) (lf 108856349261860) (lf 3277117) (lf 3277117))) (node (node (lf 270365) (lf 756690502392545308) (lf 270365) (lf 270365)) (node (lf 1663051) (lf 909832137216704520) (lf 1663051) (lf 1663051)) (node (lf 7584211049) (lf 1044946171204460618) (lf 7584211049) (lf 7584211049)) (node (lf 3277173) (lf 909828284765143096) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 1098979471933276216) (lf 155653)) (node (lf 270353) (lf 756690506821730332) (lf 270353) (lf 270353)) (node (lf 58829174300683) (lf 945830694914506760) (lf 58829174300683) (lf 58829174300683)) (node (lf 1990771) (lf 122609640030288) (lf 1990771) (lf 1990771))) (node (node (lf 11342520453) (lf 1135014318951071772) (lf 11342520453) (lf 11342520453)) (node (lf 90067113590792198824411146) (lf 1008898681950617640) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7852499027) (lf 891794096455729172) (lf 7852499027) (lf 7852499027)) (node (lf 141303956185273) (lf 666609714691473420) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 87970662154376) (lf 981902379597906006) (lf 87970662154376) (lf 87970662154376)) (node (lf 64325524299827) (lf 117655261069358) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241755165) (lf 105014501179430) (lf 6241755165) (lf 6241755165)) (node (lf 1056865) (lf 801722102901522452) (lf 1056865) (lf 1056865))) (node (node (lf 3959660571) (lf 963849492611383312) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998078618) (lf 1117012562409111628) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876165) (lf 122608700391484) (lf 1876165) (lf 1876165)) (node (lf 3506497) (lf 134148203708452) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 119859854393379) (lf 891820483057057852) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 1134992876326207516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 42336231399437) (lf 860278797688422412) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121131123) (lf 1044956066809110620) (lf 8121131123) (lf 8121131123))) (node (node (lf 13624270987) (lf 107214463729710) (lf 13624270987) (lf 13624270987)) (node (lf 24741897609229) (lf 94563100639276) (lf 24741897609229) (lf 24741897609229)) (node (lf 16577650887) (lf 1098959680724262932) (lf 16577650887) (lf 16577650887)) (node (lf 16846250171) (lf 765688907835981836) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946361877) (lf 684626311821590544) (lf 1946361877) (lf 1946361877)) (node (lf 134702591025331) (lf 927840484519936052) (lf 134702591025331) (lf 134702591025331)) (node (lf 778327) (lf 891817740988891178) (lf 778327) (lf 778327)) (node (lf 3522827) (lf 990873288056471572) (lf 3522827) (lf 3522827))) (node (node (lf 85835946946058649289785356) (lf 756688303369289752) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570810909) (lf 1117005965339525198) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781927) (lf 891820491177246788) (lf 16577781927) (lf 16577781927)) (node (lf 3244363) (lf 9002812839971183280166) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000375941) (lf 107212048302096) (lf 909834882237677636) (lf 10000375941)) (node (lf 2751782949) (lf 1008892084881031196) (lf 2751782949) (lf 2751782949)) (node (lf 1071978770998050958) (lf 1004413776973873164) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1117027414004498612) (lf 7748299118475156291592) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 95117487743109) (lf 136350381572142) (lf 95117487743109) (lf 95117487743109)) (node (lf 925743) (lf 94565516804140) (lf 925743) (lf 925743)) (node (lf 104575551798932480008470554) (lf 122608834625572) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153060609606975708) (lf 76971183144972) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 810733705035423876) (lf 810727101253926928) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 3825655849) (lf 123151745384502) (lf 3825655849) (lf 3825655849)) (node (lf 876647) (lf 882803389875388466) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 8117513229723985657876) (lf 3490079) (lf 3490079))) (node (node (lf 990879889489035404) (lf 83567984361496) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1613893) (lf 12818571324) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425576) (lf 1044957722250641476) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3539287) (lf 828755793951522858) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13355901063) (lf 107212585173016) (lf 945866977925791818) (lf 13355901063)) (node (lf 3825541129) (lf 774711498508697640) (lf 3825541129) (lf 3825541129)) (node (lf 12396716473473078771728) (lf 122605478903828) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13872528070710259515448) (lf 828737103596027912) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892706439) (lf 1135014320964337722) (lf 13892706439) (lf 13892706439)) (node (lf 92487031319405306755432466) (lf 113254932594734) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332555817037) (lf 134155384815652) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056383) (lf 9002956940865608237068) (lf 2056383) (lf 2056383))) (node (node (lf 10330428900450345598996) (lf 79172353835024) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 101716906541208) (lf 9150566947541339553850) (lf 101716906541208) (lf 101716906541208)) (node (lf 1925315) (lf 882810542673657912) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 828760191729549348) (lf 3162419) (lf 3162419))) (node (node (lf 1564827) (lf 1116976278525280280) (lf 1564827) (lf 1564827)) (node (lf 1630405) (lf 1004393985495842824) (lf 1630405) (lf 1630405)) (node (lf 16913350828) (lf 1044943972181205062) (lf 16913350828) (lf 16913350828)) (node (lf 3228003) (lf 882803388868755506) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 8117450199120411656248) (lf 1106053)) (node (lf 10805813393) (lf 774704901438930972) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385788735498) (lf 1004423672310235144) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7718199347) (lf 134153237332048) (lf 7718199347) (lf 7718199347))) (node (node (lf 11342651529) (lf 810740302842593320) (lf 11342651529) (lf 11342651529)) (node (lf 102815948431499) (lf 927833887450169384) (lf 102815948431499) (lf 102815948431499)) (node (lf 7852417045) (lf 1004413777510744084) (lf 7852417045) (lf 7852417045)) (node (lf 8389615707) (lf 7748299120674179547148) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570453523) (lf 1008926176385433690) (lf 5570453523) (lf 5570453523)) (node (lf 33538930286629) (lf 1117015860944044078) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709890977949) (lf 990883183862710310) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304157634784) (lf 7231952420594004721684) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 10537361547) (lf 1008885488885170192) (lf 10537361547) (lf 10537361547)) (node (lf 4094124077) (lf 1135030259721961548) (lf 4094124077) (lf 4094124077)) (node (lf 7047274567) (lf 111057050353724) (lf 7047274567) (lf 7047274567)) (node (lf 3195205) (lf 990899676335603748) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 774708755769425936) (lf 1098986069003108412) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 8264952078723155656732) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 51132727140365) (lf 860288693293219852) (lf 51132727140365) (lf 51132727140365)) (node (lf 8121131061) (lf 1099000919389798492) (lf 8121131061) (lf 8121131061))) (node (node (lf 1155085) (lf 107214866432046) (lf 1155085) (lf 1155085)) (node (lf 4094009357) (lf 6862999537914772619308) (lf 4094009357) (lf 4094009357)) (node (lf 16711950551) (lf 105014769303588) (lf 16711950551) (lf 16711950551)) (node (lf 68727732084797) (lf 828739301277106188) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 86321931657363) (lf 9150269686876188377104) (lf 86321931657363) (lf 86321931657363)) (node (lf 134152768102578) (lf 1135006070465986612) (lf 134152768102578) (lf 134152768102578)) (node (lf 1827031) (lf 945849386612178986) (lf 1827031) (lf 1827031)) (node (lf 3293461) (lf 8117450179329202356244) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736230924) (lf 8264898033328603856920) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499745) (lf 9298140915524447191126) (lf 499745) (lf 499745)) (node (lf 66528037642343) (lf 909834883244310596) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490127) (lf 882796790993616934) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1105927) (lf 107212584632344) (lf 990899676335702084) (lf 1105927)) (node (lf 3825541159) (lf 8265069172313467502620) (lf 3825541159) (lf 3825541159)) (node (lf 62127843434573) (lf 1004418175020449804) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147479) (lf 74770817515528) (lf 8121147479) (lf 8121147479))) (node (node (lf 774698310208405636) (lf 1008913530995081268) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583670313) (lf 963864885774172204) (lf 7583670313) (lf 7583670313)) (node (lf 138003542139091) (lf 12818448420) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007711) (lf 7453367388276404027404) (lf 1007711) (lf 1007711))) (node (node (lf 5838675991) (lf 963849490866225168) (lf 5838675991) (lf 5838675991)) (node (lf 3825639465) (lf 981902372551442486) (lf 3825639465) (lf 3825639465)) (node (lf 942187) (lf 909832140035276850) (lf 942187) (lf 942187)) (node (lf 3227941) (lf 9003056024455457079316) (lf 3227941) (lf 3227941))) (node (node (lf 221207) (lf 810731500911099928) (lf 221207) (lf 221207)) (node (lf 125357547602052) (lf 127556167467103) (lf 125357547602052) (lf 125357547602052)) (node (lf 13355992209000575352874) (lf 909835989198389318) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3473755) (lf 93463857561642) (lf 3473755) (lf 3473755)))) (node (node (node (lf 22541666230281) (lf 774708756574732316) (lf 9002956974950468698186) (lf 22541666230281)) (node (lf 101716168335497) (lf 92364077383720) (lf 101716168335497) (lf 101716168335497)) (node (lf 63228026216531) (lf 1004396185324437524) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905775554793) (lf 74772159889416) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1140957193) (lf 123156241842252) (lf 1140957193) (lf 1140957193)) (node (lf 133603213598867) (lf 927843783054671918) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389369947) (lf 1004400584578973734) (lf 8389369947) (lf 8389369947)) (node (lf 1958111) (lf 882786895388770324) (lf 1958111) (lf 1958111))) (node (node (lf 84122774184073) (lf 927820693310636048) (lf 84122774184073) (lf 84122774184073)) (node (lf 136351858360472) (lf 981897974504865868) (lf 136351858360472) (lf 136351858360472)) (node (lf 8929278100447367282850) (lf 1004411580903374904) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424565) (lf 1098976173398310948) (lf 3424565) (lf 3424565))) (node (node (lf 1826967) (lf 8043744270026546003992) (lf 1826967) (lf 1826967)) (node (lf 1630345) (lf 1004403881100640264) (lf 1630345) (lf 1630345)) (node (lf 7584211023) (lf 111063492853834) (lf 7584211023) (lf 7584211023)) (node (lf 3309929) (lf 990889780731052082) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 8117477220718175928376) (lf 1597573)) (node (lf 15100813457) (lf 9150359765465805717532) (lf 15100813457) (lf 15100813457)) (node (lf 981897982089117834) (lf 1098953083654496264) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662515) (lf 1004423677276291154) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033271307) (lf 963877533915988008) (lf 5033271307) (lf 5033271307)) (node (lf 1053936882281627786) (lf 8265069178910537269288) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7852302357) (lf 945837291984273428) (lf 7852302357) (lf 7852302357)) (node (lf 114248065300118170422165562) (lf 76969840771084) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 14161191059) (lf 123158389456992) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864357) (lf 837768490630168628) (lf 64325255864357) (lf 64325255864357)) (node (lf 123160135155868) (lf 1098983323579875366) (lf 123160135155868) (lf 123160135155868)) (node (lf 3219847) (lf 7748461254658811691028) (lf 3219847) (lf 3219847))) (node (node (lf 14698111123) (lf 6198808653873847435288) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860077) (lf 8043744299713359953998) (lf 68723570860077) (lf 68723570860077)) (node (lf 6912794663) (lf 122609640030268) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 120952453726244) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 107212047826960) (lf 1098989367538040892) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 837755297698627612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 61028331806795) (lf 882810539720867852) (lf 61028331806795) (lf 61028331806795)) (node (lf 136905641320629) (lf 5460866824533992112136) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 42334217707533) (lf 117658683621422) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154468903) (lf 1116987273641377836) (lf 3154468903) (lf 3154468903)) (node (lf 16711868569) (lf 122607894986788) (lf 16711868569) (lf 16711868569)) (node (lf 14020102025499227422780) (lf 828739302619283468) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 99516339658901) (lf 8043483056850111528976) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772796967) (lf 8265105214304626065460) (lf 31339772796967) (lf 31339772796967)) (node (lf 12986944728738600452128) (lf 1044928579018416170) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3490073) (lf 9002902902068126203924) (lf 3490073) (lf 3490073))) (node (node (lf 88521223348365) (lf 6641602569237720039448) (lf 88521223348365) (lf 88521223348365)) (node (lf 565315) (lf 1117010363386036310) (lf 565315) (lf 565315)) (node (lf 13282196226605860028456) (lf 945863686705791044) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3293521) (lf 1098969576328626214) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4765048839) (lf 89620398833688) (lf 9002956971651933814852) (lf 4765048839)) (node (lf 57728185999399) (lf 9150548916650155622428) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843434513) (lf 1044940126306500620) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130791) (lf 6789149491433807593480) (lf 16712130791) (lf 16712130791))) (node (node (lf 1171471) (lf 123158389325878) (lf 1171471) (lf 1171471)) (node (lf 335889) (lf 9298276000423524368428) (lf 335889) (lf 335889)) (node (lf 120410684874907) (lf 122609640030244) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 9002893890470824935436) (lf 2105595) (lf 2105595))) (node (node (lf 10268893319) (lf 1116971880478523408) (lf 10268893319) (lf 10268893319)) (node (lf 66524279119897) (lf 136347495825462) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990885) (lf 1004423675128807474) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 990883183660941348) (lf 3162407) (lf 3162407))) (node (node (lf 10551960966120767406094) (lf 83567984427032) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 12027736546106338197510) (lf 1004379691844468744) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925291) (lf 122608834707526) (lf 1925291) (lf 1925291)) (node (lf 3408225) (lf 882798990822244394) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740061028098481635332) (lf 89620667269148) (lf 1044956066809086032) (lf 9740061028098481635332)) (node (lf 101166412513416) (lf 6862999535715749363752) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092909203) (lf 828743701672427540) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775456441) (lf 9002893888271801679880) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5436088337) (lf 136350381572172) (lf 5436088337) (lf 5436088337)) (node (lf 8929061900174174208146) (lf 119852807847982) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725718605853) (lf 122606687060006) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 1098959680723779604) (lf 8658067577) (lf 8658067577))) (node (node (lf 10805780629) (lf 79172354015248) (lf 10805780629) (lf 10805780629)) (node (lf 33539064422427) (lf 1135020364117164108) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047258149) (lf 1004418177973239864) (lf 7047258149) (lf 7047258149)) (node (lf 3522871) (lf 1044936275599491108) (lf 3522871) (lf 3522871))) (node (node (lf 1318945) (lf 8265123213309972791320) (lf 1318945) (lf 1318945)) (node (lf 15637979273) (lf 1004410478170505224) (lf 15637979273) (lf 15637979273)) (node (lf 16040943823) (lf 990902975072010314) (lf 16040943823) (lf 16040943823)) (node (lf 3441009) (lf 9003056040948131495986) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1098979471933440056) (lf 1204363)) (node (lf 417827) (lf 85767007617052) (lf 417827) (lf 417827)) (node (lf 44535388921925) (lf 1004384090159480844) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846315699) (lf 1098993770618060882) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403029131) (lf 94568939175980) (lf 10403029131) (lf 10403029131)) (node (lf 3020251173) (lf 9298167911833444024360) (lf 3020251173) (lf 3020251173)) (node (lf 12618104422856248573974) (lf 1044940126843371540) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980598971) (lf 990868890009763852) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 5756068777307456864272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325524299797) (lf 1116991671687888948) (lf 64325524299797) (lf 64325524299797)) (node (lf 138553499295900) (lf 860288695306485802) (lf 138553499295900) (lf 138553499295900)) (node (lf 3211529) (lf 891794094777925652) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 8264843990133075312664) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 8265123242996786741326) (lf 8389107765) (lf 8389107765)) (node (lf 15638257831) (lf 127556167467068) (lf 15638257831) (lf 15638257831)) (node (lf 3293511) (lf 1098993765584617508) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 981891930814890000) (lf 990907372917112892) (lf 4630814725)) (node (lf 1035920284480454790) (lf 9297996768450533867548) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 113813078204559) (lf 891789698409218060) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641205941) (lf 666607514057605128) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 86321394720907) (lf 123156241842222) (lf 86321394720907) (lf 86321394720907)) (node (lf 385069) (lf 927836086473424940) (lf 385069) (lf 385069)) (node (lf 136354475983000) (lf 107758515421220) (lf 136354475983000) (lf 136354475983000)) (node (lf 17249050869) (lf 9002839847275296391180) (lf 17249050869) (lf 17249050869))) (node (node (lf 702645114753925252) (lf 6641584550441164013584) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1515577) (lf 9298140896832749518900) (lf 1515577) (lf 1515577)) (node (lf 17248821469) (lf 1004403883919212594) (lf 17248821469) (lf 17248821469)) (node (lf 3490077) (lf 9002920916466635718676) (lf 3490077) (lf 3490077))) (node (node (lf 8117288054694580748428) (lf 9150359763266782461976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 1117015860944175200) (lf 1614019) (lf 1614019)) (node (lf 16712016101) (lf 990899676537126980) (lf 16712016101) (lf 16712016101)) (node (lf 3359063) (lf 990883183661285414) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355786375) (lf 963877532842246168) (lf 1098987168514834502) (lf 13355786375)) (node (lf 7046766629) (lf 9298167905236374257692) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192721) (lf 1098955282677751820) (lf 62128917192721) (lf 62128917192721)) (node (lf 1117028513516142806) (lf 8560036922513145774088) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 9731956875) (lf 927848738104918074) (lf 9731956875) (lf 9731956875)) (node (lf 11216124825265393434640) (lf 98963563118638) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 9224371956933029609626) (lf 127556167467044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 945832893065330700) (lf 2105535) (lf 2105535))) (node (node (lf 963853893275631750) (lf 8264952072126085890064) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 66524279021593) (lf 8265069188806141919290) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990887) (lf 1099000916571226162) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 882798990016725028) (lf 3162411) (lf 3162411))) (node (node (lf 1564833) (lf 927825091357147160) (lf 1564833) (lf 1564833)) (node (lf 14430036103) (lf 105012487553032) (lf 14430036103) (lf 14430036103)) (node (lf 16980418733) (lf 990900782491205702) (lf 16980418733) (lf 16980418733)) (node (lf 3514795) (lf 9002839868166017318962) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001325703) (lf 981891931620196380) (lf 92919001325703) (lf 92919001325703)) (node (lf 1044936279962468488) (lf 8264952085320225423400) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1089988771729391762) (lf 882810540257738772) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712114409) (lf 9002956938666584981512) (lf 16712114409) (lf 16712114409))) (node (node (lf 720655664502898824) (lf 1008919577168183374) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339638579237) (lf 138546787221550) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725987057741) (lf 891817740720455718) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658034785) (lf 7748380189865518874644) (lf 8658034785) (lf 8658034785))) (node (node (lf 12416458905) (lf 8265069165716397735952) (lf 12416458905) (lf 12416458905)) (node (lf 11585104750433446215706) (lf 1117010363385823308) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1908965) (lf 1098983324787834936) (lf 1908965) (lf 1908965)) (node (lf 3350935) (lf 111055640952868) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 6641584557038233780252) (lf 6509830173) (lf 6509830173)) (node (lf 50033081294923) (lf 909801897895477256) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211025) (lf 1044957722653294666) (lf 7584211025) (lf 7584211025)) (node (lf 3252619) (lf 101160438956088) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155655) (lf 3506553) (lf 7453367412465659838520) (lf 155655)) (node (lf 6509830161) (lf 9297915703657241051164) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385855918146) (lf 1004418174752014344) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7852679251) (lf 120959097602128) (lf 7852679251) (lf 7852679251))) (node (node (lf 92919001391241) (lf 774711505823563816) (lf 92919001391241) (lf 92919001391241)) (node (lf 90068884532267570048622626) (lf 1116985074618122280) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 6241804309) (lf 1004411578487455764) (lf 6241804309) (lf 6241804309)) (node (lf 17249018041) (lf 7231790286609372577804) (lf 17249018041) (lf 17249018041))) (node (node (lf 1204243) (lf 1008923975214694486) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 1008926169741606958) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389369885) (lf 945860936248999974) (lf 8389369885) (lf 8389369885)) (node (lf 17249050873) (lf 7748434233061047418900) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107144219) (lf 9150548910053085855760) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998013082) (lf 1135026961187029068) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443547845) (lf 108864469516348) (lf 16443547845) (lf 16443547845)) (node (lf 3522881) (lf 909834881834975268) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 878285499884830736) (lf 909834881834975292) (lf 7158066364012550996100)) (node (lf 88255274414894044227608610) (lf 810733698457960476) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 51132458688525) (lf 1004393985764278284) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389599349) (lf 1044957723861254236) (lf 8389599349) (lf 8389599349))) (node (node (lf 11476885643) (lf 10939187246) (lf 11476885643) (lf 11476885643)) (node (lf 33538124898317) (lf 1008900880973807660) (lf 33538124898317) (lf 33538124898317)) (node (lf 16577650839) (lf 1099000914557960212) (lf 16577650839) (lf 16577650839)) (node (lf 16846119099) (lf 8117333081340843999244) (lf 16846119099) (lf 16846119099))) (node (node (lf 3556974613) (lf 684626313297985552) (lf 3556974613) (lf 3556974613)) (node (lf 134702322573461) (lf 981883680853688372) (lf 134702322573461) (lf 134702322573461)) (node (lf 778319) (lf 1004411579963850794) (lf 778319) (lf 778319)) (node (lf 3244301) (lf 1098959680723976212) (lf 3244301) (lf 3244301))) (node (node (lf 85837127537679366701088780) (lf 6641584554839210524696) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 95509714816837451367415836) (lf 8265123247394833252438) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15503777959) (lf 891820484734795844) (lf 15503777959) (lf 15503777959)) (node (lf 3359055) (lf 828753594928267302) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221601413) (lf 878287699444989976) (lf 8117477227315245695044) (lf 13221601413)) (node (lf 31338833174565) (lf 85769423781916) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998018190) (lf 122604942393356) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135041812513980596) (lf 9002677715489687502856) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 95118293082253) (lf 136352529055790) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583686673) (lf 8265069181109560524844) (lf 7583686673) (lf 7583686673)) (node (lf 104576584825608357357961242) (lf 111063492804644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056887) (lf 945832893065166860) (lf 1056887) (lf 1056887))) (node (node (lf 1237015) (lf 79168461455376) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 7516815414) (lf 3825655833) (lf 3825655833)) (node (lf 942183) (lf 1004410480989077554) (lf 942183) (lf 942183)) (node (lf 3522847) (lf 8560235087493820203028) (lf 3522847) (lf 3522847))) (node (node (lf 270359) (lf 83570400280600) (lf 270359) (lf 270359)) (node (lf 6778626117) (lf 107764958093380) (lf 6778626117) (lf 6778626117)) (node (lf 1925227) (lf 1098986074036666436) (lf 1925227) (lf 1925227)) (node (lf 3359067) (lf 882798990016872490) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13356032135) (lf 1116999920173121560) (lf 990902974870585418) (lf 13356032135)) (node (lf 7046897705) (lf 774711502401011752) (lf 7046897705) (lf 7046897705)) (node (lf 1728595) (lf 860278798225293332) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164280) (lf 8560117987306438590472) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 927820697673220230) (lf 113262784528460) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 102816485367955) (lf 7516635182) (lf 102816485367955) (lf 102816485367955)) (node (lf 68725987057755) (lf 860280998456541222) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 801722100888141844) (lf 2023663) (lf 2023663))) (node (node (lf 10330428896601853558792) (lf 1116971880478588944) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 136351858458792) (lf 9298167921729048674362) (lf 136351858458792) (lf 136351858458792)) (node (lf 1925283) (lf 882806688410271800) (lf 1925283) (lf 1925283)) (node (lf 3195187) (lf 97860561813540) (lf 3195187) (lf 3195187))) (node (node (lf 1826971) (lf 7896134288639582126104) (lf 1826971) (lf 1826971)) (node (lf 15637995717) (lf 860280996443275272) (lf 15637995717) (lf 15637995717)) (node (lf 138554170441900) (lf 1098987173548294214) (lf 138554170441900) (lf 138554170441900)) (node (lf 3342691) (lf 9002893911361545863218) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138821) (lf 3244411) (lf 8560172056890246201400) (lf 1138821)) (node (lf 15100813469) (lf 6862963500321660567580) (lf 15100813469) (lf 15100813469)) (node (lf 129207314800843) (lf 1044940126038065160) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577896691) (lf 134155384815696) (lf 16577896691) (lf 16577896691))) (node (node (lf 6198790635083801870468) (lf 878300894658461736) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167038635) (lf 1008898681950797864) (lf 129205167038635) (lf 129205167038635)) (node (lf 7852499013) (lf 105013293219860) (lf 7852499013) (lf 7852499013)) (node (lf 8389615675) (lf 9002677717688710758412) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659219) (lf 119859854573658) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286613) (lf 1135030259721961518) (lf 33538930286613) (lf 33538930286613)) (node (lf 139103053766813) (lf 1004423674323501094) (lf 139103053766813) (lf 139103053766813)) (node (lf 3162371) (lf 7305739396888977145876) (lf 3162371) (lf 3162371))) (node (node (lf 12550643867) (lf 9150593946049359642640) (lf 12550643867) (lf 12550643867)) (node (lf 4094124061) (lf 136347495825484) (lf 4094124061) (lf 4094124061)) (node (lf 7047274535) (lf 122609103093820) (lf 7047274535) (lf 7047274535)) (node (lf 3227973) (lf 1098986069003108388) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483101701) (lf 89619861717008) (lf 108857020432444) (lf 2483101701)) (node (lf 1368103) (lf 810733702350274588) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 1004403881369075724) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389566517) (lf 1099005865245966440) (lf 8389566517) (lf 8389566517))) (node (node (lf 42332338626571) (lf 10939367470) (lf 42332338626571) (lf 42332338626571)) (node (lf 33538124849165) (lf 810742498443296812) (lf 33538124849165) (lf 33538124849165)) (node (lf 15101255833) (lf 105015306240036) (lf 15101255833) (lf 15101255833)) (node (lf 14020102025499227619420) (lf 7231952416195958210572) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 99516071190675) (lf 702640709794234384) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296319124) (lf 8265069185507607035956) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827023) (lf 990896932791222314) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 8560172037099036901396) (lf 3375385) (lf 3375385))) (node (node (lf 86322065875085) (lf 756688307798474776) (lf 86322065875085) (lf 86322065875085)) (node (lf 1056829) (lf 1008923971792142422) (lf 1056829) (lf 1056829)) (node (lf 66528037642341) (lf 1004413780731969604) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178833) (lf 909818389160493094) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1543577607) (lf 810737553325326360) (lf 1098986069003206724) (lf 1543577607)) (node (lf 2751782921) (lf 927827292662120476) (lf 2751782921) (lf 2751782921)) (node (lf 44535523155985) (lf 990896930777956364) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121147447) (lf 74772159692808) (lf 8121147447) (lf 8121147447))) (node (node (lf 774704907479523466) (lf 10939367478) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 368657) (lf 1008900882047959084) (lf 368657) (lf 368657)) (node (lf 138003542139083) (lf 14965932068) (lf 138003542139083) (lf 138003542139083)) (node (lf 974959) (lf 882782498147827724) (lf 974959) (lf 974959))) (node (node (lf 5838659603) (lf 981863889644142608) (lf 5838659603) (lf 5838659603)) (node (lf 3825639449) (lf 1008923970718318646) (lf 3825639449) (lf 3825639449)) (node (lf 106994141370981130044981282) (lf 945860937054306354) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 828753594659684388) (lf 3260709) (lf 3260709))) (node (node (lf 778267) (lf 7600869289869380583448) (lf 778267) (lf 778267)) (node (lf 1630279) (lf 134153237332063) (lf 1630279) (lf 1630279)) (node (lf 1958123) (lf 909835982755938374) (lf 1958123) (lf 1958123)) (node (lf 3490139) (lf 990885382684377130) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79790579942186610048679940) (lf 89620667023388) (lf 9003002010946742485066) (lf 79790579942186610048679940)) (node (lf 128105521160359) (lf 1008898681950552104) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438020456222074355730) (lf 860285395295158292) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130805) (lf 1044909887320457224) (lf 16712130805) (lf 16712130805))) (node (node (lf 44531361882121) (lf 123158389325900) (lf 44531361882121) (lf 44531361882121)) (node (lf 837768498751226002) (lf 102262098051118) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6241869853) (lf 860288695038050342) (lf 6241869853) (lf 6241869853)) (node (lf 1958079) (lf 81369229459476) (lf 1958079) (lf 1958079))) (node (node (lf 10268893333) (lf 963849490866470928) (lf 10268893333) (lf 10268893333)) (node (lf 1116994424494424216) (lf 1008919572671742028) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1876069) (lf 105015709139000) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 101159096746020) (lf 3359031) (lf 3359031))) (node (node (lf 1564815) (lf 8265105198911463276568) (lf 1564815) (lf 1564815)) (node (lf 15637995657) (lf 105012487749640) (lf 15637995657) (lf 15637995657)) (node (lf 7584210991) (lf 122609103142986) (lf 7584210991) (lf 7584210991)) (node (lf 3342697) (lf 1098976173398556722) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 945857082321141816) (lf 1138823)) (node (lf 303139) (lf 9297933718055750565916) (lf 303139) (lf 303139)) (node (lf 1053955576127045770) (lf 1099000913752653832) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880275) (lf 1044950575089516626) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033517067) (lf 981891932425502760) (lf 5033517067) (lf 5033517067)) (node (lf 8633913990596238000266) (lf 927833889731887144) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1531287651155066948) (lf 1004418175557320724) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 16980599027) (lf 882782497342259212) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013723795) (lf 1117015865977405536) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 98961147215924) (lf 64325255864341) (lf 64325255864341)) (node (lf 1135030266232520860) (lf 1098969576328912934) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3285391) (lf 8560117993903508357140) (lf 3285391) (lf 3285391))) (node (node (lf 12550627467) (lf 6346382606463792283672) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 8265105228598277226574) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040927463) (lf 120959097602108) (lf 16040927463) (lf 16040927463)) (node (lf 3211591) (lf 127550328799268) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 107212048007184) (lf 120952453726268) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 8264979100320919928860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028197556295) (lf 882782499154460684) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664576181) (lf 630578717038575624) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 80999653353768227677749252) (lf 117660831105070) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468879) (lf 1135001672419295276) (lf 3154468879) (lf 3154468879)) (node (lf 2040033) (lf 12818284580) (lf 2040033) (lf 2040033)) (node (lf 14020102025498824769596) (lf 7748461250260765179916) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 99516071190661) (lf 702640714223419408) (lf 99516071190661) (lf 99516071190661)) (node (lf 30239992635415) (lf 963869283820683316) (lf 30239992635415) (lf 30239992635415)) (node (lf 12987084341976450695200) (lf 1098983323848310826) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375389) (lf 909808493958610964) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682645) (lf 774702702415675416) (lf 121506840682645) (lf 121506840682645)) (node (lf 581699) (lf 9298276023513268551766) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 945863680263340100) (lf 16712016103) (lf 16712016103)) (node (lf 3342673) (lf 7748515307749944885286) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9597689991) (lf 107212584878104) (lf 9003002007648207601732) (lf 9597689991)) (node (lf 57727112241161) (lf 8265123215508996046876) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192781) (lf 1044912086343999500) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130775) (lf 747672308961034248) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154255887) (lf 13087146038) (lf 3154255887) (lf 3154255887)) (node (lf 925737) (lf 98959670804526) (lf 925737) (lf 925737)) (node (lf 9224371956933029675210) (lf 120959097602084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 909804095912099852) (lf 2105591) (lf 2105591))) (node (node (lf 14429659287) (lf 1134986279256440848) (lf 14429659287) (lf 14429659287)) (node (lf 3825541145) (lf 102262098198586) (lf 3825541145) (lf 3825541145)) (node (lf 1876163) (lf 1044940128856637490) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 1044926379994693668) (lf 3211559) (lf 3211559))) (node (node (lf 1319067) (lf 83570400346136) (lf 1319067) (lf 1319067)) (node (lf 12027736550504384708614) (lf 860268901815189512) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 945864786217418822) (lf 16040943787) (lf 16040943787)) (node (lf 3440993) (lf 1098971775352045610) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740061028098951421958) (lf 107212853313564) (lf 1098999263142838352) (lf 9740061028098951421958)) (node (lf 127555698237606) (lf 810740297004122152) (lf 127555698237606) (lf 127555698237606)) (node (lf 133605361344659) (lf 1004403881905946644) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130745) (lf 945830694042075144) (lf 16712130745) (lf 16712130745))) (node (node (lf 79724190736521) (lf 138551552344140) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089973376418857106) (lf 123151745384494) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510321741) (lf 882810541465698342) (lf 6510321741) (lf 6510321741)) (node (lf 8658067553) (lf 6789149498030877360148) (lf 8658067553) (lf 8658067553))) (node (node (lf 101715094446217) (lf 1116971880478769168) (lf 101715094446217) (lf 101715094446217)) (node (lf 67624059232299) (lf 981902372551442508) (lf 67624059232299) (lf 67624059232299)) (node (lf 7852564549) (lf 990896933730746424) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 1098979471933243428) (lf 3359035) (lf 3359035))) (node (node (lf 2214830105) (lf 1008889886931681304) (lf 2214830105) (lf 2214830105)) (node (lf 1908873) (lf 891817738707189768) (lf 1908873) (lf 1908873)) (node (lf 16040911055) (lf 1004423676739420234) (lf 16040911055) (lf 16040911055)) (node (lf 3457393) (lf 882806686598266936) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 8117513249515194957880) (lf 1335435)) (node (lf 1368227) (lf 927827290380156956) (lf 1368227) (lf 1368227)) (node (lf 51132727140427) (lf 105012755988492) (lf 51132727140427) (lf 51132727140427)) (node (lf 16309182643) (lf 1098993765584724050) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476770955) (lf 837764099630121004) (lf 11476770955) (lf 11476770955)) (node (lf 4094009387) (lf 810742494416715820) (lf 4094009387) (lf 4094009387)) (node (lf 14430134471) (lf 1044916484390510612) (lf 14430134471) (lf 14430134471)) (node (lf 16846315739) (lf 747674507984289804) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 6198790635077291409424) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 8264979113515059462196) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826911) (lf 105014769451050) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 909808493555843092) (lf 3227913) (lf 3227913))) (node (node (lf 33537050976269) (lf 702645112269930520) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094009373) (lf 1008919573745631310) (lf 4094009373) (lf 4094009373)) (node (lf 16040911047) (lf 134153237332028) (lf 16040911047) (lf 16040911047)) (node (lf 3342663) (lf 1098999263142838308) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 1008895936393117712) (lf 1098993765584617532) (lf 9463472261)) (node (lf 1035920284480454790) (lf 927827290380402716) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131405532684431) (lf 1004411577950584844) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135043461982863588) (lf 6789068426640514777096) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 95117487743115) (lf 123158389325870) (lf 95117487743115) (lf 95117487743115)) (node (lf 385065) (lf 963864884029259820) (lf 385065) (lf 385065)) (node (lf 1794139) (lf 122608700391460) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 882782497342455820) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 810733705035423890) (lf 756683909751963664) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3825655861) (lf 1008905280094470196) (lf 3825655861) (lf 3825655861)) (node (lf 15101304993) (lf 105015306321970) (lf 15101304993) (lf 15101304993)) (node (lf 3522845) (lf 945837291111841812) (lf 3522845) (lf 3522845))) (node (node (lf 990879889489084564) (lf 9297933715856727310360) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630403) (lf 1135030259722092640) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 1004423676336767044) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408215) (lf 1098969576328790054) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208351879) (lf 981891931351760920) (lf 8117513257211776352326) (lf 11208351879)) (node (lf 31338833158153) (lf 1116978477548830748) (lf 31338833158153) (lf 31338833158153)) (node (lf 12396716473473078771788) (lf 1099000914021089292) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2039929) (lf 765686707470549000) (lf 2039929) (lf 2039929))) (node (node (lf 9731956871) (lf 1008913531397734458) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 1116991671687872558) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 127550328922148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 990868890010124300) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 810727105280507920) (lf 1253401) (lf 1253401)) (node (lf 101716973658265) (lf 8043744288718243676218) (lf 101716973658265) (lf 101716973658265)) (node (lf 1892547) (lf 105015708975160) (lf 1892547) (lf 1892547)) (node (lf 3244331) (lf 909820588183601188) (lf 3244331) (lf 3244331))) (node (node (lf 1826977) (lf 963853888912982040) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 74773166325768) (lf 127008023109831) (lf 127008023109831)) (node (lf 16913350884) (lf 990900776048754758) (lf 16913350884) (lf 16913350884)) (node (lf 3539297) (lf 97861904072754) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11342520455) (lf 1008913529384468508) (lf 11342520455) (lf 11342520455)) (node (lf 127555698237576) (lf 810740299420041256) (lf 127555698237576) (lf 127555698237576)) (node (lf 1089990970752647314) (lf 882786897200971796) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905641238713) (lf 9003001974662858768392) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 79724123619464) (lf 1008919579315667022) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864371) (lf 963883575726948398) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555702301) (lf 1004411579695415334) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056889) (lf 9002758786880050085908) (lf 1056889) (lf 1056889))) (node (node (lf 12416393353) (lf 927820695592353808) (lf 12416393353) (lf 12416393353)) (node (lf 102816351084699) (lf 1135024762163740748) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443580645) (lf 1099000916973879352) (lf 16443580645) (lf 16443580645)) (node (lf 3375425) (lf 5369200676) (lf 3375425) (lf 3375425))) (node (node (lf 2214797329) (lf 6862945485923151052828) (lf 2214797329) (lf 2214797329)) (node (lf 58829174317131) (lf 1004413776705437704) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584161873) (lf 1098989367538212938) (lf 7584161873) (lf 7584161873)) (node (lf 3375481) (lf 945857082320977976) (lf 3375481) (lf 3375481)))))))
set_option maxRecDepth 524288 in
private def p27099 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10261dc8408880f0ee4203512f8a4214da299c5210a6514d62908534a23f0ef488f511d8a56447288cc209223143d61d490f4828b14ac0a2423f843e08fa71bc3bd1c6d43de1d490f6a2070f0c88150df840e437a73dc5cb1cf543361e090cca1a7187c86950c187824302862c3c1218942ce1db90b2a123143c84844498a5e1122148c22105210a56110829485270884149512d878238da26bc52b09ad44ae1de83cc88370f0420d441587821052209c3c1082519261118648888714bc22144418a5e1102223c52f088d11e61e1847887130ea41c4438387520e0a1c0c3a9070108ee10f823a8483087c120429784420a5a177c22305dd0bce11182f289030f0c240447b878611ea11cc21f047112a629684a885ef088c17b42f184460bc217ac22305e90a66110829887c70efc1f144178782105a20cc3c1083111fe1e1847e89bf14ac26f44db8a56136a26cc52b09b1137629584dc8a8314a42a0511b877e446a87fc3c321fd071611181c4a25301243b4512782ca44963eb8733900a1cca891c7730f871f743e14771900a1dc2890c05f03e53bfe10881029df73bec77f511f8b0a0f3288ec1990289446e03385a707c51a5e111869d0d2e0bda88cc5210e0a14da865c45721953ede38284fb024a415c39c91189dfb1a6c28786c488fb0f0c23e4efb9df63bf424a8fb69df712342448efaa23307ec1c781850351445e2469050a0a712542469052a22b1bf429284c708d21f1c3e4881d102a1f4c3df8537038e126a889c1fd0fbe06a439fc7890e7d131e0c4869308d2131a888c211030143d634e83829f1b43d47c58eed090e3e3229dc5210a75443e0fe84fb221b148437e85370cc6442e3eb8803900a200a82bc52103fa13ec29b4fc186b20d6c1a489a8957716742e24a879e96415c245907888fb187c23e49d9950e276251dcabb14760e3450a4fb9831a03040dd4eff9dfe3f042458fb8a213329c710848b1b9511f608d847c9d8f3b1c742848b1d7d2aee1cf838f15750e161d48384a20f075c0f08180950f0d5c1a38a86a20b077c0f6818093b327641a289b0a207045423f408f8032023a880c52d0a5212f211fc05b047d43fe295852d08f143f62d285a10de10b8e10e82e2a1f7082c0c050f98786045423e50f78d3a0e1287ad0f51de2120c77950f58922122c7cd50f3878611f2878c58d00a616cc03a90ef8fda1c863e88720a087410c8248433209d43b610f859d04750e1e1d48386a1d70ea434e8386a1d3063c0e050e78dea18a435950e5841a031c08050838ae616ca73fc42d085610848234b1d81e203cc71c49d3a106274c1a3835b1639274e84189d30692272a73dc21b012e0a2a3c8c7d10f211cb63e8872c9ce739ec73f84891ce5423e2d3908ea1c704a40d444458a52038422250e18df20ec286fc5210e02117429c4e3d818e030471e805f004d437621580ef12e5436e3ae87488ecb034c38386f08d0b0efc297852d07c519d633a86850de10a2604b8288820b202c3b240ff820a076c07f50d981c203f286bc56d0c66177a86ad04d0aee41da869c11b0901434638e878ca19f00c41e550cd81421052865c45d08a225b23b0c81d0ec143260ee81ef01f9431e2908539034e1ce63ea8699902a1ce2069c6990d2e15b2067c0cf001e034a11ec21f047943160508416a11f087c84750c38afe19fc2e250c18142106285fc57d217b174c2f150bb8f0a1f6e3ee87daa1731a4c0c4837aa16f14ac1d486a70de1071630f811b05e5070e0e181d7038942d62ba822aa167165402a83d6a1630924857c229215b01cc855c74b0e3b203438e50a980a6057c03a50a78f7a207439750a584c608a2851c25d053a08a20b9c21706360a8c116416d82e605b40f950a18af20c7c11646798cda19e4378509f829a19340b48669213b1cd43ee88068d07052c327833b0cd21dbc40e87fe828b1a6c26d413f828a004409f46738ce61a0c378509b8142174c20b852f088e1b6437090998d8a177a84bc3c10bb202ac20b50958222043c0f94e3d835e06d406081f3021e087c0658027035e06d471e4fdb84460c9c7ed47a18a5e11123cec7d10f391e5640587a08e231c443ca4769877a1da23aec80b0eb91ee63cb87a28e2f1c5c3dc47eb8b1a0f5238ac7150fd51dae38b876a8f2f1c543cb4757901a1d5a3b4c58707991d5640587548ebf1da43fe875ea127163c2d945e9822a050a2f2c15902b6009a0aac5e90aa617920a9c15502a6009a848c69b0322136a847c067047d1926191811305e5190e32485550c8542361a8833f069a2a1a841c351067e0d3c4ec4fdb8226185417942ff85fe420c7ed83052039420e18882fb1fdd0bfe7ef8ffd05fe40ea7ecc1db03c60702114c21704513d967b290831fb14216842908d05f60c347b4508d9fbe0bf47bf5083a1063e1417e8fe29ecb3d9418882fb061a3db2845c8eb08d223a2844c6dd0daa063c1c2508385fe0c547b34fdda106230c16188449fb33f647b2cfdd060a0c6c7b24fdd9eee0c047ee5087858a0b6c4a44fd99ede3f641849004a10b3f6c7b983011ff9420e16282db1061420645882c511e53a0602f8e3d80c607ca4aac2c505b6255271bc047079938d60228142806700cc71a802b005e3a0271ac0331c7a00d471a4033805a00cc01c8e36a0ff15ac2b4807f010a009a83ec2090761) (q (ReplayFast.packedGroup 6 0x47be2c6805307ad47668ec8a7b03d607748f7808d030147c62c69082a3df29ec8ec817904e947ae24f90f8a3b333bc4e991d90cfa47aa8f6c115028147ae13b8a7aa3d3161c8ef51d999de274c36e86eb0d16170c53d4ad787520bc40e291950c2a341c633848d1a2929ee65491d914f62b5a8f3d1dd06cd2b5e53982bf15ad47861f88cf6a3bf010c8954a7ba3ce0d940af833d1952477c32f91e102f61a240bf84b518ce34445f180390aea098c8788a7b0ca20544891d1c1224612728f3d1e119de479425d91dea3cb0d141a389a6a3c712ec1b251dfa3c22b7c1b3834919dd477636e86eb23ba1a2a8ecd1d923be33aa8f0d1d919d632a48efc2fd061233bc8ed8d14a3bb05ec1b251db8d020d9a8ecc3a905e2465430a8c671a2a0c7c65451d780b608e28eac39d21c1474e3b7877ea3a3452c114447588ea12a28b0c46907fa13ac835461d8c3a45828e7cf13203a0c7c7b951cd807208928e5c5d50bbd4726017825f0af20c548e3c075215608aa8e2c19b0d4e136a8e1c0dd01be009a1bdc1850d1e0dea8e0c65102a20cea8dfc14d0c9a126a3bcc7790fc91d0e3a98742a37b0b7c311833083570e5c0d551bba37609a412d8f74a377399c12e8e4a8d9f1f5c3ec88030fe619a436786028eeb14ec8db87750fbd46e617383848e731ce4897514f8696453a8dbc34b0296193c19d51b5840605a28d9c64d0cc9453e0a586fd0406453a5b1c68f0d1a2d8a8d8c00d002e03428d7c201073a1be41a783b0a35b0ea40c781f2a35714342a051a9831e0e1a5d2cba51779469e1f483e704f1463e0a8918ea34b0be48ca8f64a343027c2ea8294974b2e3c2258ba4931f46844c7899108ae25da8d1c18f21ed46868d0845908ba2e3a8d0cbbd08b62e2a8cfc33f12cd467630a8644a1d3144410790e8a32f465c0ca82eea337160c3205197838a465c1785199824607dc0d4473b82d21cd43b941ad8e7606b28cbc61d09b542e617090b8903b13e4101881ca32b044c177481da25e207435946d38eea1b4a8c9c3c3078213628c8c18f037d463e3288338a31b18bc0948f4aa3171b5436c84dd1033078c3d041ab830a1a3c40c81aa8e4b1ccc392518982f604fa8c3c57307951cfe39f86b2a30b078c26e4b4381721cac3c94adf95be2d0a7ecc1c31fb2070407e804100f606328c1c047223d1a96352828f070d015e0208057004d46060bd84bca2ff0f64220517d83c6040a4ecc3db0885069e0fb812502d627640d3517b832214340e0517983360e128bbc5530ac619128bac125034d45ce3e487d4a2e31cf43c2516f80d60fe256fc2c515bd0df60c2837ca2db01ac0b4418d83160634013437d872e0df28b5c61321f11ea63e487a8a2d3063c87551678a7644940b551658cb21bc28b1c3fd0be610e28b0c6190de1457e115915b210545762d9915b8e2a1d2a8acc6a5070d455e0c2838f03550df6347837ca2ab17541494ea585563a928a9c7f10f014546099812d004d433e38490cea29f14ec8928168a29b01ac1178278a2971d4c3c9514983d206028a3c69307fa1322040c081018a03fa8a2c3b1104605a28a1c6a709bd45060459134a27f031405f8026a27b147426e513b808a032a89cc0df02051cee39d873302c9206635a873f8e7e206289bc08b01fd44d60708102a267022477f51158b3a08f286bc14d02d1433e10785110a81431e0c884dca16b078c07e50b187da040a851c125035142863c287db0a751ce639c81aaa13742ec29c4fc1814203427c4c1ab0e7214e271ec69b09b92aee10a854093b31a6439848238e6a1e12410c16f03e5207e2128f88903b1fc43ea40598fc21f4a02bc05700b207ca40dc57d0b8920560ea87e2902715f455d480f801a00640a146b78fe21ada406c57d2135202e0228e3c900b160c86b47fd8c9a44523fdc1fd218d1fe601790b08a6f1bf429b468386961a0a263c523098d0f361e083cc8fef3f044ec47eb876a433a144c5cb05111f761db87ea8fa300e485041738af205ca3e7c21721691e262ba90a2844b085c112428784360a1a145c21b051510361dc840c8a73148429c43d1876e0f421ebc3b707ad08de10c8236846b086411a440b8772102a115c2170455089e10b8226850b086c142422d842e08b2172c21d05c90f2e1da83ca87a70edc1e943d5876e0f52237c3bb08dd131629184c48993148c26444398a4e10e23a0c7890e8102663c480988f0f1e243c347758f121dd20eac7dd03a91eee3ee87ba8e7b1f7439e47ad8fba1eb23bec7dd0f9d1cd63ee87348ea71df43a9472b8efa1caa391c77d0e45002e3e8800a8f6b1f443da47298fa21ca23f9c7f90fed1eae3fc87aa8edb20143b647c1900a1f023f8c81510251f2640a87c88ef320543bc47e1903a1f8238cc81d0e311f1e40e87c68f7b20743de47a7903a1e9a3bbc81d0eed1dbe40e876e8fcf1fcc3fd477b8fe61dea34ac7fd0d291ece3fe87b28f4b1ff43d247638ffa1d8a393c7fd0e4d1ec640687b08e8b202c3a2470f90161c3a369c8230da51f9640f86d28fc7208436947e190361b4a34ac80f0d2917363f885cc8a9f1f942a747478fc6153a3a2c7e10a9d1d0e3f3854e83ab1d140ea47418e8e0752392c74303a91c663a081d481331c9404c400b8e32002a389c71300151c3e387800aa2630124895449b8a4a126a24ec5250939) (ReplayFast.packedGroup 6 0x120c6b9523b8b4e320c8ec8dcd8b4e48f261dd155056234a461d84251b9948de2d3923b246e2fdc6ab923d9ad60eac6c3523b981e355c91ccd7b0756367291bd23517f6090c13091d717d647645eb4bfba3fe00f41da8583042e1b940f2822b0e921d443a587110f221c541e591f10cbe190c32286c30aba18142b1861304821d1426d804d002e016c1ea841907fe2fea91ac5a7246736946e08d81242e2fc46ab92318756359290bc58d04c600bc029822b0ea21d2c390871500ea16cc0af865f13a60da46b24d5f8aba191a6a6c58d0b06098c115874b0e2a16cc32f85df0ac6190268dc2f92446346c65d8d4d1a85346e17c92231a3632bc6af8ce1060a32da6afcd1b05f2488c6578d5f196647646308303196d357e17d8cb69a370be49188d1b06020c1c17e8d9f1abe476463c4d5784da475a68dd2230b4e356490b8d571a36090c13191d717d1346e68d803d246608a268dc29b22aa346c1518d3ea467160c3a5871523e2197c32286430c261b0c6a784831aa148c601e82f92446169c3118309063e0c5469d8d491aae31bc8f3824324621d2c38a862d23e148c611487890536455468d52298e961c548f84cf7875208e411d801919ed489e029816100e9488e1d482f105de157490cc019048147f61d48dc723fa350a90bc3a91a9247f46f3520d813e0a62904c7150b61481e2d382390476475c02680170ab62fdc5fd841708621f728ffc5a70b121634120805b17ed47ce3a88791079547862ad82409a9b0c046c04d29875234562ec80ab0531024e2c2809299e700bc18487ce98031d143a4822697a3456c2d8409387e233cc04983f3181e3004895804721922f442ff80f112e934462e5840a9a1727941a38b489a0f00448954d058982290a679c06b0126013c2d383a90dde07bc895800d001e00440148049008e0fc411c8241088e4324121855b0aba105c14c82f71a0a33ca4b6c43312d934160768d0192960b144ba4cf78aba0bda049c093009d33be2ba915d0f9d24968558074843742ac11440b586922492049c21b0b4e0ea437781ef22560034007801100520124021804704720904121855b0aba16242dd82990126111c20b409387520bdc6798093077202546478c01016a374a644c60d0e8902d6666805307520bdc10b80b50e221c3c1eb810b021212648798d4e816b1c6c3a48073016a473411483070aea355a10dc5a707521bbc0f7844722560034007801100520124021804704720904121855b0aba16ec14c841705ee33cc2108093991237346948bfb198e35341db821b054a024c0298307021233bc8e64cf398aa306461d8c2b18822f4460f8c29076e0874183810900a6025c3e78cef80161d42654c44b12fd169e2d380670481319e2ad8c25802e09025f1c5d32181013e5f18c67009e33dc024912b009e161467b4ad7802e032a027cc251a162f8c633804f091e2b5a612cca9009e0be49068d1119ee15ec01e822d0ea21e441e5804f1a2233dc6828be318ce10ac20e8c251a02174c86084cb19e6341c1d58cef0652122468a4d1197c6319c67ec049223d2b5e68a832915ad339e2c683d097c7339c68a849519ee16145f14ceb899643025f1cce71a2a125467b92230ea248246888721195200e471b91df184a2f8c13183e519fa341402980ef00e5339e6739217195200e402782f924461d243a881050e5a04ac2c191e1064a1a046798ceb071e0b9430292190c7d4786677811f009e489c91187510e42339c6548039243e477c6128be304be47fa673c04f245233cc903832519d604940af8ca905f21a041b68243239a1d3c3bd923123c2342c248848719ee341c1de85870c2618fc35583a706e2339c11085d50ada16ec13c51e1a3e6344436191e0a3e7057c91486811952013c17c8cf3240e0db412191cd0e921c449188be30b0604141928ceb242e47cc683860d05ca122c1b88cf72442339a8f9c61323e618fc25e850b08f148c634091e919ee12442458d0b1a0e48be309922d8d8648ae2c1863ea453047c0278cef02c22f8c8f4922799ee122c68392150655489630282e4a44748346548039009e0be4116857b0aea33dc68883f517c632a402782f9241a096c8e652218752175488f800f0531487e2c38e36a43b1dcc39a8164a4371d3c3f38630a41b32a4906829b22a9486667981a30d86342a8f0c57f0cfa18fc3098d070916478290bc10b0212341c67592158752484e08d861f05ed48462e985dea41f160471b520d853a339a905c003000a0a2c3af82e4a40f32a414d82a3240d47d61d491f4a41312548f04ab5868e2ad2903cce722ab0ea48aa4ad795ae33ca902c2c315b947f630a82f096470e3c591404f809e32a256bc3ab19dd013e56b8ceb009e0c1c63382fd19de0c2468a91d982f6448e3408368809f013c8f091d9009e1a241b4817b18ce122c24a8d071a2a184c53dc57f0c89013e8ec8a7b048634442ba91fd19ee00f43e787510e961c843c88715009d162e0dc8e34809f33dc19e8a7b04860f2c902836902be02345f1807500f2013c029858a96331b0c321458b94f634441218d0508b6116425c84b30b622c6459a858b224548166888a7b0486197c8f88cfd07da09e2901c61324031b0c32351ff80f203bc68251fd94f647ee13c91f98b0a477a8fbca29072228c28fac09f052147ce24c849f19fa))) (q (q (ReplayFast.packedGroup 6 0x8e61618a62829f096c60740d9809e024c04c8bfb1a361b74375814f0cbe08e434585830c7617c41d385f124520364035877b0b1209fc11d40d98b4e03645fb45f18486098413191d717d508e602780930472197c6ab8361047616242f8877b04c61a04609477b807a457a2f8c04f06c208ec2a88d570126371c5f8863b04c60e9a11cc65f0dba1bac311868b1aae0d8411d8cf70b1208e45f88d4304c645746794239807a08e48af414f809e024c0a78bfb0c46173402d8d570482157424c45cd8b4e0fe211cc03d076a085c1d4824304c608e411d91d719ee47fc00b855b17d20a643048be70b9a1d2438887450b96481a2e6c3a905322f9c0b98bee89330ccc660832c874f013c2d380931b4a163410b83a70e921d443a5875d0e421c542d885df02aa156c2e985d5053609046d58d21009a016c1448bf1005e0b1c03943a78456089c017829b17e2179c02d91e0829f013c049809917f6346c1d3814f0fde1d4c1158227007a0a6c8aa84019a420a8c6c043a784860984131823b23ae2fac60985510aba2fc4194863f17ae1b0c2488c08829f013c04985a7029e36942c683a70b610f462c1863f0ac6177a1d3c093050717fc6d8414f809e024c04c8bfb1a36169c01e822b0ea21d3c3c8877b0796053c6f38c3b1a4a0a0c6418327093235246c38ddd06e20a8c2828503074d0a0e2c1848b0922375c6ee86130505053e0278093013200f468d822b0ea21e441e587490e220ed410b858d245216c41e8811f091612442e6833d1aae053c02680530482304c60485510ab61b0c2ef414f8df60f541eb85ed089a19348d988070f861eb424d81d1029e10e4200800a8b9b013c0498bfb0b9a15442ad85df06660cac36192151c210f4602780931a360264914858d007a08ac3a8879107961c843a4871117f60f442f88c418bfe323a2f8c5f11aae0ca460945f18be2016c12085510ab6178c2ff805b0482156c2d38c41191133061d48c9d82260bda644ce0d0932381a620c6ef03de108c2178c41088e43146f64c41988234a415945f198261264604842304fe481a1e8c6fb00a648cc03983d703fe0d6c0a691b306e742740b2409997f632ec68d809907a20dcc63043d197f632ec68d809919ba0f442d38cc10be2335c6448cb30932338433091f1048609ac8eb8bdc9913169c6ab83f887a30dcc63083d119ae17c62f8848f19c11a462e990c48be30ca48ee43d199ba1fb43c8837318c21fa41e88ce10933160c2f843d18b4e33042c68711076a12246689215022a32bc10e86090e8a0f441e587eb005200dc5ee8c1f02f20ffe0dc813c87a3169c66086910482157487c91030932132c1e883ff198d1a462e3804d002e0f5421883ff082e331a2f8c3290d8618fc2ae85cd8476090402d827e86e7122c24a849119a233849178cd685071b0c31f40998b4e330466e84bb0132355c1b08bdd047208ec67b800d002e00642ad855d195e0ea414c8cad043a014c2c683b505061e2c38883d507ae10c424c841721e6331c66885cb19110a0e3f582830d023382141c48f0912125466b8cd118c211fc09e84cb0372331c2128c1e8133197c2d38cc119ba1b743758cb30d16160c31d863501322f7406cc05b048202be2ad85de813316341da803100a609ac87891f102c21fa43f68c610e2204143908791064e0f541eb8073079632bc65b80d90932087487c8cd10c1a04343a282e50e1e17c414184050d220dcc05780990b992fee68d8bfb1976327471784bb17f6346c65d8c9d1c5e1a045fd8d1b19ba32cc66685ff13a20d1c58d51e3a3ca29ca717c583197638bc63091d923bb32cc8edc3ab196d38be24586450c26334264eccdd19c2327456f866119660da40bd8d6a993b488c6578ce10c12087466e86dd0dd6197c3458c9d23ba35ae24a8c60993b169c6608d5717ba014c018858d076a090c8f887e90fda1c443a287210f220f542e38073079610c41ff80ed198e431460f4bfb9a36169c36e86eb17f632746f18da51bce00f46b5865f0d16355c5fb826304561d2c38a9083091212542c48dd71906090408a817b001a05026b5c5a715be19846b5836902f612546414c9da3b6478c71791e7242e057c64e82430472475c1b3804d181e47246bd4c9d807a08ac3a8872102be125464e81792466303a90bc9d306d235ea8f3d1e3007a1b74375868b1aae303c02991e7048608ac3a8872100e603cc70551e79c5e479c24a8c9ca3c7485c6ab92350cbe48a412191e2a45300f4914822aa46b00f41b4836702be090c11587510e4248cc609849502f62f5a919c05300e9485e2c6803d0dba1bac3458adf242e48cc029826304561d243a8874b0e221c843c8871507aa01d41e585b1089a057c4e98d6ea467304c3308beaa42f00f48eb824304561d2c38a85b1242e17fc6b75217811a274a8edc6dd0dd637046e3921717e2355c6b2868b1c47198456f4bfb9a36169c5fd92329b9b35946a6c3ab1b012fee91a8d1b0b4e2fec2488ddd247637325fdcd4d1c462fec121826123ae476c5f54e238b06303c02d82410aba124432386c31c4535360298d4d246e35ec2488e2324771a0458c52378072058412f91c6a46b346c91a92372476353464e91d9247135de07680729a9b014c01e858304c6353411586c30ea21d2c390871500ea47c40af865f06d219144e986131aee) (ReplayFast.packedGroup 6 0x4ac1958331091612446248be7189d04ae084804f074e0cd461687c502560e3c1da804f04320ea456c82330e1e024404c412b821204ac24a815f2246316a3e2c3a90a9b2ab41c78a0a850f0a6c15191551851068e1ff814f050e068c0a78d430602013c1d485f115d234820d1cc7d1a860cac19881a3060217c42c18d2105460dc4084804f0752091415a91cd14d61d241b08105244a18fa0d1cc7d009e0ea40ee81e50be21b0c6908dbb037e0dc40d18bd6850f2f741958331050e31bc24584911a9e2f9c6a84287807a15ec17c87ad0e9204143ae8be9050e0a6c15191f518d50a1e3e28371144e0a1c142854d001300241724be9807a15ec17c87ad0e9204143ae804f02122fa4151837105ca153415a828697d317c4248848b1a5634bc5f3c5830c261b0c340863e8f5b1eb40274bdd97ba31bc24a8d590916353c30984911aa21b0c2c1864697bb2f743e2848b092a12442f88d371a5634bc2c1920297bb0c0402783a915d1270e3c3880887ff053c6578cbb183e476c1ff89c318c232dc181804f075217c46568ae986e22ba24e1c14f1976307c8ed83ff196e32cc6578bdd060a270a5eec3a9196e053c6578cbb183e476c1ff85f1195a0dc40278ae9856a2b624e1d1d919c10ffe4e18c6119660ca467080450912123c6688cd7022a05ec1ff49c3996632bc0ee81e5023e0cc44e181bf0d021b0c2c1863f0c26122c66849c3996e2ba402783a906e2270c5ebc2b51435270e1b88cb3009e0ea40928a2713860d7c0bf8a6b162b093c5ee4a27856a013a1d3c3a9162a0e3c51342f1867a0cb20a7c14f074e338417891dc95d317c465643a7829e485466884891975053e90a82df029e15bc06c857b0af236d48fe8dc7064e185463e8487074e36ea200c01701990a4e008801d01950a0e0288249238d053e0a7840105060a4a3e2c5f118d50a0e3e28283242a125424584911c2e3874708857f0c2a0e9a200c7c5029e48545748bd7092a0bc490a840097af122c6b943a78d860e9a574cc73242a324c178848919452056122804e85e30ea430a832505e11f160a792151b6a31f424682df23fa371c1928dcc829f0ea48ca8323029e37323d6c2450455053e7ed9215029e1eb424483ab1b211eb61d58d9e829f0ea48ca8323242a0b7c0a78593891235ca141d215009e0ea4125858f050600f43d68fdb1982044c8ca85630aaa0be43e787490ea21d2c3aa87210e2a1f14574881500a201cc2c9823495d3011437286dd02f204f40dc9098902b300c2448c128f8b31242448c5a8f5b0a0c01e804f049648541d487ad19261224651861505e20be43e7874b0e2a013c2c78c410b611ee63a987888f5b0a0c3d6803d009e092c3e7921509161d2c38a804f0b1e16c42ff8e028f5b0a0c90a83a905f20c7c17886150803122c70e428385be0ea414182f9232a47f418f8c7c850730d4027824b0506089c14d91f508010a0e3a58715009e163c12582830b611dee15a8d208be30ea42ea920c8b270b1c2d845918b1a0dda205c7410f8a46fa1bbc5ff0b610a462c685b083d71ee4205414f9afa3f6c69d4099875210c2049d1f30455013e0278093013243b4138837506ee053c0f58291007a00c45ee4291a3b60a4417c830d05fa488c69f42918af643b4121822b0ea21c842ce8241009a43b4121859100ea0a422c8c591052343b413882908b23057c2ce82410032013400690ed048609bc2c9807301da316c09e8141037238a419684830b21164e2ce8241009a43b41218073068e0b0c1ad867d15d10e9e33e863e83d735341ba414f86ee0dd42ce8241009a43b4121827103d632ec5f88c7d005e058418980750e3a1d2c112829b053a053c69041eba1da09c4137859d048200640268243074e15ec01e81eb17ae164c11587510e4217c22c9c2f905fa488c63741eb891607ac2c8c3a9242a0bdc30a8e1c83d715ec189923703d607740c0832b182619f44e943a7a1da09c40f581dd04de06046308ce10916334433e92150656274a1bbc3750b3a090400b804d001a43b4121827106ee0e9c6b58577062a00f411587510e42164c2c881610be301cc0798c8e8b2715dc01e831504561d4439080750b2312545eb43a799762fc463e8579062a00bc0b0822b0ea21cb4390806f01d203b461a80cb033a12340958db5021248546a1437786ea3534311859d04820064026800d21da09bc1388377091e122466b8c091c2248548e4815f065a05021bbc59d04820064026800d21da090c13782710aee188c1d4848906ee46948ed803d04561d4439083a7052110c615985d505310e9e03a815f02820cb490a8d7718910dde2448623037204f40a1815f065a485466891c918050dd6876826f1aca43b4137827117d632cc01e82430b3a0904026857b06ee08a41ba875086ef0a6c14e814f1a390dd6390807301e635ba149c3ab18f10a461d58bee829f0ea41498c67052103ae39092328133024c04c80d981b215d42b98cba81b337042bd8cdc8133024c02785a71a362fec04c821701b237046f1803d2472355c6078053029e08ac3a487510e4201d403983a705361c443ae804f0b4e378c6ab8c0f00a603ac0768c55056234cc6ce81ff179a0b0c1d782891bf2174c862843107aa0f4c2a285910b260534143837706ea20521d3d1551a660a7411c836105862aac55086ff0d05)) (q (ReplayFast.packedGroup 6 0x34ec29581bd183a2f8c64683b9034231942ba82170e2632446a48c810b0a35443a387151aaf15d412e83769a9b17546a64d518a5606f460e8be3191a171c2e58c6d1a9b0ac42f14d498a562f8c6468575007a10741e587930ea60974115831b18f534fe295852f0142106a69dc52d0a56181c3048c9718ce31c2699c1b90a5214ac28a4ce183e2077c0814b4388d22c224bdc1792201208e6208cfd18711fe60b288230761130602887f8837b313c0de84c1168633f401a81a10aea31ac68e87510f2225ec6708db892f731ac660897b1be612247004d2f822604ea68ec0350aea0aac12e8228968713045a180371a39338605681f103be36cc08085ff01e214b42958ce09687130467e8b43197e31ac2448cd49a4b10cc1ea4d1d99fa32fa5a1c1bd098234745a18cc11c0134761568cb8968734742128b429a3b33f46608dca968702540d085731982383c1e580f11685023e020808f028133864c58469130933462ba90a49957193c3f04c698b1e16345b5ccab223633124bdc4250795130666881bd837a25ec64d8c8d0982329c64d848f19011c4e296852f0b1e1634634911b190d13060d08713192e130464880ad03e2077c295852f07ca0fcc6438bdb01fa3382389c3bd012a0ee4296852b21a631c487f847b043a15742aa81070032477c3428bdb190e3244015843300a61c4c3cb8bdc92f706f405681f10a52077c295852f16d634746358d2507ca0fcc07e8d2f1c0a376c603843301de25f4271897a9a5f06f45b58d1d1a4a121470780ad03e2077c1f283f31bd603f460b8979886603bc4bc4d2982f64402692cc6b1be612147004d038a5a14bc2c7858d1a06446c6e84d1d96d606f468e8c6b1a4a123c7104d2596d606f42418d1c9a3f446c1fc4d1d98d6372c2428db89a3714b4297858f0b1a341667d911b1b513126296852f1a32446c6f54b7b8a5a14ac6244b6d98d638525b5c1bd1c5a31ac70a8cfd091236fa49ac52d0a5e163c2c6872b9a1e446c6f041bd834206f489489350e5636fc2128c791c2a14a4295852f16d611a45c08b6d1a0a2e0a5b5c5290a5a14bc5bc8b6b16f634162288e088e5724d404a8c79084e34142b9803709060f2c3c9872b19ee02ec66a82af1b2933de294852b09de33da682c42718f202b429481df03ce14ac6dc84c1170213ec0e08a42926b31e46f98df7090636ba0decc79015a07c40ef81e70a56326c64681bd192e13046828483190247a45ed8c9101fa03bc49a4d05991a326c63c8c970982109c294852b19ef13ec5c043278c2a044c19382f48ec715ec3b14cd78a5614bc866471f8e3e01ca637d21f0a52077c0f3852b225231ba1eac0550b2a0f52663c47b21fe00642ae868492f314b4295852f12f211a44bd4ca1a21619a262cc65f22011c9e893912e8903017434241a18342386c6358c791942331c71941a1834231642408e332306335a240ccc11c4e121c2418727194106862408cc11c4e06846e28c790906386a0d0ccc10b06313c0d08dfc99c303bc219897a8343389c21380ad0a5a077c0f3852b225644a40088ca1037a11ec0d08d051c3533063618cc0890338cc2408e2719a231ac70d8cfd19af12246e24cd1815a333629481df03ce14ac6374cc78a5a14ac24a848d1b8a386c88f801108f51206719848109263282240ce3318d6121470d44158a5a14ac2978415082600742b18480998314a42958512995f14ac2978cad8156176420d492981de10cc4944c938a5614bc20a8413001e154c89549eb889611444f149dd93ba115c4f54c8f900619a2639c52d0a56319a630c0490281316e37186db0d8a14a4296863b09791c9e8948dc48e3f1c9c38f47798d261de485c4c4da2a61aca10dc21b00f1312608a8480988331046418c1c9883310462c8c8f18e631ac6268c611926316c39187ef1892120c32f8b1918a5324e29481df03ce14ac09f81c10d86144a647cc6b189a122462f4c6b8a5a14ac6354c41988231ce01e8c22988331646308c4105f231642b98c732202197c62487ef18461d4c1154c7398e6308a644c4891899320e24a848b18be313463cc61321fd31ce17c852d04561d443908c5b183a0cac245847d1899310617c8c610ae614a429681df03ce14ac611822b0ea21d2c3c887150796312432f8c4f097a31040bd8c5318df06ec28a4c6b822a11ea633c3c321a5318612e8c2298ab315461f4c5b8a5a14bc0af817917aa48cc03a8c3f00a2315688d8c26989f14ac29785d3082531262b9852d0a5e47c461f911b2126309a620c423085e311261dc6a703360e1a618c4fd185b1994885912e9857087c13b4c298a4213e43138537183f442c3324c1983ae42d2609c69b09ad303e2ea85e29813174c20b4c038bb210625fdd15b04512fde28981910a392fa6289851d17cf064426f4bdd8b1a014c1ea4bd78eae1c4a3b1c03d045908ce086830105ca08cc1164759864e467216ec23505ba1d8c3ac4ae9808a050c556c01d01a1289e122822893870ca48ec47c58996440a3d6c3b10e5b270c33243b58ffe19a2143c01d019908ce08287488347007414c412b87fe053c0958d81186231e401e857b1a7e0c1c3d687490be2347c3ae804f04320a7415a82891b16174c24584911b2233ac6cb412b87fe053c0ee81e5034630d46158c19037600f42bd8301050e08b43a487510e5a) (ReplayFast.packedGroup 6 0x11b62368e2d091a3852236c493090e3882201c3bd0a5a14ac29790d318f211ec87f801d0ac6106c236849319ca305c6ae8e011c1e15d4131802f060e10cc201822a88db336c7168c0d1c1237dc6aa8263086633cc201cbdd07771e743a842fd9af230340169226852f1b6c294852d0dd244142a3421d843a0a5a17ac52d0a56331a14bc52d0a5e2daa10ec21d0a960bd4624848d052d0bd62d582fd0e8e31b417a83ab0a890bf610e854b0916121c20183e50775087610e8c7918910876296852b0786434c17e821d0a9200bc11f830908f643fc00c855d0d0a1632201c52d0a5e341214bc5ab037a31543a385290a5a14ac2978c6b0a960a5c88d84031b52120c6308de0880716ac0de8c550e8e31ac2a5852f0a5a0a5c88d9129189212248c18da8852f16ac3a38c6b0a9633fc2018c4909120a5a201c5ab0e8e31ac2a581bd18aa14a4295921f19f6120c6308d0e877736a46378de0852f0f9467d428b82be162210ec3ed1baa0fb4662821d05f20fb46c485ff047e15d412e82a917a2089a10ec3ed1b1217fc2d5821d052e156c11f8cc50aea0eec12e82a918aa34fc6e884030e8e00e418c828a88070ee410b852d0a5614bc635854b09022cc459b8b3b044e100c236874289030c047ed82fc851708fc14543bb87da08742d581bd18f2152c2458480843b0a5c2af8c4907760fb410e43bb8a5a14ac30386090a96434c17e421d998a085c67f805b189215c414b85610abe15742ad823f0b5630fc38981bd0e8e097462a804116f6208c69f854b1ba20eec3a285cb1a4e027c0138113043a0bf2389ccc518920c7c01c8712987f30fc1f984951b5130fe3a48571052e15742d5874704ba208c115803d0901208e184831505fa192417a448187e636a214bc481104633fa10ec2df043a027c6578dd107721b8c0f38d89070a0aa411387490e8a171c15882968e2708fc2c6cdd5051715d412e8d5722b608aa11fc23f0b1a163c1458c4918d20c6c2a2c5451b110bf6296852f187d0a2e2c6858f05fa31b4145871285fb16342c7823f0a5a14bc2d582f519d2312467a874718d20bf4678911b1fb633b267ac58d0b1e0bd42c6858f19d23124145c28b1a3631e4245854a851716342c783e505160bd4678c23f0b1a31a41868d8899d308fc18a8c6885170a2c1f2823f05f216342c78ce918921a042c386450c2a352c1818d8899d308fc2c6831d1b111626294852d0d0212f2145c5ab051508fe2c6858f0b5633a468d823f037a460c62a423f8b1a163c11f8c490b1233a468d83e519fe14b4295848d0a96486423d4be584c608aa11fc58d19d2346c2c7823f0d020f946ea910102be47a42a48be504c631a2674c58d0b1e33a424a848b189231e42a54ce98b1a163c11f85ab0e8e31ac636854b09123122630c1b90a2930fe6a5911b19d92f961f2858f0b1a1524016854318d2487c1158c3f0ea203bc39080788a9714b42978d092236376a171c5290a5a047c88284bc847f0b8c389823f007231a211fcc6905c61c4c2c7858d05ea150c2c4852d0a5e098411587510e4208fc88d83ed17ca05842a5423f8b1e163417a82610a8608ac3a587150ea21c84171823f0e2631842a481612202197c2da82db00f131862c7858d19fe1624411c05b048108fe2c6858f0b1244141f68cff011a08fa171c58f0b1a0bd42a185890b5631a413082e302be05e42a4802f04561d44390854b19fe01d4026827f0479152e342804d00e91526296852f17f2446c5f242e38b56047c63482e30b561b6c294852d0dd2151e34584bc8a8b14b4297911b19e90bd6296852f1ada446c678428b85ea09ec3a381bd034214ac2c4854b0a92163c2c68c69189231545f18d03051633fc6768685009a005c02e882317ca00bc67987490a8a33a404b870f021a31ac68445458dc6079c2ea82b10a890a2e0d086e30a5a079c297911b05161754158809f0a8b0e1414b428b8b1a352c184852b17c6340c2a385451a4e025c6c4837105460a2c905875d0e9205ca62ac52d0a5e3152620c26d047d0bd63a3817b05e9208e125826317c90bd63a3832302261b8c0f38c411a921d1c0898c4104f6208c17a4c418e8e06f46208c6118710bd608986e30db6079c022813b03720e1c36282f50ac615542f348238e8e06f48d0882298d314b42978c689a930ac41c3919484f71d1c635827b19aa44a46608cbf0906336a69dc5d50562027c14a4c6d8d0234a213dcc6d05c61d1c0de8d3b008a0be413d8681097605040898935926a0bf41868d4084f71d1c2c1852d0a5e1d648808d2902f20fe488d827b211a24d66b183011a791d9e391879e85c71d1c0d082e30ece197c2ba91291a3609742d987ef0ea6089c3b5c2a91b091d9e171865f037a06842958c4117c6097401e857504561d443a587910e2a0f2c2d98d031982108c49a42e3834215d43a38c6b037a14ac3c482e3007a31041158be30ea21e441e58cc11a92120c3abcdf7083a3822171cd4d0f121d1c0d091290aea31ac68d8db919f634a46b48fdb1a8e1834086833505c61d9c3b587570e9e08dc000822a9a9b14bc296911b0e8e44a4880817907f1352670a84231be534ee6208c3898db44a43a3478984ba06823a3c1bd0342307463287470aea460c640803d1a761e4c3a985831a9a1e246364d3b8a562f8c64683cb0846330464d4747994e)))) (q (q (ReplayFast.packedGroup 6 0xaf449d423985aa0b3c11c509181124242869c151093543460928127145d42d6092812714151b4e36983389aa345348a74cfba22614e23b3c05323de1d9c0394b5592ca25ac0a58d50928705ac85a894293770d6c1a38b54928733ec4dd808b128542ee28083a31a0533ee67d816aa0cb0ff483250b9869233ca67dccfb216b42d46bc4cfb99f642d604589baa167052c19c509b89ba135c0ca90f2984f13fc84d8c26a1531bf43bac2030ee94296380853aa1431c0429946038df6180a84cc50b09b9424e1cd8d12956f0e8c55b49bb82d6154c2a885f90b0a15f413c83f907b609024d9c9b3058a26ea3ecc7010fb214ea848c0e11dfd086e017821aa0fb0f642fc47258e4a05927ecc11903e51ade35b87809c670e6c6814aa7858a2a9a717c19b032611fa714c02f18aa014c8564e2782d242743324e238aa615442fc4e1b807a08aa70bcd791c2d071e01e81c69c2f33ec4a14e1183f61fce1d190e0838f47445e8416b9b761fca0b3c16b038e059a6fec1cd035137e605084429be702243fb4ded84ce09347ab4deb8ede47026f3c6ff1bb535e61688d789b8b2a5c6e28a9a9bc709a41278faa9bbb09941268e489bb708048a24dd7857a2be2066c0a1019936ee1688dba9b8b112c5484dbb85920af45384db59c9209447294da5808e034269fc6ff040234fa6cec97f131a112c4ba4d8b8402323a6c4c14d02962d426c3c2030c9e30a26bbc2031aed35e616782bd12a535de327814b0dfa14ec3eb8d6b8e661dc4401833902ca0c2c3324d5185c20ce26a6c6f50c5219926a5c3ed08851e7637e82030a751d6e3ad879d2165352625c84b706d134fe8db91d30761349e1a489b69a0b08542a985511a09323e1d88c8f0f05346e893853a9a3307340d24d13841233fa684c11305e5341e0f480fa9a0b040c07085f89a07446485d8c2699ff1c148508c268d2b43bc0394059a25e1a4c02c454f8d2a153a0d6c1f7035933ee16282db12813286650853a99ef1a142fc4cf5858a2a92679c64f0cd12aa619181ba94c700c403990d10fd51fd60c783848c07180c33488030fe91fce3f98a67057e2aa23f9c2d7058a298a3ecc7d90fe6180a4a1c94305862aa2678c62906a24012555c2c5155533b60dc8ae899d308340dd4cd18fc21ffc3324cc780320bda405c21f101508ce3068232995f080c8b34c298dea30a2644c5732451207637b881c98df141c8c648238b2e208a5f2c57517c90bf601c82fc81b7036c8b14c698312451a29bc5210a6d316637e868297a315ec5e84c55805e3342620c50519ed11d632c847486f70e5c1bd4c3f841e46aa61cc20f22f51f4610b87d0984f1c1483e4bdd8a564242144c2891a252f4601e83ca9763075c0f1810096f70aa414e8fcc910f0af415f888696d746ec12c82671ca52cee2658418966f42540a14a95841a3f62516c04102f205024bcc5970b321bc242ec615064a191219cc64f0671216e0c884da9047173c2be856c80c301840f947bb84ca46ea3a2c20d01be07ca3a1c58f04691c4e19181be8e1f013c12582471af51a1629780e103e516ce10081648b1b216c42e856c8b1307ec10282011239152629085251761151e1c5838f145915162fa856c892f0854080448183f6455a236cc89187111ae18f830b1961101619282f2865f1ef43ff42fd862608aa145c5ab006609ea144c5ab006606f43a38c2718d6342413d8d190912460c67d4121842e1f4486d8288806700cc17e832f02420c646c28c7909163652090c32f18f20bf4019821d080a04846dc84870515048663c80390aea14a4296848b180e04841318be50d021d4425e8721215110161978c7905fa00e42ba821d047e14a4296852f080a122c2018d7504c208ac91487510e96197c3c88715097a0f2c2d88089011a3814865841b889a2a52202c32f18f20bf401c8575006633ec6dc84871b7e100c6b482610456106c32f840488371d2c38a8575047e16ca202c05b0a5214b425e808d047a157491644038a5214b4340817f09790cbe17e80390066047c10e823f0a5a14ac297840519f6372c18f848d1b720f0c869847b21fe041c00e855d0c0a158c20d8daf08062fd46208dcb0db61ba42d5832f0d16388c6b4440585fa00e42ba8033023e087411f85290a5a14ac2978495221234641e190d308f643fc6ae8107003a00642ae86050ac60c1c20d8e01047a090c914865f097a100c0468c16880715d410b83b700a62f943a487110e1e1d142028bdc85fb00cc17e8cbf07af125467242fd85fa31e466a41219aea047c603910502410bf6019848b090e12346e5828b998236fa090d10104d6058432f90f0806716148ef821d0a5a14ac1458e370066341c23d40338066301c2468c6f182d00ce08f803319260f140f881df0242308c6658cd501fa25e4667412180a613841db823f042e15d413182fd246643c438d87230e3a1c443f7874b17ba0f5c2d88be50c9a1bec18f831906260484332870f100e1eec24b846b0e8a10146c742fd84c615d411f815f024e08ac3a5871518b216ca145c40308da0a2c2438cd5180e3814131802f00a60bf403a815f02c216246ba42fd8e361c445ee8433192637ca145c46d047e14a42958cdb1c2a3034704857504c600bc029828b0e361c8c38887ef17ba0f5c2d8846908a211345c0428b981a014c17e828b00e9) (q (ReplayFast.packedGroup 6 0x25aa4c2d1ff12a5255e4ab82c51325048615a8120929b25344c2898b0dfe11a41da494d858a421c497894b129a0e3c9054b09830e2c22927c1fb249d2c864a9892f128a1c0c0e6c1230ff20734590524392a624bc4a389572486193c1d18c8ea4ab2634588cb11129949464c886fd12c620243c38b05858a494a4c8c209160925464c88950936b26d4511509f88ba1f624c6c2c31319328637e8203213e19340798ca0960b254c8ff87d893230b6c4c8498d85b62c124a8c95113192c46162898493230b0c5854955932225541618b10932325544c84921a4a20b6c1628920a4a7257c8f8893696a31bf492982070a761f5c401866905b62d42929c6fd12c6201c3ed82090a75258e3348cf30c9a258a928c92b0586271a927c39b191d25461628950803f004c00f80caa4532b5c90c50e387b601a256bc00d15ad218e04588629fb304c40dd499b8692266a428c34910a11ab635687e091b30d1c46c42dd80aa0b72554c18f15520e127dbc5830bbd2d6e37786ed022e3f62586c0a7247128d62b085670bf123d637f83b0919f0efc871487590ea29241c88a3490eb42ec1c78b5a90c7173c91385f9228208548a081f501c245f437080ff1a76250c1c380c723a248a42f586e7119e0f6425490e308862f8c8c1847107f2208c2d5821f04ea0cf447a88751226218c4408fb711c123d647a8913110223841c78cfe91eb1f6458648cfa45212f243ac8cf161a115c27d8874919f180447a88cf161b0b1445e48cfa25e115c3eb88cf100642e247acb0d08ae23d2926c6e109be137423e86c30662492e08a813ca49316141fc4d05a2fa474407f86ef042a341425581030d0a38dc06f83f90b3e0f8a57dc2c515f52c3e1628b0ea1c70f0487189f981c2110a0d6c9f9171e06b452f5247889a2932922c41d14c50ed632683b5237d3ef673c8f9509823ef2647c6ff191d06b66c481aca4870b1410081fb1331490606f8068a47f014c4e4c02f215d26ee4dd89c90692275a6c5c6ff1b1548f601790ad0449018e0318bbc96a319343278b50a473175c14c5237841a031c07d4d0783b2341a4e4c9f9058a272291ac9e3058a271251ec38b07360e7451e51d183b24742917c35f04fd48a684885cf0bf2489e2cb85a104f1288652d82c514412d960c3818516c933c61ce8cf0964307ec1cd91f122e20692517d227145e0e3c590522787360e2c51c50e38abe438a512d227058a0e6c1ce8a24a44f0e6c1ce8a60a4331bbc37086ed0db2489a5dec6ef0dc21bb436c9218961b2ef41628b0ca44f486413c52258dde1bb4911c09d013607ca90fc3f909660f8a90cd0fd048104be0a9812f004d485e2e785f8a2fb075c8be5215808a0344906c01d02792dee5bd8f7f053e3d82905c14d0359481e3168f26a4071bd427e912ea3eb0d6c27f8d02a39b1bfc1ad91f49bfb04946fe50f183b24732167c2cf21e13e2627f8f888da7052c3694d8796162c4c6c38ae6a3ff115c4a551f5873e04942828dfc835b049428281aca2bb0d548ae437386e619a28f9c7ff2319472609289fc9ad716ac67947f585d21fd229bc14b0c9e35aa19cc3390ee61dbc3ed87350ffe14dc0b284930cc91bde37b91c8a3e307ec1cd83b08bcf1b0c2f3412f825e06028f3c21f04e947962388620a3c330ec28a512389f2448a719c3511c651cb62ae85630bf11b2e10086ff23aa140c1ce872d0f021b2c3f890e68fcb149c63486930fc937f60fb8dfd0761477609282010746141c8708dfd8f061e14399873d1bf9476e0a5864f21b547665078514a3a70d3c56f4c2d89ee30b28bcc6e10db21b1206dc44b01b5283e17491788a9b15341cd838b141d47460f48102a39b07a4080472d86b646bc314872c874b1bd40fe83a4a1c715942fc4393830a0e4c87151c98406049c27c8726a38f44948974c29840630a2550c2c5154104ee022813aa29f167c1fc43a5874a453a6fecdfd02c9453e2808629229e44ba3f2c7c90fc946ee2cb85c483631bbc37681b10272470c0f951ab811609fa0a4c1270c5a32bc68d8667064205248d551b3858a28228d5c02f215a31524a1c943234146961628a9ea343173c2f145458bee15128cec62d1e3119ae29d866b0fad46561748384a31b1bd4313866482c713ec0928535224a058a8bdc6ef0dda459e84a813ca2c70d3c3fc509da13a16ca8afc62d025202cc74747f984021fe2335c8030cd6188c8d9515d824e18b486d5093867e424a3fcc12307361fe26f5cdeb0ffd456e022813c956b0d6c55a512784460f0c30f856c8cd719440a886e10dce1f043b8866a936b080c092912720ad0ed63de83b48d8f42d44da8129132d19ae24d918f08ce0b7c31046678cd61b1c3334b6b8c9a19a23ddc7bb16d5455e0068240983f1bf431684f7183d309e104839b184d454e04480fea29f1f5c3ea88030fe2199436590e6972743cc26f4b2d972618b459642c9840613dc24a82c88f5331a43d480da9433049c0928a18a28f080c0a582c8a28b189c3178adea2470e74681511f84ba091472e46b78dea46bc1ce86290d6d444e1ad8351136944261d18a10983f307c299481d873a2072134c269049e096c7ab481d840630a431386cb103943c615e8920a1df143c86350db86e6199255fc6fd0a75250656184ab157d0b268938534847308e486d82c9057e250286dc2391272) (ReplayFast.packedGroup 6 0x1b2a589cd871086160c19e83311a320b7c0a5873b21651dce0e686d910c609f44a8820f0a821384867892112aa04ec4ab87730d6e25123b9c7731241251e2278b9e8d07052c3418cf3045e201c4a382788da7218c369827d16a1252e162894a8da709f443181cd12a2433c431892116261b4c902895506ab0d5436546d396260734431827d12862544490813b0dc2361c19e82b1108634648d485830db22554327820f0bd60b6c3fc86f5187e15045b184ab03724954198852505be1b4a589c1cd10c609f44a8892112aa04ec3b98b12964349744174b138db225544ab89450c52083c321854120763e640dc8ae786323d0a3b9cd87067a210c2a885830fb2052c10786d90a8206cc0dc8c27066209e416f806b21661dcc39a820102d116261b48d86839b218c09d895515ce16249028921015a0d5437f81cc8b13218c09d89550b122b9e4908ad705264864035803f162634641a581ff0dfe2b9a589c92104021bfc56b8293243201ac01f835b0fb22b9e0a581690c9e1cbc39a876f100e42cc33282df0c46261609e83308ff30b0c5894589815a24b44a289210dfe2c842c487f887b70f6c1fc48438b9e177a356c207157d09f609d884310c61ab47ee8943224202340648c2b0182054c37786ed04f9210e3568843067a0d7c57386ad1086218c60f87d90c9e0d7c4a2833d0dfa261410482c512ea18b46164c1f8d5a210c09d886322421f64327835f128a0cf46a68c1f12e9353637e8d4d100e1f6c10490a49a9b082c36c87d90c9e0d7c4a2833d0dc235343328623011a255c3628279244e06cc613512190c61ab409d808d245133fe16d82c319fe0e2c577509f8b9e41fe2ee856c9bf333fc1c58deba10e25aa356c6ad0276361e13f827700b62ef2356c8631242210c09d8deb0d5930c689189568d5b250c6c3833d10c6248410188431fba1bf4290813b0dc21b642f583690fb2193c3ba898524ba0b1427e8975089625fc2fa85f7056217748d4856d12d618dc3628efd00b3138402c898a89fb080c37e852112ae0b144ba920309fa30c43e986ad1a05073616d82c3039a288a6c3cd8710c604ec42189211bd734648ff87749a330b6c92b47f9858a494c49b878502461fe41cd873d1a31361e431813b10860cf449086fd0fb2052c3ba820315ae261490c82c500d624dc4ba91b509fe471a6a8d20b12a51dd637e8d510ee909f66c390fb04fa00644054b5b96b6009a03ec27f04ee01f41204c278dde1bb403191210481258e3828c269087218c4aa413b9086218c4aa8963240a0d44421896310c6255409d8ae716a312e44a84ae7a40a0b6c1618ae715f2193c22c8c1e931b2b5c12041478966263209dc84312c6481443189550b82051c4908b510b9e177c867813b1aef0b6c1618a230736048c78546cb85b60b0c57c86cb162504ee149813a96a32484902895105b60b0c5738af908b235da4b1c86312aa210c4a2835110c6210c4aa85ab12862d4425c89510966258c37f92550c9a19a44048787128a32849274d878182454487d4ca1a3e23166162892e96a3218c49089551fba17040a3859716a225442e785f90bbe433c1498ad7003e0904411827507de41fc0718df896a316ac3ec8c59045e2c461fb8274936b046c23f492d936a0d3c1a8892c936b2b7c1ad892292b326d41a8834912b126d68cf8ade9087051c421808d04ea218c2cb824100c6003400b8b43019525364aa894d0dfa26d45884b43826a43ea4dac7d9069237ac85c494d85b60b0c1028ae7162625345114967826a0cca4b2c48122e223d2421c8631fba210c0a385c10b2e173c2ef90cf003e2b5c1498823048218dc13a8333007e04f24a6c3a30c9e0d2464749478e6a45b2421c84310c624844aa814706b624844a88fdd0b82165c2d586e7194226341fb83eb04ea087c120806300be12a490b8545088611c45f1484390c625540a3892112a2080c2d585eb07ee09d41da822f18b225923ecc94712c902d63ec835b01691f66496834712cd14ee0eb8540828f0cf42d588631286051c4aa87d906be12cc25c89510dfa258c103853a8fb3218c4a181471fba030406483eb0b8209bc13985970b5617ac49085cf0bbe17e48678951040612f43ec8843213e0b0c4604843876a210a3ecc8230bca496423a8026876b1f641628984828f051c19e85ab10c617ac4aa83b5096612e44a886fd16a249444c6845908ba19343348807148e1f6c82b43b586d2051e1f585c1067a165c2d588630dc21b641af89211fba25542e785f9076a051c255898d003e177c2a286370d8a142c5a14147924207fc7ee86e10db217ac37389511b0e1bf484f8ca1131a007c2a286370d8a145423884a9028e0b0c4da43b58b9e3f7449080ad0dc21b6437386ff24be12ac58883b508ce007c2ef85450c6e188436282e90a16253292fc6ff1fba1b8436c85eb12a2361c104899124ba151431b86c509c244bc3eb880319e60b144b2525d858a210a6c3c92112a2496c16d82c31b0d496e9059242a4af0b0c5734947858a251a4a2d2571289496607285e507c30f84034520585b64812927d24f126d495e162895ea417255c16290bb126d2d0e37f82db05862d0c1da453b931a193433488070fb614ec8ffc45908ba264e1618af892c7082437e86e112c62c44403864d0fb6323c29d82b123522614162895f0716))) (q (q (ReplayFast.packedGroup 6 0x19ae1a4835b13a9199e1ad88508c07170c3014629822e0cc2310c1130279180e36c86e706c214da288c511146e0e3450845d78db21b9c29bc63b0d1514461cf838f157113f61fc82e185c212f21d2c3a50852107c81343a5a06610748154355841208040fd899c86870d0c1c883a3146d0d0e5b3838f14b90c86519834713410b760458274828f1b843738027213e18dc1758331022a188207ac59505b9018e46c886680b3016425c806280fb1094809406380c6218c4a889550da603d403e920523fe051a170c59f20f9051e1a1820719fd03d6431806312aa03d42f5807d12b234044a28deb0da6193c4a886fd05c214841c581470ef2340c22b84e1085a262c8cb8ea8828f08246fc407d80b203d44a1835f011a09d45de801724720aca031c0590b9e13f44a180f500b2218c7ee895100c60d54369895500fa48141a182070b9e17dc19085dd03fe47fc2b681470dfa19aa1aac6e106aa08848d44321874a0ed2031c86300b23f7407a89430dc21b9c1af832103fe16ac411808d0fea0ba413a832d045e2ef403186370c26019c254894c80fb01642e7807d09fb17e4046922686430d7c6c3407d90c60164590895512a23f7407a89430bee01f44a283550642340427f8e3280fb218c02c89550da6193c7ee80f512861b841af807d03fe16ac41187f505d20c841968623221d13c637786ed0bae0a6458680a303e50d5637086ed0416063c8d481bb070a0a34099812d22a2054c1aa91ac874b0b0c16d8351074a288a1dac2db0ff10d56072872d05e50c8662c89368577081c0598f88835702cc0d54237963a3ad40768e6483ff0884159414980aa08da02cc0f510c6250c29b89551242016415d814903fe47fc55f87d710061bf4369834b1ad61dd215dc05910c624844aa82bb06aa481215dc5370576083c43189431fba03d437786ed0566173c110860305322c3400b801d014607cc255815c8577218c490805912aa254416d87f9057648144e9881c8577218c4a180f500b2254416d82bb056634542e782990146005c4218e230afa352c90c42bb928614dc07a82b30442218c490895500b207fc7ee86e1031e1fd41c288230da626ec16f814b0eea42cc079873a80b3250c29b80f510c60ed402c814992a2083c874851103822c3415940598a6e0ed443186d900b22514496892101ea1b84101814912ea0aec4b58df90716340c270842d0852070c36291291d7d0aee4a189530db225144aa86ff05361b842f5818f23520e1414082df0576070c36285830eb10aee10184e1225e1f5c3e9862d024e1ccc3b688030ec2199c0b3832102ca15d40e884c105750526431894b10c6250c29b895500b224b40a48921128a080c22b8df88293248437f89450536090c370818f070a252c16f845704062afc3eb88030eda05221dac8630a6e255449080f500b224b427e8951128a255c31486ff18720ed44c591af073a1a343c087f109da1aca1dac0f50a6e218c4aa8059125a13f44a88c39124225144ab83b5129613c435b44fd986225121dac2c5129d016643189430a6e24844aa80f50566088427e85dd0da601644a8820f21d2144458681c080b3080c29086ff1fba1b8436c85eb0c9e0ed44ba86830c6e1fd477e86c500b225aa341c8230a8a32a43ba43b58406252c1da84570b561dd227ec9430a6e03d4159822110c624847ee895512ae13f44a8820f0da6180c341896b04020e443ec468390c614dc4a18955124203d427e8951041e255c15982211fba1b4c3019087108615f41c886ca8c071b8455487f51046361a27ec5eb0da60d6c327860309fa254a301c6d31296210c22b857d0ee9162628390a28a6f218c4aa89210da616241b48537240a24841a5813f1aed14de43186d3029625541a586e1128a1bfc100853724a624dc4a987830efe0e6c3b88d3f1ac242cc5aa82b90e320b7c0c183848a6f218c4aa86d3128a08041a586ff0a6e1e0c65045898b12218c4aa89210da6180c16d8683058607fc0a5834b0dc21b645118af90dfe02cc28281250b66476c39886230d321b148ba850b16111a0e431895512421b4c30182db03fe1fe41618a2307461f62301c94301ea0acc110886312aa1e1c30185ff1242080437f86d302960d2c7ee868319e6208c40387ff0e6a1dbc0b290b3023e0b7c3b982c524851e1e4318937124208044aa86ff0da6052c1a586e10fb20e3c4b581250b66476c39787350c461dbc40390b3236e42e416f822f0b561e1a3ecc64f0696323c2d586ca8c07218c4aa86ff0da6193c490834b0bd6180c2d582c510c608040a5834b0dc224bc365838f129204942d991db0e5e188c3b790b3236e0b7c117878786620e1413c8041022204f2365c14b0696379c8a68d3e8b131e1c6c3833d128603d4159822110c625544a8892104121b4c2c486fd0eea1a0c2ff91ff12a23f746a889370bba25d48fa844b071e25fc4b586cb0a891e1e4a180f5056608842e788630bd616ac2cb857d12aa3f744a8892104121bf42b686d30696052c67988070ffe20243ed87350ede1e1c55f91b502ca42cc079811f05be496c4c88b050ee718dc19846d39a321f62365c6e10db218dc8ec86c484fb143486341cd8d321e048d7413b89d61f9207ac27d10c62d44369827d0276218c36c81cd12aa2544490820f219e15040dc877301e603d4589920513a6) (ReplayFast.packedGroup 6 0x37224c8cca1182a149c29089910f321ecc673c0f308c126466508c1514c637242938525132132865318dc919420fd47184ca199421ebc3888a631b9232a41f48de89953149c2928ce6994330b41fb8e30985b14842938c2c94c7298c5e88ce294c7149c29285210f161e3438887b108be17fc71883eb07ee298a62cc3cb0f1a0bf63d88c2c84c3098417e4c31812a10224c8c3e7132130b62ff845e984f14941f983e5182a47bc6f44bcf822a009a531cc15132337a402983d282db1d4c62a406780ce33f46e440678a4e1494671857b02da30540338de900a60f4c388878b0fd610ac214841d18ba38ac6ff80450372028412d8c2680cf338c0b68c1500ce03cc16c406799c605b460a8a631a2e019c1df821f007a15ec2158429083a31747158dff008a06e40508be31f82009c265829b0562044c70f8da11a7226446ad42d98a4e148416c416d99c6149c290816d18ba10ac07882d997a21e3c230416d99c615ec293852102da2f445b1878d0f62118416982d9038d05b60208bcf0a3e10a420e8e2b1bfe06e45f185d30142431426880cb01c203e40b69166985711943a6c7b30e992d8e293852116c5298e2bd824900a203cc3b684c114c60be414d82ab085231746768e2a944f15ec513402b805601ca613c02f01a2032c14d80e9215d307e31986390a89300e0558c0297cb195c345428780220a1a5b3ce810481185e30d86170de12d8e5e8845f0f1f1ecc3c7460f8c22183c3784b5b8d3a0e225aac68d09da1aba5a8cbb307222d8224dc12502ca429c24d4b218caa194c2b64b1d8bb641fa538c5c306c209fa49fc0ad037501e623b84de80ef01e40008076927724ec53882c3127d168e2d186f0928b48144a2493b85b60b1449d4b13848a09647d546298c524162586c1db03c6031c6748fd90272470a585d0cf1312115c4b8496b85160682037c0ed055625ac03746758afa156c2e886750b8927ee4fd82c514092c261c889fe951b02ac68a91b9004d29861c88a6090132a3440447fd89c61ff2445c1b9111529b634d9098941f0d2c85949b58d4e283a467c02f17c91fd635087f488eb1a6c877415982b211d2406c3c110191d663778bb119ed175e361833283630b5c1628a6c828f051c0448b090362175c36c86c3157612f41f686371286177437086e70eb20acc0ff8bb121e212a41e189b50a8a425c26e47599286051c041807b011206c407b80f9017e031c519832b119e1d62584c1b112860ccc19681130446051c0418089027a439446791c28baf0fdc2eb4b05885e10a475a4abd957a2b0c2288ac496072d5c1c78a4695df242c234890e957f15f42f14aa9857e2be2519c04122f5284637086e70952078426d48d988463b5a049c57b007a024a135c48d1da106c60a3817f036212dc135481d9d36107474c4629a0f6122c7a646038c06236477a46038912125477841b1828e05fc30181b10c760db20d8c1470c5243c45d8808302fe1b8436c8abf0962233c51981ff036217743628515103a0acc9268a111a2a0ba42a2481d8c5228cc0ff8bb121e2233c0d8860321ee1b8436c86c509c20cf440e4a118566425c9268514903b2aa440e441b9b8a284422b841a95730afc58146ed896e0db2314c14700f605fc55f863b09621bb40ae810f0c511bb60a380f9244a1bbc07b86ed03e62afc31d807b007e05fc467875915712afe301814702fe0db255cc331035e45ea55ad09b18120074879911c955b085486c4aa9951a0afc16b8d0314460e3c57749db933e0e3c4ed4a8d857e0b5c58541b1841a06c40e049b5a20626d419549a5935e0b144d24a838d12206a537c57500a61d8251ac9ab068e2a0a519c60302d52846547845115192686028923c933b025c688499ba2961d8a3c3c0130f0d26461b88232828f051c07f498b9f363bcc2468f9e89fb054c888426984d2447c6da41478c06250c2ee81470c76460c8dd84fc92d742ac112494f84b648f20a3c1471285252e7868f1909123c5249bc76322962f4227ec5cf1a0a252c10884fc828f253c06380c50976051c1edc3330c420cb20a3c0c5018e12ec3c39183119e02fc34481470bee24da0a3c8cf0b9e17e41ed8146929f233c8c180c7018a253c199832d0226088c8e18eff0279253e1358211129509ae301836c848f09ac1238e531c9209547254247929e09841238e5c929f253c733426b9bc609ac129825f1ead16862d0823c92b3092c01e8cee929f092c72a494d849633ba4a5c6ef22fa474434288cf126f173c39685f9146a208c8a7492f925e12542459020925f4044246900a925b24b47218e450912391a496c92d092a122c73e492d9cea123473848d989163e723b6c2490ed9222e022924a90cf0044556486390c639bc726824b1cad218e4318f8304ae3d42431c24904c63eca428cf8b1dda12347c7481d9012340c40e82c513f60e3c535481d95120e3c502480995360b1453747f98ff20b5c15f88c28ff3226c162888a8fb315d426047878046088c4c247758f0e1f643ba8e4e8fb3094c12f8f528f0f3ea47b982491cc91de62fa90c113f11dd61238e588edb01443b0c02f215a08aa3acc22316b51cee30f89b48c07180c43141b1837604c40d84731956a349c4de4719824a07dc333c34b23b50c86190835b1335018e33380628d973d142448f2c8d6f1094341c57b038d)) (q (ReplayFast.packedGroup 6 0x10ec0ac84a903b2055c02b813f028e437460242d98372011428e80cb01c212cc1ec813f028e111a058c059103500a603385d30056132c8628029085602c2015c4ab005509f6007920c8057132c033802b04fa00a2015c067009a000c26582d30ba60f04208802a85a744c41f88e19091a327a015c3d90962000c02680670a4e148c2928dc31b6e369c1fb8607091a2fcc63f805307a61e7c3cd87230e2e11bc0868d45044606dc25481e90bca111c02291bb186e090c015427d8ba60f04001804d0a4e148420b90c511fa2e7c007845b079a25f46e183f707d606dc68384a8836f166432c856c8053149c2908b6f0a1612b45ba862716e5000e01480028137151422084470142039401340918ba615b2014c04d00ce44ac8c18cfd23be00a41f28091036e1234249809a8123306c5e98c3d1842024416c409b87ca0134895800f23be460c2938521013615bc5ef8cc301de32a423087b30f3106de2928bd918c6321413180ef0ecd026e2b78c2119a633642108a631991000e13e806701360bf42158429036e12542b8800305a6028424485d305360e5467582870fa2334c02281b90636032c07483ba872b33642ff87b50f6e0fb460541b780060b4c2e98c510162132c59d800f003a02940548bc10a3e11ec24a84a3183607cc0ba81b685fb019c00182d30ba60bf401e80370a4e148461085ff08be1ec43c687a5091233ac66942fd80ce15c4293852118b1000e2b885270a42107462c841d0a4e148c290800308120bf43d142d38ae20b4c621842b006e0e543c783ca85a7123c14d80ad199217fc3da8489092a111204dc067009a147c04d842b0852107416990bd1bea2f242f185630ba2173c24484071be212543608c8b0de2128487c44078ac612246f88495191606e444590f9095e1472169d0bd188502c62448c4a8137013403385270a4a148404d8155081a118407485e32342171c2b185d3080e033c16980b1147e45fc52044078a461484867847517010b4e29385231886101c3d1879705a510362b885270a461ebc3d887110f2a1e3465483cb092a000c2448409081a178a222cc431bea37c45fe8991191510362b185d31be2373c8f58c8a872b149c29085ff01e2119213ec27d186e15bc65e427d80ce15c413e829b197a360c18d85ff04ba1ed4113874d17e509f6026827d0bc6149c29185210b8e17442e985d51b5a348c04b840d0f461e5c3d88ca91b4e0e542da80ce872b111423a8394888b149c29185250a422e9c1ec8b9c872b149c2908d83235211141ec8ac717460e545ae44458a4a14845b08acb072a2eca13ec04d00ce149c29185250bc6171c2ad85d10b9e174c2ea8dad1a46025c20687a30f2e32a46d38445219e09f425584b7175a189c5d54445819e46c422287cf89560f8a3e2c55b0bc51ed6293852101e630ac62a447f803204f2026c58500ce013423f456f8a4e14842ff8d1d01e230aa23fc47f1b050eee29385210bfe097415483bb08c911fe65e831b08fe2fcc2be8dc30ade097415482270e9b1d243888ca907da369a23fc0f30afa370c65e88cf0ea21ed4293852108fd0eee3a6822681371494290894081230eec654404d80ce01340488555013610ac2148cd918a2122470987b723d61ee624a8c988f6f00f46ef8ca91a761e7c3dc8d3081371e943c587111952026a3d2cbd1091e336204dc09b16c6330a04dc56f0a4e148404d87eb0f1a1ec467342d9863e233a04dc3ed091e302a048c04d00ce15542b7809b05b210ac01b848907961e2c3888795195202446698cc31992132c24f847885b3019c2448067009a026c61085550aa615bc293852319a633ac664841d05b2330c65487990e221e943c5840900060f2a16cd1eb092a318a169cca9092a1224169409b809a019c2aa855309120b645b1841d01360c6c18f87c5050f36346758d9281370a1c2ee829b16c6107424485550aa6149c29087630e921d4424a87110f6a32a416987d10372147429f809b0b6b03a423fc5ff08c9026e022851f01960a4c050809b013a04f45e48820850f05545b1841d007a15bc2938521050e03a42ff825d08ca1edc3da87530fda1f3c31685b4850f12242aa8c2d188637c406782870a1e11fa616c4890aaa154c6168c4b0996440c24a8c1a985b33ac8608bdd019d2d8e2ff8b62984f148c290850f219e2e0216cc42b01e20b62048c5270a4630c2026c067009a15f404847c598961f1460d47d1991633ac64a47c58f8a310a169cc4b183647ac61e409198221f442b784891c32155402e9103092a327a02ec5270a4614842658dfb083a1fac3c5878d0f2a1ec42048461012a025c0748c571a6a0ac4067850f02a901360338c2d0912309c16c8b630afa30b45e8878b0e221e4c3a985270a4a0b4c64f8091009a01741e98de48123122470c8bd10f161e5404887d1891e3892169c2d30fa102462ac85570aaa149c2918041022a440c01384cb012210246fd4c278852309a616c57d19bd309e215841d0aa615f462b8e251bf633ac70c41b7836e492a60ac115145926460bc888a80cf26440338ca5182a37242158429083a31747158dff0ba633ac2458e1e982b0fc41f98c151c620f946138de90f3e161402987232256011c6718c5d04c600ae077802a94c7174c59d499194c626446168e3094c7264471887af0e2232a46f48a6307ca) (ReplayFast.packedGroup 6 0x31341d842c18a4a14845d989071212148c5d38b5107422b2c1608c3a8683149429089071212148c5d3851f0d36307c3788b4f0ce20d0463a42fd824a06740af85250a42241c4848523174e1b3428f81cf03961b2417e8bb30d36307c31d8b35027e0d3c5e18c750ce21bc2143c157050e000a17ec62303c10b061478b21216d0a1e25c85230a4a12dc5d589f1187e2df452a8505024a0a1c28585411932075c8b58144850f149452a89f10c461b340e781cb0d922edc0f0c3a305f9055e0f081570956148c29084b11775055e290852302ae078425580e1131212cc00186230da2148c0e581d30d9214844fa8b53069603cc71341e182ae078414384a103c2055c14386570dbe07bc28f80030c1e078c91684da850f07bc0f4851f0de20f6425484d30881078625886e702ae07a421f84a908e6000c30983c301ca038c07084ab0bea17dc00186d10396074c3648521131e0a1c25981e0850f148403885451226116c41f41e18c4623b44f0856d004e161c2bf83f900d60214713835d151d055e00186230da21b340e581d30d92148416082870956055c25984b107b2110c22383c1081e23b44f08b8b03c2184c2b685870afe0fe40358e2706962d120f0ca11168a13841a591db0cca04944008a450fe22f743578b8c82af12c41ef84ab050e0b04001852107b2110c22381570ab215ac489864508b6051c41f4157800607840ab86130121078634d800303c2128c36184da87bf000c25883d085fb141c39f8588858317dc1ef8446850f148c29084ab09620f642238b0717720b0402c8a9881230f042c1809080e3160c0014067832a009a02ec1e3087a137a001c5230a4201c40018b07058a2ee2026c44108861b9c002c1e90951000e002800300ce0a1c02682fd0882110c37081e309bd0136143800500ba1104002828700ba27e41e18071009a148420384710a8a244c41f845b11d9101e2928521080e2eba02ec00300ce0fac1f283ed1b8630442bb848f00ba3892203c5250a4227e44c1845b16f10fee34d84de87a7110422186e123090f3626b84d90dc22062143c07100ce149c2928521172e0a1c5d1862709622e82169c19b22850a1e0388003000a14842938475149a14945cb84b30a4a14842938b9713d2049425882d31741094e0f1844280e312dc255800300ce148c29284b900e22eac4f68627175a433c528812505a501c6255800500ce14940b98071050d05ce384825280e300140388173072a0eee6d684291be90e5620e841f1b7905ce0028003009a0eea038c4b909560014001804d00ce01c42858173072a0eee71b83f118ae10846fd4395800a000c0268dc307d6210c220428796fa189c5bf42538a1614ec536417388521224215841d092a37d46218c8b111637c204dc69f0d4615b2002c17309560012024cafb171d0016002800300ce026c7128049091e370a024c0050006026c712804d00ce44ac2498049193d026e04d8521171214841628af6813705cc00280670a42026c214842d04a602841f88c09050e127c40680e112a10a1e2428db684a70fc461b409b87e200140338dbd085631442448067000a05cc0268e13013601143dc409b8ba643145f183c10a42127c2398471013634ec10f88bd1a620ad46864173800a013403385230a4a14841ca817316f22e9c207825307e20eec1438dbd1c2610ac23e84d518a234ec6988d530a4a14842ef8b5b16c20dc46cc43bb8a421494214842d0a0a140c2428c3714a62ecc6db8d3b22d211f46918d8316c20dc46a24253800601347128429085a370c8968c5682e7001400180670a4a12dc25c83bb16fa277c1ad825302e50eee25c84b7000a0e54001804d00ce148c29283bb0e12094c1e983cd17550f4e292862705a627ca1e6c40f0bbd0eee0028abb097212dc00180670a4a094c1dd898708b62ed21ddc5230a4a189c16989ed06e627ca129c49304a60fc47124395800a019c29385230a4a14845ca8b9705b22e643138b9b0e120dce34d86c485b314942908527096e2e5a169c35b02e50a1e24483f11b79094e24a84931b7905ce36881cb03a61b241b9402981c2111a002c02900ce0b6400280718a4e14942908b97096e142c5cc862717350016033804d00060b6426582d307ee0fc417e83fb0a4e149420780051b6e30146ec85770062014c1e9879f0e221d4c3c583cb0856312c69d82871a5a05cc669400580ce000c16c84cb05fa013416983f707e2133c01485230a3e149430383bb072a1e7c3cd87230e2e11bc2448005000e2f1c5f980f300e201cc0af82530b6e25e429e84bc84a7090c1fb8bf30b8a08ec3448cf904a6359a1ddc4891b4d0e56293852507a6014c2448bf285a7386416983f30912370a169c2fd05a60fe217ec3e507d6370c2448e1885b300a400180670a4e148c28f85250a422ddc5ca8ba70a7e12dc25c8bab13da189c3168bad1666433c52881251752116c4c080e1028e111c1f683eb155a2f3464f909522b507662e984188053019c2e980290826106405285230a4212ac25883d90a2a2e042898bbb088e2ee4316845b1616051c59c40a9815210620abc6e7087612a2015c34b16a500a625580290822019c02680030ba600ac26884cf099612542448c9502ae38620dbc0e121c9055e5e583c10a3e148416c8c4b085623b40db85df0d82309c4bc86f10ada))))) (q (q (q (ReplayFast.packedGroup 6 0x207c7c8419f884210ac7c3410b858a2d1a03ec07d1d5e3ad420e8eb280fb01f48048421200d01f6215807c821306c45548a9081f715f42ef80bb8ab6154c2e240b78abe155c2e240958ac215642e2406f8ace15642ef40358aca155c2ef400b8dfe053484e8b6a80132f5c11a4007875207740f28d81000e4554690800b053e0eac5518d6507160dc41c78a9f1a862824191893f029d001e6c083a91976001c00585d505620a6461a8dcd00120be418d830123f9002665d8035009e091414d82250ea21ca40048095033a09f40af817717e201440374095997600d41d4800b1a2a36ac04a80bb084236c2004c3a9001634546d58095053631f40cf82c3016d001e65d829b1b020ea40048d211a2a17541588dab053230d404a80fb000e48c207dc035009e091414d83a903ba31f47dc8319033e089450d80fb05b6288a003c01d0212001c6a1410987520c8c1774007986a00d4027824507520c0411287490eaa04140848ad9000e0ca43048dc68213013c12280350602089408480fb8ea21ca41c780b6800f30d402783a903de077453582e5000e1d0c6e0827317e203ec07689488013013c65d824505360ea414082b3015a053c0958d4306e20c045708ad9066a35941948dc70af2182411387490eba04140048284821303c46d8400b8ef6013a000ccdb001606842ba8789000217fc70440b988ae2b1a005c0b907e236fa000c00b017236fc66b8df7021608fc2d887e90fde1c443a9822918aa000460683e91bc21f742198e088173002c05c81091c1102e605c8c0d0af6042c12d81c6821314ac297841d021102e62bd803d0016042c295852f01721e2411487510f220f2c8668756817314bc005852b017204268668df6817338241f78de10af600f4085841d08660f2c0e3878b04861c441ea8d0f00b64452005cc530172303400581d31b7d002e05c8c0d00160fd43c4400b83c202e460682871b7e002c2bc91e91c59002e6298095017230341438dbf07d237841db80350216085c114875105b20424005805500660fd40d042d987ea06f2143c0b9181a074c62941e1989e37da0e9c1d31c5a31e470a848b07ee06f20e9c49509122db464d40b998a600d4085825b01da313c6fb809503a6078405c41d383a61c7a0f0c4211c11074e296852f00a2014c395410b8552366a084c10b021235546398e14839f073c78484891e0d073e24a848b1fe1072e2c29210835726bc502812314fd06660c8820f0a1a06fa0abc7c90f7d017610680c7038100160fe87388007149c00180050a46017429284ab172901c658690e48007055c0cc805d000a000c03890cf187e06441a086d509ba18fc2a990c5187101c60ab805d000a000c03887090d3615040eb84db0c2612ac55a407180ba001400186230d9a149c0e781cb0d921494038419980ba001425682d882af017400280030c461b3429381cf03961b24292850d0a1601c625584b91736292c0f089e680bb1484293800500ba2934038800280cf066403340718a4a14842938b970c461b440e581d30d9212c42598ba1079a27a202ec5270a4200142918b9d00ba143c5d184e10a4a2e5c00186230da21b3436484b109662e844f486af102e200c332834b1695017602e80711c6e000c02e91290385017600285270a4614845ce819100ba2dbc0e0820d12fa116c5cf405d8006001429385230a422e741a0819100e2149c290800511fe23f42918b9d00062dbc1ca802b0ab643141dd402b8136024426e40058006055c33d802b000a1afc3864005800a055c001918b0b061af4908402b800a055c00187090a7a462c2078fb6800b001402e81ab0a4614842928ba7096600ac4fa41ab80ba055c36c80030c461b4429181cb03a61b242928521000a2e9c1ec84b3088e27d40708e2701e62622002c05d02ae1c2432f80052456000a02ec15700ba148c2928521174e1c2c5d5405d8956055c00185230a4219ec5dd400582ae1b6436b80030c461854309805d03561c2c38480050da2148c0e586c90a4a2eb45d582870f5a1494291834916990a1e291852507460e44528908916bd06ae290805d0a46055c36b86d90006184c2928005174d017617e805d02ae1b5436c80030c260a1c8e2885b09b6075c0f1844703961b2429285210d7a0f648588bb314a62d844c1850503550bf602e81570daa1b640018613050e136c0f184470a4a14841ec8b7880bb055c36a86d90006184c02e85550e124842143c15700061afc143867b0e190a1e29e815680bb110402e87a0800b0f64002844682af055c17e8525050e2aec92a4287850e1b0c00143cd824a0d6c86d43418c22184c42d42fd85fa0a1e143865f07a2000a17ec15700061b0c29185210a4a2e9c34d89071212147c17e840f16f20d0452985051b320f7c8e283cc87bf366429185210a4a2e9c34d847d09aa0e141e6c38f16c10d0634d858303222f74309916b0ada15140df81db03ba168c22342fda136184c1e642c183361a9c1c24287850e14840ab8525058227bc25d85488583055c14385490a4614842928ba700060bf452982c1166a049c1ef8bb317ba45ac5e1834087bf1494143852102ae000c2a482c1166a0e74355828702ae000c2a482c100e2191c421851f178a183a160c5250a42241c48486230d9a072c364863d0c7618d45d9854505822d3c5bc83470a06) (q (ReplayFast.packedGroup 6 0x89e04587f883a3155c2b285e283070d2c61440d7806a1d9c06b85f509c207440c182fd058e089a17ec0ad03f60e3c1ac89648307074411380d70bea13841fd81830c6a1d9c1ae80ad0dfe0e3c00282fd11310d7611380d7058f2ec41fd41d1844e035c2fa84e107f6078c1e18bdd0c6a1d9c43f8877058e074443582fd811645f2163c3bf0782112c221887883a31bf429987d70fbe200c37e86f903060bf44238203058e0d740e886651a36188c246875e85fb078c89942c78a420bf44384227844e0f0c06b8bdd10520b6c4414227844e20dc16d88f2844f035c1fd81e30c6a0efc1e0822708861404420844b1071089e3b386ff01ae17d427083fb030618d40fd838f044e047c67d884105b62452113c38f0042035c00a83c317ba032c2fa84e107f6060c31a8569044e0b1c4208d03067a48b419942c7877a0f0c0598ec6844f1d9c2b485570c8a0b1c466822710650b1e1a8896322be2102109c4ab11d106261de83c10786411c835848b1e75035e3c580d70e120efc1e090cf058e150455d81db0426110c2f5818910f220a427583fd089e419a0c4c38f09e61d9c2b485570aca157c0c485230b1a1d0c42c45238dfe148a2f5c7670dfe009400d8021002a21dc0e384ef071e148e1ad8dfc858f0b1c47982c711860b1c27080d70f16148c3b34189871e07ec3b386ff031212bc03183b10f0a1cf43be81a918d2049442c45238dfe0efc1e08fdd13f224042f987e50c9a12ac48542c78ece1bec27080d7219e1e2c3498523077e0f041e182c710ee1be42f587e30fca1df443c84c7009a21ea2f5c3bf078217ac2f6844110f11396767874d1db9120637d86590fc6193c46842c79fba42041df83c113f20e3c0fd84e10f161d9c16380ad09021cdc34c87c70f0231a447a834911a50b1e06b82150ece1bec3c5852907820efc4fc84e10aca157c16290f102021d640f784451166192c2f687e4840f11a4869413b877a0efc31c40d78c221d9c3c480d711de23cc32c88eb106e148427186930e52437a06bc7670276245448788c3108a1ff4290818901ae1164103890b0d5a1f7c46b82fd0966219209dc13b0ef61e3c38f81890d26148c3088767077e0f0427284570a661f7c3ed82c70fc617ac2f78449106203543fe8207115222dc17e84b310990b1e32788a9058e20d209dc6110cae17b409d878f91760b1c41e4657922a243c461844b0cad1e26274877b0f121e3c2f685f311851e3e308813b0f17243c16288ba8f13149c308876711de23cc32c88eb09c6114434990a10e531f4c0e4ccab11a104ee09d84e50896072209dc7670e5204ea3bdc6110ece23fc48088fb11ce148422b84e30d26234c299864f0fb61f8c2f788b28ecf246c16288c68ebf0ef41e1904b092a41ca3aecf4309123ca23abc3bf07820f0c79c8f3f08663cca3a6c4891dc11d0e1e083c322c11d061018d1a8e7f016422047178e2e209a39cc2c510991cae1af89668e53193c46a471f917e0b1c42045258a4a148c482463387820f0c319471789d22162385c2d311c91be632788708c1b22fc1628914821b183408641cd874607348cc46cd858e1fec22c88f28d93009400d8021002a071a359c1fb030e06a2357c68d0df21aca172c57b1c350436086837105ca1d7c73d46a3831e0e022b8c2d30a350f7e1ef85708ce315ec11446598bde22c20a4c5950291195e27287a88c7b00842b29169031e017414a44e9877e0f044fc43fb87820f0c1fd44e789ce13a4442463981160fe231ac50b0be91046208840e8c67217c16988528c23184448b87011235184637d86fd122913a648c84e9122117d61e083c31825140622c844f11fd139e27384f50a022432273c87f09ce21f22e3c50709f221fa05bc3bd077e0fe425d80b68b6b0ef41e1900d203e122481141918322464a2c4d0cf006915de1058135037d062e0c58131037d0f7e1d183de8ae30f7c51e8b228adf40747cc830d207515ae2b5831b081d15ae2b58ef5060a3b9a2b5c303063a3db2222c6c10d761bc221fc43f1bda11122b0ca7f058a29a22a9c5cf0ba21bc22a4c4f9152514ee41582c3111102be2a880ae895b14ec25644d385ae134a256c4ad12bd14ee16b82db1279147e868899f0252274216ac2d5135d14362868a3907462da2286c38f14c1135609883308993061c5c144a389460d1c26442d585aa24aa269c91f05b626ba267c6330c7215b2265cb3f08b2257a264c33f13a112b616a8a7e89472c6c1a789d688eb264c4ba4037885600dc1e5447385ae0afc16a895288df038406e841688cb18241724461a03610ac75d445f9d2610ac7b94445887e3d3c1288f74887f0974589443d8262032a21cc0c104f90b360498bd1059a266a20cc6c31f6d104e1ec802880130ad400440eb81d61d42208c30906360c7c781440f881e0c1c18c8fe2881f3c9c1808f08881b410424a902a8813154c2b18646880f098c71443df947a47da1eac52d22c90f3630e82f6872714141c943bb8aaa177a143c5830bc507261fe8693031231a414387cd03921eac21c43b7841a06fa1cac041179d0bf60a5874085b30b644fb89e1089a27a216cc9eb13b90aee58a804e850f14e48b984c8850b1a848ca422788b20aea112c5511abd0786497894a83a7451459641c790ae215401341b18362474c4f241b186a20d6c4e6419f833e) (ReplayFast.packedGroup 6 0x6e1df83c113f2013425b8015004a0be40a08063077a0f0c035808b07ee081c7c6801b05fa062406d845704ba41d200dc063004a006c010801511de071c473845100d900d600d8015004a00840e3885f0c6600d442381fd072500d61e18bdd006905a60a681270e8101b60318701016e049c65740639fba013403180b7009a01b444d88d70306072425b890b10ca24540a8820302d21cbc3b791c10462230a036c04d097602dc0268183096e226c03684e91202219446b890b122a3624328820311e6112c27b85350fae1dc4127833a80db21940368844840f00540128141109222544478893112e049c234875683f30e2c6ed41d18ca2081a05bc0b703921ce443241c9897601320c1c4b1009904ee383853681af1e544ce40b7868e22a416288d680c7170c09d404d8ece060c1ad80b700c621dc06b804d23460b7c0c181c90ece067403188d0833b080c37e864f02960ce206bc06301ae236a05bc06301ae236c012818302be00540ce813d0392080c3b386fd016e018c1de83c107860b4c28a812509f63d1479684890cce23420e4c0b70425060e00d801500c6009401081c7096623a405b88ef03a2138c0c187d72231060e03187670c9a07443e0820711a102de255804d00c6433c05b818311ce12e40318877004a006c0108015038e04f40928756830701340e88063219e21dc0c380b711d218d42928767004a006c0108015077e0f044fc8443106e03540fc84b9038e053420540b780c6060a026c06311ee07443b386270dea013429380b70ad2155c31f80630d1a2d5411382c7102210dc0e442c7877e4172109c06311dd074603180d707820f0c46d82d311d5013603183bf07820f0c0e8804d11cd0746031876707f602dc2b485570c7e018c1e1907303070ecc84540b787fa0b1c031876707f60ff416485690aae18fc0e88183078602dc83c418381ae0f041e184e70b8e1c2a05bc2c907fa084c2b485570c7e10d421981d101ae1d9c01283bd002a0f041e18483150e04f405b88dd05a6060a05bc3bf077a0f0c54381790782110402c80b683a315a42ab863f004a0ef400a83c30902123424181d1150d12360128015078641e424881d11e91120601280150786123c244849503a23d1221ac3bf078610d4247848920bd10d61df83c3095d0ff616482130ad2155c31f83bf07820f0c21a83fd0902083c2a086d90882123421984afa0c2120c831448d80c6239a240c06311de018c21a88f707fa064410985690aae18fc3b383bf07820f0c27c906320f210cc0c189f9009a2bbc227c45d106d060e0c1846911f510d61d984348307240c47f88d311f2060c2598858886b084c00185690aae18fc0318767077e0f041e188f70a2623ac37a86270d1a113c23488e9009a12bc46888e70d92193c1a5843519a1113e00180630ece0efc1e083c320c210cc473804d097223cc47486c909021f0c8df42c980c6035c1e083c30592018c3b383fb0ad2155c31f8063077a0efc1e083c320864154227846911ce0134474444f80c623aa163c06301ae0f041e1857111b5084e2b485570c7e018c3b383bd0782084c1fd90488427018c06b83c107860b242b485570c7e0f0c1e083fd20da018c16388eb08d2084a163c5690aae18fc1e083fd078641b42418513058d060e327818287fb018c3b383fb8c4e23da1d9c06301ae0f041e182c985a6236a163c3bd07820f0c823906b091241ba113c3c120d1085e32783490cc9036e48683fd11fd018e06b876707820f0c03188e305a6243c06d8611122a085c57784eb077a0efc1e083c3009a240422583fd208a14cc8858226842f018c06d891507860f0406b88e305a6243c1df821712160134480844b20c9089e46b864f096621940a5834b0592199210bc76700c6035c47183c307820b4c48784eb01b6245432683c307820b4c48788d7040e1ef43e9911881b7162403183c30782035c47182d3121e13ac3b38883030e036c48a821712020ff42558aef121613143e587c1097246fc432421780c60f0c1e080d711c60b4c274888300420ef400a83c10786032c42280b3042e2bbc7688ed9083a3b7210bc3bf07820f0c02640db80c60f0c1e080d711c60b4c4878883030e13ac3b38021077a005429886fd20ae14543e987a71186036c48084e90196211410b80b31da6122c3664217877a0f041e1906b20a2109477141d1897204f2031c76700c6193c16288a880c70f041e1806305a6089a031c7670df6074401a80d70c1a115c17e85330fae200c16287d30a421aac1d983c10786018c33186650b5e17ec2d683ab0fc2085c81e90330986182c2e488250a9d085e2b483c1078648b481a903f098622ea031c76703a200d4306845705fa0b14311862d042e1454163818f22d234ec7ee87f9114a33a4395811f109a018c8a388a8842f1d9c37d81d1006a0b44306845705fa14cc162852107f60eac10b82c70c7a3f721fdc3bd0786086e81584892079085e3b3862b0c460b5c16d87d30df60ef41e186cf0b6a17ec2d687e1042e057c0bd817f1ce6086c4c542178ece1894315862d004a0ecc1de8015078604f40c485c91f1a085c600435d8dbe1b1217ec4f709d62432163c0d71159074601a81d1044f035c16288ac83a307441139169056243a2113c2c505b60b1c418822701fd0b1e0e882b121d6008400a80cb22fa))) (q (q (ReplayFast.packedGroup 6 0x5459042d5802a13f2097c015025d0b4e00a85448593005454a42c7802a208a15ec01523850aee00a915080af005402b42b9802a44fa144c0151015098600a87648463005440240d3802a034a0a9c01502a5089e00a85e4804f00540134213802a15b2103c207053a3a92103cf6105423a6a102c04f051207ca0ffc04f19ba095465941fd807a289a0fcc03d0ce1075e40a82ba839b15d41304079832a01e20b1c1f702c506a63bc8028834b0d6c6c5406384c629ba009c0e521c50016009800503f2061a011c0e10f41007e3ce834b01b61f5a009c06305864972002c0630462061c00f806f000a1c24111822121ea2aec3618013034a06a4196401380de00143848abb0d86008c00981fd042612e409e8787040a049442741a984460cc40bd8786834b0e3c1cd88ca800b018c1188223044201bc87a800500c60e3c15e400580c60ae400281a5058e0de40eb4005839a06a4103870503fe02b400242078462018a0e6c0630462018c27f82c511e106a60d281a9053e0a7410341a9844e018a0d2c1a500c6221c0ff80ad034a0b1c16481a9071e0732164c809034b018c0d282b9858a244a0d2c2c7034a07fc056806303520e3c118c2c5110106a63828063058a2204478818509fe00120d2c231058e0b242908223044201bc87a8063043e21b40d282090e0a06147d08fc3057206a40ea878507620cf416e42c980c6007c161882c858f088c110806f21ea018c15ec2c511c108c615e8062844f0b14450420780c6087c110820683fb018c10f822103f9084e0eb8063043e088418482079eb60ad47a8420580c6087c1108f01056a3be20fecfb5056a3f4a0ebc0630446087c1108fc3056a3e8a0e6c063057e14ec0ff80c710d107261f5802883530cdc44e41a5834a21b41c7889e834b0e341cf887282af055c263419b9d2a0a847ad4191853a0aac751406380c6061e2ac85670bc5018e03181d710dd021e8208f8106123f82031c063032222ac04388c10e06088c0fd8185030e0e3c198832d023e0cf41d887850e7a06920c3c063032222ac451839b03f62304381820707621e1439e8393115d018e04388c9039221bc0fd83a303fa228c10987850efe1cf43bb81871172018c455837b040a047c185819a830f07ec10987810fe21e1439e87830ee2081c1d1818709ea1a3411390e7039a06a4462884b061612d4453918f116907f646481c910de0e8c0fd8087044607f43f987850e7a0cc408f82051156018c45c84f50d6508161d181fb030a06960d280ad03fd07f6043822305e10726043822303fa0cf410381c883fb23244608231114608840fe820523a907f60fe88ab0d1e0e4438187810fe218bc358423183fa22ac3478391010e23043818223066204d4425820121c21e043f886b50a0622ba102c205105e031c1594087810e01ba113c4f50d5d084e1ce90e1040f0cfc45341fd844608843514087918207f40eb886f0446088487a88ab030a2304103870305b620bc15986c30d7a02b445782131096021c22b8abb1179084e0fd8125034a1a643c083b1069e0d6c451863b1189021e10f808704ea0cf41af88a30972258c45e41d783ae2302103c223044243d4455838f03ae21ba0fec2d71111075e0eb81f9818e07fa0ebc2db105d072619688a2838f0c2c7b3419b8446103c7c240638336018a0c8c223044243d20c4c0151832030c0c641838dfa33ca0b2c015010e13f2038c01500e1036e327814b0e661dc44018165141e199408f91bc816f19bc33d86f0814306e4050913a80db19542d44063844608843538388803f007c0ff404d88e624ea01ac4df09b21a6c28e402589a60b52010c57d0bbd005600a806300420b1445240219fba01343fc801b8b860d848d5401585f2013401280150306006c27084b70976050401a806d12120084093818880db00d400a804d003601b425d802505f2050425b83c307820b4c05b83bd077e053406d88df0322078434483f900d6018c05b870303f106462b485572401062605b804d077a0f0c79f8f130d021d7206dc035009a060c00d84bb09c2018c01080db224a428201ac04d0306006c03684bb096e12fc270806310c2008485087d50d3200d206dc015009a060c00d84bb004a0be40a084e1016e0ef41df8021236a036c8b7406d809a12dc0c182f900c602dc0268025002a0f0c0368909121a12ec0a08861024e11a478a8f3f0d1217fc7a3406d803613840c182f900c602dc0268569004a155c2b283bd0abe00541df83c30976050401080db07f201ac03682db0b1a217c38b84690eae405c340875e81b702dc026867d0d12473a010c06308a2117438b802111f213a441d402180c61c0405b8203029a049c393401b8306006c1e183c109ae1b548c981d70a8217d40c883bf07a60b4c17c80630ad200942ab80150286191c01080db08a221e4637890281b715a417c85570c8e00540128143123231bc43f40218ad20be42ab8647016e28f4689903b0c5e246200dc2f9009a15a401285570aca157c00a801b096e12ec0a080db004224242c6890509c6049c7a040db80c6036c22788ee81b7018c22d84571081008600a802505f2013425d8141096e018c05b802108d2243442f870102d100861de83c3209641c42488f3e8037013425d83bf05f202dc0268025077a00541e1814100360fe433e868903c1) (ReplayFast.packedGroup 6 0x1c843f386310cbe198425e81a102be0fac9198da88303047c016833d00ba00040f685290a5a14ac13d86c30cfa145c3218b43097900e60ef81ed005a0cf40c0807503ce070488081a112d61d1c32f823f007103f602e8cc1000101d65f0802d067a07c40f681df0a5e01d408f81610302102c1f291831926331461180fd199624a4667407584ae31941248075034219f41f88ce5091232fa12bc02d067a017400081ed0a5214ac12b81a10516092488083f1197e122467286c316322d0c28b428b805a0cf41714257805a0cf40f685290a5a077c12b80758b56047c0de8435184500b61458075197e0fc40168c23060606f203ac02d0516308c03a82cd0d121a041eb81bc859b0a2c03a8d2907f63192145c02d00ea017400082cd051634a4666428b805e079c32f868905150c0e08f8302859b00b402e8001059a047c66642cd805a2f5403a8bdb037a05ec3449100805b00b410ed18317ea10d45ed84950916305c63c8c06805b01d416683c1034208fc8c181e70a5214b410e8435005a1d1c21b8263097a197c6774437997e14a429684bd0d020f5a10ec1a1043a01d40f3815f02f600b43a3840b04c62494467440b997e0fee2458cd518f20f5a1e0d1831b661a2469483b99922122c7028c79092a383a166ccd72306079c1668bff1b5e332c2bd83b9034208fc10e8263119e024c3b0874b08b648221dcc2cd19ae2ffc66581e707d6374402980f3129e0aa46c742cda30614a4296852f059a0fe488d826904f2106a166d18307d60b345fa8cbf1b52014c0f380f30ed6253a166c3eb03ce10741dc8be117f215ec01e84330796024c165c7930f1a1d4c3d88763059a0b2c23143b999c203cc20e83eb0a5e0ee44b68cc4877310740f3825b01250c2e2aa85c4849333546358c6481df079c6248dcb0af60a0a03ac24917da32d40778d6900ea03bc6b4811f038212546bf4075823e068403a829681df079c1f883e5230606846b68d71185e03bc0314249996a2fb401785290a5a31dc18584bd02be0f046b483b91afe09241f58d6d07f6096c91943fb83ce1c743a5825b05c90a0e01782828493079c0d0896b0492233a1e0c3f1230606f461743b998d612246ba430b98ee31ac6ba865f061619f41f88d7f091235a2185c02f03ce0a2e0d0823f04c633ba12bc1810979086660b8c0709122fd203ac28b18f201d42458c0680eb00ec0ef81ed030208fc294852d043a095c25e865f21061fb4390807502c2122c6ba40098772086404b800886070174666800085f715743224249a15609220f3c3fb05f60c2c1e081e718da1d1a0f3c2fb03ce0c2c18182f906323654340840b0b0e122c6c243c185f6079c1858303196233541e0868110ba161c2458cbe87f70bec18583030cfe15fc1fd885d19610fee17d857f061619fc18182f90816217418c8c6d18e10bee17d8ce51b460c641818d5d194e044c18582f900ba00040bd858b2202317c34481bc85f70c2c294852d05f632e418f8c7b07f61a248c04249805e0144124807487f732e418f8c7b06160be402e8001037a30cc0dc918885f70174000831b063a319417d81bd184606e421b42fb86360c7418582fb0a5214b424086890979079e2338c7918d6079a185c2fb061635fc6b1831b19690c2e17d83031a7a3f6c1fd430385f20c2c181830105f60c146728cb500ba00041e0867f16310f0602e80010a5214ac3a381bd18c2308a185c2fb05f20f041858d631b46017491d8000889f049c49043c185be0f0221bc2fb05f2120409f43c1886e0f0465c443798f60bec6368d62886b01746998000881f0cfc4d4440b8c8a18546a042fb85f60cf41fd42fb85f6102c67283111971102e18a830d1b450bee19e8fdb126a32c417d8cb8805b00b401d803117b500b6640802d17e90fee1fd840b18ee0c3463d440b86260c646b143fb996a31941878cb887830f046d183011ab90f06184831b1a81079e295852d081e319c21a8c96807300e44a641c183da077c33e910107ee060202ec40b09c2077c0f381bf0dc61b6c21b86c5089e070415890eb064e44a4296916b08d614ac02e83fb18da12bc49a848c80bb0f0429483fb15ee113c27081e700ba0b0c4b9446b89c2079c21b840b0aee11aa240c48118c912d608f81bc895f138c593448182f632d221bc3fb0a5214ac21b8b8109da2e32227c3fb0902113a246ccd5090632fa240c3fb0a56138c5c182d1158111ce08f867d04f511ae2708c5a889f14a45c4852905a22b0a21bc4f909c62e1a21ace21063e3352207c40f194e31941848c70881f11ac6ae830719c9102e1fd852b0782100627d84e314850ff62b185550bc50fee62783fb083e108c6d98c4f07f6109c20f9183188d0fee1fd8def085a460c622421d80a2014c10e43fb9b5e10a46f743d3801a10021e1c6070c1236e46398d46878314a42958c41148a13ac52b41ff8a162aea0a4c70f03fd01960a5814d029101860328060852b02ac2ec8294877f082c88381ba838f071c7c243bd81ca009a1d9c0c319d10ec605e80c302a50e5606480c1044d0e4e12e8575005e014c07986950b210e262c290bc86f71b9c36c868a82931d6c0a443798b3e168a0abc15703a10ce60468a70802b00545464337802a133a17ec015072900ae00a802a85e3005458e409b802a026a033c01500cd063600a818c85bb)) (q (ReplayFast.packedGroup 6 0x3492240c005004d0d464d3835113610186030835986b22b7a239cb4307d111b62cc865c88d70844097911088cf07040778330853f19ac6854283853e0a0c18a8f4288c7052c90e91b688b305ec1b44445880609d221bc25b049e3d5221ac0fd2185105603d913888231bec33441299432266409489c0881715fc0e08640880716740de412f826e04ba1fdc2190bc50fbe20e8eda87d3079c06843e780020f8a1ebc55103790f5603a81bc879b124411543c38456125454343c18ba21a8410943b987aa196c10943a5813647921c9c48b092a3b921bfce871d1e12247464379894a446a1bbd0cb08b236721a4c5d504250c7e33b86870065082e0ee81ef0205039e05180e68377082c0dd431785ba1a2a176c13105790b8e7fb8ffb083a3ff2167c65d03e50ab660c8ce885573b1407880ed1cd906461d2819120510a8636f86d50d150a7e1418eee853b160c2f3427ba00a0c7c7854191874a064211ac2ed0425066e13d903a832340dc211903081af0b7401d405b8d7a0702028c1911b76035c2e0819b1a76014414f8b7b00b60fc47ae405b9a760a6c85f8f5f083a0b446eb4051832235e406b85c1033634ec14d805b04de090c07482a11c9a3d447ad82b51efe0b3c028803100e61c6c39187550f2608d42a187eb083a42fc7be419b85c6066a14ac5cd04f1035e06b8d3b03220aac14f82a11b7609e414a829c8557035c0c882a11b7609e414a91831ef1035e6bc80d701fd066e0cd829f055a3a42154c55104810a768c18f5c852b0f142e642398b4e09e20c8c05b032208e41fb8dbb048609bc6bc80e91a760a74154829b16f6397c7d0802f00a201cc38d87230e221e4c14a8fc7217e0f9c7e58d251f910a565e8841d217e3f2a11cc29b047203fc70b4239853609cc06b823883230a840c88dbb04f20a741548d3b16f63f4472f83930b4e3f220c8c2ab0552016c14d8ec51d96064407f8e3b04720e4c13c85a71d81064615482ab0536064414a8ec30aea09742ff80d7047209b474f858f0b621fa43f687110f22349476083e91d7e10745e842f58e5a0b1a171c29b181d0a8606b8d7880b7016c6bc80d71a7603fa06bc08b1b75024e18b8f8480b70a6c6dd8d79011609fc4a1809305ea39340748f5b05423a5402d8f7f07d63dec01480530d223df421980d7059f0fc47bc40d7806201cc38d841d01ad024e17a829d1b76016c0498d790116397c14d894303222dec1f583f11f8e15ec07480291f921a4402992451f95024e6dd827f0116023416782f500b60b8c5bd829d0536064401f80cd1f960d3c04983f31f8d024e20e8092860701d412042f587560b8e17182a9053e0ab47ac8d3b1d250b96089802680b70b8c12c824d04ca099c7a88e4d00b63e0a171cf6f053a0aac7e28d3b1d590b36166892302522472166c125024e24c2165d1a5155d0a5e1d482e703ce009a145c2dd028e00ea144c1dd03de04020aec11702b90a0e18983171f3109ee18f8f2084e303bc17942618136137212fc15f2361095e0ed914884ab30ec39d41c78822071c775424986fe00b205cc44d0171050600e8140847f06040d7802c845708ac11f8f49091e3caa11fc483090a3cc2115c6cb1e9501868468a7306922b7a000c00100c108760008378816f000405b42198002154a0f9c001088907c6000867283db00041e641e78002488a0efc0010c2d0706000860e837b00045b341a1800219d20c0c001166d057e000874481fb00044bc40ef8002187202bc00100ad01d600090fc80bb0004144403b8002098201cc0010cf100de000909480670004378402d83e600060198001007206f2000c03300ea0f1401681e700023074635846d18be25ec01c865f034225ac11f89591845000601980ef00ea00b40f38cd700020fbc21a8c8d190e1074219803701260b2c5e8403780663192000c03300ba0004294852b18c21d1a019c039034200dc1288033034100de03a803b01de017400085290a5603f401c81a10ae6461c01b841d190612542898cd70d86380207ec0390f1a1c540778075034208fc2b9837681df01d40778e0518f231ac7078495192103be077865f005a0fdc0d083ed1baa01d40f380fd1c1e100c4b58d7104aa322466740fd891201d2077c075005a25ec1dc405b80b609c488a407580ea0fcc0164075805a0fb46d48db3189e36bc21985290a5e03bc03a8b9e81df36cc01683ed1b52313c6d7843301de14bc22c845712fe022c1fb8a970342097465f40ef8a5e00b45b880758bfe0fdc0d0403987ee00b607780fd00ea00b412c80ef02be2fd401c807503ce024c2128219082a2ffa0afc15f01de00b419e918322022f541f884b5220900e60c0803882bf057c239803882bf03bc016833d0db61ba460b868b07e22fd40af8c6b092a2f6a0afc0ef043103f610e8bd481df03f4016833d01de0fc467e829681df03f4016807504be00bc19e81e703820b943a8872103be07b40af923301dd07b636d85290dd214bc880868b0b86106c70741df83ce00b403a825f05ca1d3c3f3857b0a5614a402e80010a261aac07e833d0db61ba42978489092a077c0af91010cbe1a2c2e186310836181487f8e0483bf079c17287510e4215ec01782832466152c63582f5190d0706295852900ba000428986ab01fa00b403a825f005e079c2968dcb078615e411587510e9e) (ReplayFast.packedGroup 6 0x1ec8eb816b0572031c08784b701ee03e4032820506ca00540b580c7087e03d411a91e3094612fc1a784571352424c4ca406587da01ac01b8a33009e00a42a3810910120afc2af8dd31c16058c1288064840b0054002816b057203dc07c832b0d020054002816b057203dc07c80ad0256069e0168330822314540d5410f87e60134087836b06a205ac8eb80f5802a031c15883ed00a203a407a808f0736151a087c015015a01ac026807b01f203dc1e1836d23ae05ac06380bf0fee151c15f800505720bf4088810f006e35cc10283a9000e35bc6bd8483034e17fc128818515110f0e00a804d01ee03e403d836d02d6001415c832b815a04ac016832a857f269416b82bf138d045e2258ac8805b045c016433f87f6055212cc4f502a908ae04d803283570f0c11584930799023e04785608203160c10c86b90bc100561f98014804b0144012408f85ae159a00ac3f70029009612c8682802b00942e9801503560d4419e83ed00a20404047804d067e425c15984d6846b29dc1a7855283570fdc00a8101004a174c0d58365201211dc20c901d092a12247898c15202d06ae080801506ca15ca080c3f307ee005408084270202042400a880908ae128a080c04d021215b4012801500d608d427085d308be11bc24b8101041a11842ff825d135e2a6c0d584538e0a15a219fc0290bee0dec19f8230884f12dc1a844258e5a0702141c28308a90d4e767842720890a0e865897508a62dc2133cb2516561144594402587ee0fcc00a85710aae0094144808f06a20cf42b08267050628b4089908484cf19ec33785830432177c21286c3033e0c340c8408f84ce09647cb402580a20094256808f06a6049c7948eef1d161adc79b4557802a15c41a884b707da01344fc85568ae30fcc2b8457380a2402480d8f7304ba1a0a2b8c56d00fa04222b6c01506c915a60b38203238d159e15f8adc8ab315d45fd453794fa29e42288a7e88132cfc2258b3086b310247db435186b20d441ad91d289e3472c159403b800a00ea0f4c4430882076c0f484f0891b02ec55f445d9656256c22e8b28802b0fcc00a43bb8bba0c5a041c707062d01c638386c4802b01340b5800507da01ec0418bb100e20acc84b80290dc20052038c04d02d6001429b8071010612341dd83da8a6f0424246807d1be60132246c00506da042429b8041064612dc0b582b3009a2ec4038924b0582123229bc10906da0eec00283ed096212dc0b58331056611f4026808300f62ec4038848d212e14dc014448d806a145420f84f70a0a156424645478a8e0b5c4fd456589ee14c22afc80908360b5c2258ab88ab30b5c52d4485a096121482744f5828e07ca26bc4f509ad155e16c83570835154e4f182d7135511564b98b6f08aa2e22160cc030582345229bc6e10a6d0c2e2ae830a877718ec1dd454f8cde19ec10c8fb6884b109451a454d828e210a293c2b30baa008207acff920063ff47d38fc50a4e17fc07a454b948e28fc2288a448a8f27ec15f8a228a8b07ec4cf43fb8b061af41fd4543926e180a280c5510f89126e52383a317210eee0aa8fb70baa0aca1cec563077506761a5819c83ef07dc24d438d871a15321ccc39907390e361cc838c842f1bfc10b400b86b6002a126c24d0a01101630a840483ff1c240ff41fd80a207f203cc69f00f11206042807f090101d611780748937053424d41a18b9e0682164c00505910e5e57e8a1d072e2baa230c461201d14ee18c831b1e3104660c981188a6f1764054801485070a0c8e74533a07640a424a8f20890f40247898495203910961ab8532860b0c6c1828f6a883f0fbc8338edf084a41321f7c41f07dd0f3624383cd20a9117e22f8f708a5b10c406e9236885b43e426f423588ee14b42168eae8233001411a8386805b0464016453590ea0d0a299c34513a914c68268f41092a41da126c24d009d1406280804e8a5f001415e433f911a0cfc44845279f4e094480145258a4e1492296c477201914ae75c8421202914a6294854707362c7a294c547146d149e1d1838f151514965848a0689f706444f08b8d23ba2912147c27d086108d614782350709134e2698d02814f029c14c43c3950e0f0c88b822a89a713dc27c84fb14910fbe2698e7f07dd148e88991d3137903d615a80f487730ee401944e789ce2ac2290c9b9137e42ec4cb45179ed23e4c7c88f61021a3dfa127c2451c96093c7a74245848a096c12c8e548a03091465944fd817a030c0134437886e396c1228e5082433f348188fb11efe40ec0908f2089eb0d5c1a289b689e7070453d44efa11e0fe2274ca1507462b52273c3a3141513768848ad089b304c409c8026873b0e741cd8a1689af268c1a38a6480eb013c03a44d3a09a39fc76942a79d3a0a9c7b142af855e0a8c75344cf87320e845184189800a06240df44c79ff2398c7b7806320050e361c6839f145109c61c3819304e20e0a152cfcf1d920a947c044c5804e302403c40a980ce02a2245c01d1811067e0cf848b1d2d130e0a586f6897f26b41a38a8487cf306486490d907cd107e216841f08523b3225ad183025512be2008b8109de2912200c4f708011246248848d151d124627d84f71401123654c84f314050d661a683588917067c40e4477960a40642158eb8886711dc0a24061a11a01820f5c41d012f172c04b843303d6)))) (q (q (ReplayFast.packedGroup 6 0x1417880a307d645f48e8820b24820ae40ac8433035217e402d84bd08020d7c0bd840d035628bc294861f01ea029c13381ea814f071c2b240a3843616ec00f800505e215f4069826f0026031405f85c307d6474492082b902b2145425e90910989007e07f80138436007c009869d23520ac4051868923460ea42be881b23760c2c2cc81f30c92070a051c013003e001410d869d23520ac40c785c30b760bc43fa84bf06d1004e009804c80d30acc2188d150145004e00f821b0afa09bc2e180a7015a030406483eb00d20da40bd817d02e204ac009828308aa066c4a24013800a004c0c681bf0a1e076439f406984360fac00f80c9018200142dd82f10afa034c2e1826f0bb60d7c088802702320a0c17a84bd072a01a40f783b90de625444aa892106ce1b4a08cc15b0979044631b82eb09a9029e10d85db003e170c1598d1507d607a414180a7097e012e1b4803592a2255449086d30dfe0d9a00fc04d0436170c10d80350d3a176c2be85bb003e0ac420290eb070630ec0cb91272276044200fc21b0afa001401a85bb05e21a7408c82b3051a001413783a912aa0164369805b003e25141b483eb02f605c4025819b004e0a0c07280688287193c0a8849d065e060a00fc6ff12a20d7c14289b506aa24840f18c03003e1e841414035809a086c2e1823905f200142dd82f1006a02b41498e3505de04ac07a807980b2016a01ac21b056600d41418d1507d607a201ac21b0472170c01a80050b760bc42be8079033621743098f8d060e0c641808f0480f3170c17c8458806b0acc17c80050b760bc42ed86c30a2a3454218803500f2003c0e2814301e908e611c89448147028c2244239800a086c2dd82f1059a0ac4149863706be456c3b98619060a02b4149915b0256170c11c42cd84360acc00285bb05e218dc1af85c30afa0a6c166917906ba0fac25e83230ee6484c0d54323800a0c8c13e83a505820cac2008441084d0b3610d82b3000a16ec178835f0b86176c28a84bd08e200d668a80a7006903b67a080ed05990d9e101801e81db3b7c0768e788437086c25c836684d724b4076826a881f04fc4a2840f089e481c4aa440f944a25121c0c20b09d50d9e14a86ed043508e602c81f28437086c15880ff047109a627a86c1081d09562d284a884370d9c15982550472031c2e6827904d2086c28e84770702117634083d0870306ac22e840c8437031c1348279018a0ca4191817b0a3a492c8be83810a4a11dc10d445d88ba1492230c46100ca14d2230c4d309f50d4e2108461087d09561b382b3000a02b42ee85db0472051c248812b07f2095434086b90d7a18dc1a9425586ce173411c849101d20a6c1988255095d12461b38239028e0acc06380c50b9a09a413c817b0652492c105917d09d605145f180230836124421f44cb8d721af431b84ca869b08bc027834c85e70bcc07a894488ab1af4212864486cf0d9c2e6827906c90d9e25d845504f20d9a22ac4b30472424468f44018802115211cc3f904720132275c4f50cee0db21c5c38b13fd0c7e18f84bc88872c3c5df43778886110407285a0857f2544490895521521b4a141c28306ee0afa271c3df09bb11740d544d7845e013a1dec1bd04f10afe15f897d089a3672032c0650a19038e07183bc80bf017c2234405a1ea43ac0c98404805b00b40f6435d8dae0d72245c47921e6122c84d44cb80ea0bc225fc17b037505060078140895f3bec1c9892d0fb20942256cb5916fa2e140ab8b48894725844b4897102ae25ba1a9c3b906a508b62bc921b0459125e70684891c05124e07e881a890b034c36241d383a63e14341902c88ff077c87c447788ee141c2828a9288ef281c2818a0088c3140c28284eb14b1086e10d904088bf138c27c8b3c88bb30ec39d83830702186c717440d881a3c9222ac4af09d6141452b443fa0e241dc244904c885f003423f4427850607aa210c1eb034e121220fc6df0dce0ee2182c32304aa06aa043c305010d04368148fd51fca4114086904a86c70d8c00a441983420082182c3051f3e0c047f9440f8dbe1b9c37583b884ab0954909435186a21172195c1d90a2a01ea0cdc32b03350d461a884ca86570cac7cc831d1ddd0aee15d90fa86b72b7c1ad89ce877f29d41c789fc872718a48298f4709123cba148c291077d0dfe2a48a8e84d70dfc1c9826b1da90f868048489202d0e8626e83a1073e2972155c2ab01e203cc71d4291819203040a990fa849312941a9415b82b609220b6c16d0521092607283e082bb0574124416d82da1fba1f7c1e701950f361968c9d06650d36098805c868b0d141a691e2878706e4067436b800a0ec2127ce391d76098c7494245849e09146ee43578a5640621a9c033043a197201bc03722b50c6e18d8ffc869b0d3c2074345869a0d5c1a289ca85a70b4c011427b84f63dba1a8c45b08ae25721a1c2d308810c1e7ef83071e410cae18d8ae68337066c7bf42bf88b6251a128c60310a101ee1f7841f00f60d4a115c53d0456146a11ac41d08560e4c7444205843200820f5d04d126e3e520e3c457089a2cba0d3c9371f2612247cc410f821e261204bc1a7126e40948138fad012e3f1a0d3cf7b1eb63de47a881eb1ef9058e74284211e3d043e01b81a681eb15ac0e3407b885e236200ac3f70029019622b8342802b0fcc0268015000a) (q (ReplayFast.packedGroup 6 0x1f602684b9021a01f4207410d801212e403e80ef86660f6c022804101cf149c13f40b5a00a3fdc2448ffe816705348b1407d897212ac07780090e120ccc1ed832d022633f48ad804108fa1a5c15986c50a16300c059823700fa25844b88933124e25dc073896e81670a7c05a8321137602cc22d84e481df12e4076c00913a604fc4a28955089e4672073c4690c9e07da071cadb058a2caa065d1a923c1002600185850012177c2ea8011a3060aca004c0110006460c25b80e30012070c00180110e0e1b1434d917901960acc601840107e60f9425d80ed08820a0a071c0032306000c2c284f10006460c0018585002200142ed82dd01aa0fcc89582b3001a48840f99219009903562e1804c819700441b0804c8023000c1f880108087423c1bb4011809a000c00480cb06be1614895804304f2004400682410aba0bca065c369000616148c184f100061614895804304f208bc008800d00120cc416f8697014e1c2415f80c9931e24844a8819d0da502a60928462814f08bc0278302814b0fc4001400999fa000e001800904e60322036c53d0e1901a638684bd083e12a2004c06d000605fc25b80a500120cf40458068814b0d841b1409d81c6111a036c06d000605fc1b4406d80120f44001817f0012022c19e806d06620b7c04e401d8baa00740d182f6813b248436989550016193c507876f23e501b6001817f00120cf408f808b00d6248436989550016059c3278735100e4632034c951128a248400584c30da5012e21c802d810a10f4240401d851a0b9c240400980121c1c05385db0bba000c035833d0116001416e817f096e1a0400a826d06c2007437086c509c225444908945089e114a00ec06d007607bc003844712a224843698945089e0a0c8a3848f1c190026004800302fe016400a40098096000c0458709014e05fc00a8d4900d201fc04284ab219e01ac19e801d0562032c1498009013a09f44aa89210da64954875820121ae07b439a8331100e188c10b401d85f2022c38484ab219e01ac14d82b3212e05cc0528541005a1b0c0038099003a09f423d8543046a125a052c1f50a7e01ec49086d324aa435c39787bd03a225c416d8b82805b0acc384808b01ce02940ae802c814b433c38485410d86043a025c0030116029c0bf801500d20a0c025406980fe021404580050bb6110422380690152076c05280e305262f8c5ee850f05fa06fa034c08d056601a434e828d0902064c1c282e706d103260bf80148117022c0448014814f0fb400140978e122aea02acb03071e0b145754035948e004e1628a1c80170ed44ab40038536086c2be801300061a2400580e900420e74908806f01f61754169824304de03fc8be820b07a2031c8ac805507be46240e98121006a10741e38faf1efa13047354055804217548ac868907a20fac25580fb04de1744037857d108648441ce80af05f211b4115848b04c2015417c8305021a025c24d82c5072d01560c8850d02220d4a005c21b0006004c02a80210baa0acc6a480210ba217548d4820f0d120f4425584b9073a16ac23680a703160bdc0058330814f02b429e81b90256081202ac68900420f4407d857d108617541ce80af09560acc1498009003e43cc002868908da08ac0d540359ef240b47348fad0af203cc260401f808a04f41af8e348007004c867801300061c2400f8215097212dc2a0838106dd007e001804c801302b405380548007086c137824300261c242d5829b067a170c2dd801f015a0ac400282f1006a03a410a80bf018a12e40649141181207fc8be91d104162aec08184ab07d6109417a84e101aa0af40f980ef03be041c325811d1a92047c17c8009095a04340018097160618042fe84110ffe0b143f08af50d262baa086c1a7021900260048119028606b464781a50a89050e22682c515ca2bb4580815715fd0466001811113b636241d683af0b661c9439a88070cd22d9452f4111889a0b1450f838f15d9002628b810d079215ec00484891cee13047dd400980123efa01ac0130972007c10d85bb000a004c17880350b860da201ac2930b861c241af805522b60164233401f81fe004c25c821b0b860da410d85bb000a0bc42e180130b5612ac00f82e90ee6002e08f892112aa002c92a401f843616ec00282f10c6e15f406980130e121b1425582b30a16300c270826f0486007c25182ab05b62c0a00fc2f90536067c14783310c3e3bec13589a11259004e00980af04362a0c00f821b002600d42e1870d0416046200fc013015e086c541821b0b860da4009821b0b861c342be801f006a484401085d1018e0ac414d833d05f245f410583870432044489e851907a212842308352806b00d400f821b00261a24056870d02f6050a01ac21b006a05442e1836482a30da401ac21b0d12086c009857d24220e7400283eb06860a0c01a414382560466259811080ab02b48ad812a80133f5c82e906900aa16540044111873a11b410240a3879e050a00fc21b0a4e004e009801f018e03fa00fc0a3002603a410d857d0536007c08886891026206c8dd859b22fa082c01486911c7a100408c86b90d7a10d208cc437083643547de41118d821aec00980a304361a2410584928147004c051801f01930ac48be90ea8147004c05180c70a59029e0bd812a8147086c13780130bb60a6c2e185bb003e) (ReplayFast.packedGroup 6 0x19e02882c514120e3c551406180c205e4105806680c3018403381e5037602b425a406780ce01ec25d80e5012901ee03d808900c2454c06380bd018608441d882bb013a0b52072c07b011201848a980c7017a030c108800507620aec0b2809d88e6037c090407b80f60184072915280f705ec25d84b900ce02240309153018e08441af917d22820edc096809d00f504b60288176823f0c2c53d40678112019a05dd17d0779019e030821100ce04d4099812d01fe0dac297812080cf02ec03080c700ce05aa072c0c702d502fe1fe8501059d019e030821101fe45f4061829500ce44aa05dc2ad00c1029e02882ca813b29ec35f842480cf0f5c13c40618112082c0c690910306029c8a980c50112001405f82d5042204bc0c180a722a603140448005017e0b540c48067097612e42f4811f0836018404e4067800a12e4053821122a602fc062851502a602ec34284d101ca019a05dc189030602ec08fc089023e43b412240bb814e060c0029153018a022405f82d5042202ec097c415025d02ee0538189030600148a984b90a2a147434d80c5011202fc16a84bb0422162c0c0880f0bd2065426f8151017611ba0a8c18f243e0544030807d0a6e009a0c7c55d0616487a0c6d18322a50626044821122fa060c06e414380a6050a0c1c089014e03fc0bec003056200420b3c6c302cd05c60cd816e814f022405340dd888a09fa053c4bb02d603fc10880a723ce040c8e880dd01be095c2358ae881c346cc50940a781fe05c490780ad042205ec1af812b020612e42598051014e03840bbc0b903360b2a0b8c27f04f208440b880ff045e013c0f382951b4a03fa031d0751cf2416c0318f94815702ac87a838c82df3dfc81c8e6d00c640ba076c00501d9055e2c98d7c82a3154417d40d3800a034c038414da48e296a055c3990156139a053c64307fa029a080c6df0daa04020a1c5791391050613381c70811045e0aa85010909043e002828521d61a940578212821b05541fe8c0f023902e655e80b9022e2b3a06ac5c3052902ae1cf84ce814f140432e83fa8133002470b408d8a262fdc5f4849f172501d62e98c25082d012e0bb8014801f17441248218801301d425d80050012012c03a800f0d7a1ae42ed86c30b060134046807f04ea035407385bb045e0904027845501ca005c30a82c103b20acc1a08ad6801f0024340804b000601d40048583009a0d7c42e8645230644ac008855d001a003c1608241013210c48d3845504a643da03ac00900961af435c85db000a02ac05383370b6e01d413b804c814f02ac0258009009a029c35e86b90b0601fc2dd83f504ea455c89540a78012001402585db009a1ae435e80ab00fe039c06a89d307ee09d41ba807880ff09fc13b807f014d03562ed815b0c6e039c13b40ab80121a040258009000600141b683690bb6160c0ad86372256039c0428278813b40648048483202d01ee25d86428097012c1ac8008809700242c1839d015e0f440ab801100f60acc026804b14e101ee0048583073a02bc0ab82b3015a04ac0b9404b811a012a004c0010012001403d80d502f901ee08683330156043402682f9053600142e1833914e20a841bd84b1096e09dc02e810f065a0214089847d0c42053404e885b056632b403d828308410436086804d19fa12ec25b84b10b860dec15080ab028204fc1ce90f910b6076442d827f00ba01fc042844102b20a0c7b2816f087d02ae25b80ab06660432055c51d17ee144c057839d000a02ac0a1857d096205420a1c2a1096243e45f340ab8a3a06e402682b30156050c08982c082ff3fb481b83011f29035e2ed80d682fb0a840b3807082eb29d41c88a8082e7153c1e8416f88be2d042768b3882cf176c36083ba82bb097c1e9415b843e132a072c0e513b1056611182e482af08841a440db8696036a0a8c09b085904e610681888263088c14b4121808a08fa015c583005503ee00282f081cf15f42dd8212818303246978f6480fb03246848f64803b007415382a480bb0fb41f5827e80b301443984057848209e2016c7090a160dca00ec2af0549000670b8009009a0164000815100fa001400e855d0fea015c1a680c1005a09d202bc431002e0904090401d865a04c417884990b7609fc13b805d003a0aca013c3e120390006026807d00b205441ce849900020acc196801d01cd000667e8131027200141a681b5018206bc02b802704ea000407d83f882a30ccc02cc00900b225140058cf112a90536117804f00b9050e24080e6826f08bc090cb1104ed04364a280c98192024e086812101263baa090c311061e3bd2064c27b0a763ddc18e8ee880b30024090807d219e0a0c00280c9009a02341488133025a09fc02c83eb0139032603e8121219e0d447b282df019104864a280ef81de15bc18883151efd047e2778246823b43ac17b4119802a1eea03ec07d009903be2b7831b1ee503b61e0838680fb03bc03e80ec821f0fc41f9827e821b0c4c18683151e4d01f6046807d0012043c12b827f07d60fc40868059088d04360048283021a04461d58532821f0234077880f0012043a086c283090d03be004810d01de00241ce8499066605e409b816f02ea0fbc073410d80120ccc08683db085e0104087c27f04ea16ec120410d811a176c1968005245e09d42dd82f105d226341598c250531))) (q (q (ReplayFast.packedGroup 6 0x112c52740799a760352039d1c9134d01ae01e807a80cb1a24246403d807a000c026d18300970354004403d8012018408c808b0bb604248f3804b0b86039c02682750c6e0cb401e829f0666484c0098cfd0169013600481090096170c03081b10bb6022c8f380e7023209d4117804f027e01e40648a2b139a2b7c58b81fb0151012e004808b04fe042201fc5b7051500f60ad859d065a0ba41784037800a17742ed8009235601842a680c7018a039c02d83da802b3d0c0258f4d007e00540018f191e623bd401e857b00a200dc114874b0e2a17fc2c88f3501260ccc02e8a7e809700fc7988ef5007a15ec028803704521d4439083f71c8e3d0c079807300a60fac79a40159e86012c01b8ef500a200fc79880150d05012e08d8f4d009600dc028827f14ce17fc7a140379dea096c12e8036809705ac65180990116011a01fc3f1007e0fcc723403f807e3d3402883e51e6a101c77a403f81e63d0a01bce4707ee3d3200fc03f0199005620e90bf1e79002e68082db08e9001e00586dd03ba15040dc8007003e460c0019214800f007c00580ad2306053c0038015008a0cb48f68157096e274a00fc4b90017002c0dc80ad2306053c00a8037022a222c2c58061065a007c0264037a306001c05683ff0af600f4028814f002a00dc244806b1b3e08cc1b885f11a6d00de0279183000e02b41ff81fd0e92041400581b9029e005470e8d4f061200dc6c880ad2306053c6a780151c3a002c0dc804502f604f4083846506e217c469540379b22353c027832d1ae60cd41d3400b802a002c056918300a20ffc01b80070d0602b40a780870dba1b94362815500962514001832c8097031c6cb86dd0dca1b141d480651c0d002e36e80150dca1b14005804b014a027c22180c70a122882052c4f70097460c0038037015a0ffc02886828017254427c800a806f090c0eb804b0499005601b804d006e05ac052803700c2049c3fb811f01f21bac09d82f9029203a402783a9018e149400a9129196e2fbc06c876c824f03e401b8061023e03a40b5829b018e44a400a8126814b00dc03080a502d5047e194836481f300dc05683f707e2270c33e800707fe047c2bd82f9009a013c07480610eda1fdc5f54037938604dc027401581f203dc01b84d70029049e0278cb317d603642604121808e09fa078c2d117490156092812713f9004e02a801316050286199832d008a0f0c0dc80610c410216028825b139101de13181cd02c242ac03b406b9eda01ac7d28fef025a3fd4125858f0236398401780510ab2355a035c06b01d23db40968ff504ba15d402880851fce00f40fc87510f223fbc0788eab079610a420e8ff31fd602842e98ceb039d02160358fef01e604ca035cf6d025a3fd4028806b010a3984203908f1fd102160358f6d00a204b47fa825d011604d2035c0511eda04b47fa825d02423f9c341806b1cc2022c0428fef085610747558feb00120332035c12d1ab201ac13f8047013104d6004893882430484099c3f31cc104867b6812d1fea01442038120825b0fdc730812d1eda096c028857b07d63fbc7f480f3247d04c62ba826302d904b61f88fe682430f947f4411b8116026208cc009021f031c06a410d8116002200ac2770029042e37386ef07f645e207ac243023103967ff900109063fda06dc5d3050d03560309137002a03fa069c061002a040a068c00302a902fe57c8af708a22bc2044c089024a025205dc08b2269017e2d3805f048102ae023816a8147018425e404781fe011c05180ab041a031c0dc81af02aa140406981bd0b7e09e2055c06106c204fa051c0ff01460272052c0c7027d028e0028047008a028c2be854d02fa42fc05d80a50046083409780aa817705540a38215012e433c1f48259094e02fa051c0470146001403080a5041a4852052c04523a2040c17683e88147011c0228061018e09e42178295055244aa023c0470d1203fc02385ab0b820344052917d23a2057406a917d23420cf4198810d10ce04e42708051014602ec04f40ab80a201ec04f809509fe02ec05540d59286072409640a380a201ec04f80ab0172115c2098029159a2b4c0518ab28157014404f8089040614e405587d681a3011c2e080a502aa468404b84ab017d02ee37f870115a502ae0728aab01b62a8204fc051154e2b3a034c2152269015e2f185d305a5011e07f80470186083405d85510215011e034811b02fa015c06a8867236247448be827901d2011c06883e9013e085487582ef01ea02ac2d38bbd0052043a08dc0570139043e0a08170821744ac14a406982fa055202bc33100d2015c10682ad018e042c0c5919107fa0bda085c0bd0186433c111836100c206cc287873b097a089c0af82790b4e0954120405781fe01a408585012362015a085c0810bba44ac00140e182162b8a034c331021e088c1b082f9067a0184074827901fe45f48e8822f0b4e05745de8241005215442ad8051024202e40b780e109fa046c034412184f203fc8e8917d02ba09042ae855b042a04840cc8713076614f409886a907a904868e880ff07d2011c14a410f84f203fc8be82b1073a02bc0908241021e331a070c05101c104be02880b88243161400140e595662b4c1b38ace81c3148427483a121522adc506409d80c20da204ac05101c102260288061136501ee0288cf51589) (ReplayFast.packedGroup 6 0xa603080010d7600a4042801b00b100a604580ff00c2000404f88670a020ff403c86bb003e032c04586c305ee0cb408282770689007e04580610002027c07486c3096e00b42558215003e15442aa857d0b0a177423c83f907ce485405080c915be24b41c9825100ee013a00fc6c10d861aec00f85db013e018406a921501920284053401f842a12dc04585e300ce014c1fc8035103645f406e40018d821aec0148001005e01e4045801f0062019e10a808b014a01a402bc4150f9d007e01480010bb617740028167005e018408c84bd01c604fc00f851f058a04a2018c01107f100be0048001813e00c402b8ead00523aec36180010b0a33f48fc83e5181e007c71c8e930192175c1278eb11d420a8c85a802e80031b0c01880571d7a3abc00084891d6d000602b80311d5e00a436086c300e2019c00040719d7a0dec0738495003d019e360806100a2250c08480e70bad015e067805580c2219c8ad8054809b022c02b83d9249100c604f86c30d8200a40188be500020ff402680558112007a026c0790d7612ac06580610d860f3409f4031813e00c402684bb00a20422026c03105f201c2018c0ad0d86000404f850100521b0c074806100f212f4045853f18320f9c87583f919fa03242eb838d098d00a6361803100020fac02a802900f20fdc1f886c10d7600d4018881b013e03548be869121d601ac1718067009a28ba033c09f00c2175c0039214809b035403583f107d60154014869105c601e41fb917d21d6027c03086c10d7600d4018881b0d86019c07d8081009a0f6c09f81e080ab1b0435d8035016200c62e1865f000a1aec361801b07e212dc1fb84bb01b2181403f803100120212018c6c30d5601e40a38031027e007c28f800b05ae115c02a89ac80ff15f408c91a08063407480484871cca04fc01881b9040e03bc1168f7280e31c1c028816b059618ec03886bb020601fa038c707000a01c408b85bf05410426363813f003d041e09f86c70a46007a081c943003503f64e98369003d03de8c183f301fd03ce1bf84f70a062a72039c09f02a9017600a886300e5007e789801f1e1a0fc400f80fd1e19007e0288ee90af6007c71f80f301ee130491f8ef700ba3c3a012c6bd0049007e00f8f0d07ea03f200fc10d02d6090c028808b1dd21a0c789842b083a3a0c00f8f1081fb03f41f98e3e81fb014478b8f130bfe0f9478781311dd103de12d82651dd1026e26d8145044a026a075c04704e9021636c86e7010a2afa06fc3bf07360e2a043c0870a95035e8c180ea818700cc06b409f813e046470b40bd808e05aa05dc2a100e1027e06a80c3013e1da4063816b013e040c07b8e370b0203f204fc0c70016040c867809f00f245a407b80df0176001405e810702121b0c09c410980a20c9c0dc84d9059613dc0bf4107818e05ac028810301ee037c05d8005017a030c023810702b2136417f82ca820f031c0b5810301ee011c05d8111090d040e106808b020502ee10680bb219e0354063812e809315fc024821281cf0134073910309421334012410581fa08ea080c2c7003503ae67e81c2806f0824886402f919e00bc0754007800e00da01fc007007d03f60038120808f001c02340dd800e0372007c007001d03e6003817281cf001c23f40e3800e09a2070c0070831035e00384f2819b001c10240bf800e040201dc007007502de003833e8167001c20540ab800e100a02dc00700b50296003821c8133001c05b4085800e0862026c00703bd012600381c08073001c0d04035800e03f2019c0070071009600380328037001c0f8400b804a080400d80490dfe002c030807b01c2193c0a5915d01c6043c01a80930e320314311817d07b5009600580612469006e03d800b021e002c030801b058a278c0128b2b148e048c1cd813f0029009600d82c500f60094005810f148d009600d82c5004a002c03089e2804b006c1618d01003601ec01283a303f604241628361009a38443c187850efe1dc43bb8b47029602145ab80931ac202641588fc481330a0415b8c3b09920752042c18506fa0ad415b833b0da20752026c01b058a0d1c5a3402580360b1416181091a0200145c88707000e0d8431d81470bb6177406b85b9062d006e084800b00c227140288aa500362b6c25b804d069e0092026c4b715f21c0c03089c5017e06dc2588a1d01662bca012c1090016006c56d8061138a2bdc38284b102d22bca00ac025002a01ea012c04d1e3600540018f0b004a3baa029c0790021005600a8009011603fc00a800901d2022c72080ab1dd601441e2857b0132021426080531df23c7402ec05d211d00560528f21002a3c7c20e80aba3063c6a00ac0a50ba60e2478d84291e4a33ac14e8f2309120052052ce851e42033421583891e35026604c808b1c82029478e805301d23c6c775857b01090296052800300f5029600380990006022c78d815501ce3c7c21180a50155039e003815500c23c8421584291d0a3c943488be30a161aec1ec843b063d0366163837a81a7001c3618172809f198400a4007800e013c11780d301b247ea069c1ef03ba05ac069800881b30fc4003c00701b20a240044007815a001a06cc0d91c2e001c14440d9815a0a2470b4007800e04aa066c1631e4102d62e280030a0102a61d48270814b1b0c792409380f20aca043c14d08ae)) (q (ReplayFast.packedGroup 5 0x35c164818b007e0fe2001c011011602f403c800308ba00143618097013e160c003808b00f203a434085010bc6042c1fe80db0046003c1f2918322ee306417c802b0802018c00e80b8801f1174361810b0b06178c34086bd000e022c00783f8800f001c2be808b000a006c00980470072005401883f101690056003808b0026011c070401387e2001c068801b000e0ca4192867f0c4600142d58079028e1af404f86c30d7218dc87a8025012e00d4178864b0026022400a40139476144400980368037001c00d867f0139006e003808b008e0194003801180f2000e0088002800f001c00d801f000203540108029013e460c03c8061027e13741c640298036035485f801f0002460c0c8806a8043006c00f8001000e1af435c810b0185007e0aa801b800e15f4045807900c203a414d801b0042007c36b85990052206c0598243010203ac025917d0bbe48440639159004603041ef8379005e004409f800b002a0b8c28f844d06b500be817903b1cda050c7bf40298042007c36f86d7000e006c04580050afa01e403085c3096e19b416e86530ba60d1401790ed0152008c0a0877502ea3ff2010c01b0afa210a00fc01b0afa007c00285df073a03342e8810100d9007e003801b00f2018400f85d3004200a41f8813f09c60102014c0c7059100862e885630066466a00fc021003700042ed8029003e006a014c08b00f203548be90eb018a000404b803d0bb6046400280070afa01848bc8597058e08c43b48613027e026c07e89d301ca100428f901908ae14a200dc08b01aa45f406280010232001c03080252306030409f808f0b7603ac02f80ab00ea00a2003c08b00f201640008147003604642ed80050062007c0128333065a044c003830b0076306408e403b80c2456a003c0070125007e00286d70b3201241ae401b80b2051c2be801f0b6e006c36f803a803f01640008097011601c42cc804f013e18dc002801f00d601540488c1906ae00ac200404f80b2013c038c059028e0184012816b0b7601c4120809f085e0cca038c16b00b2051c012808b01d501660aa806101aa031406380f907b5014e2aa802e809f00041ae401389c2025c2008c3b002613dc28284e1012e2882022c08b22f901060c8800a807f0f7427e40318b7a00fa007c563001d00be17c807c805b0ccc1ed802d008a012a016ce170082011407f4029842a08340308e3d080214c416c8087024a3cb479d841d0015009635c8024803f018402c4001803e01840028029005a059c00084bc805b007c01485dd0bb6018404f80050d86000425e85c3007e04fc064808e800317742ed80610002001425880e313a5) (ReplayFast.packedGroup 4 0x30002385a001c009000303dc0008007011601841fc80d30006001407c86bd0d72176c04b80a505e20cdc170805a8007000407b80070116034c1fc858300c202fc0aa80b72342026404b84a509790006001808b001600042c2800704fe02bc03c806119fa44ac8c182ad01920ccc0068c19047a03b41ef805c80170004057800b000e022c1fc800f000609fc030908f048e106c00884b1093e1fdc01340118016001c045800304fe0fe48478247000202bc007841b073a0f8c051801700320a84604808d21e603cc21f400f842a015a005c001073a01bc0018007011601e4022827f0016003c1ec80112422014c034824701460a842b08387079900461ec800300c2008c36c86e101b2019c25e400f800e022c4fc81cb07f1002e003808b0086072c27740018016003c0028003000245e420985dd0bb6001c04180030002025c051400f8116002c2ed803d00c204640018001000e01e4025917d23064314875827f01ea00b406f81908017001c00181870016055400080ba8017002c001806100e60144083400b800605541fe8001012e018425e8007009a004416c800f0026002a007c0030002003a009c0b9010e4734078401182aa000c000809700c212f4028807b001e025428287312031003e003808b041a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27099 : (runProg 6 (evenMask 217) (s27099,get4 s27099 0) p27099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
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
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h24 h32 h42 h82 h87 h88 h91 h94 h96 h100 h102 h104 h106 h108 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s27099 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R Z7639 u94 94),(R u1 Z3 1)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z5064 u102 102),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1875,(R Z6002 u104 104),Z1875,Z1875⟩,⟨(R u24 Z2879 24),Z6628,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨Z179,(R Z4178 u120 120),Z179,Z179⟩,⟨Z1023,Z5234,Z1023,Z1023⟩,⟨Z2135,Z6132,Z2135,Z2135⟩,⟨(R u108 Z3113 108),(R Z6884 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4640 u120 120),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1293,(R Z5483 u87 87),Z1293,Z1293⟩,⟨Z2364,Z6262,Z2364,Z2364⟩,⟨(R u63 Z3272 63),(R Z7071 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z612,Z4889,Z612,Z612⟩,⟨(R Z1494 u94 94),(R Z5807 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2570 113),(R Z6494 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3615,(R (R Z7244 u82 82) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,Z7677,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5098 u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1928,(R Z6035 u82 82),Z1928,Z1928⟩,⟨Z2961,Z6672,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z227 65),(R Z4302 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1079 24),(R (R Z5314 u87 87) u91 91),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u108 Z2218 108),Z6160,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3163 127),Z6934,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u42 Z469 42),(R Z4736 u87 87),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z1312,(R Z5529 u120 120),Z1312,Z1312⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6310,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3357,(R (R Z7121 u94 94) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z689,Z4919,Z689,Z689⟩,⟨(R u32 Z1515 32),Z5833,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2633 113),(R Z6531 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3661,(R Z7296 u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4036,(R Z7729 u94 94),(R u65 Z63 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5159 u102 102),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z2024 u104 104),Z6070,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3013,(R Z6737 u94 94),Z3013,Z3013⟩⟩,⟨⟨Z281,(R (R Z4358 u87 87) u120 120),Z281,Z281⟩,⟨(R u24 Z1189 24),(R Z5385 u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2300,(R Z6198 u82 82),Z2300,Z2300⟩,⟨(R u118 Z3217 118),(R Z6983 u94 94),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4784 u87 87),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1397,Z5583,Z1397,Z1397⟩,⟨(R Z2504 u104 104),(R Z6408 u94 94),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3460,(R Z7154 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R Z721 u94 94),(R Z4952 u87 87),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5879,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2689 100),Z6558,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3719,Z7387,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4108,Z7786,(R u65 Z127 65)⟩,⟨Z985,(R Z5191 u120 120),Z985,Z985⟩,⟨(R Z2052 u36 36),(R Z6102 u82 82),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3086,Z6817,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z335 79),(R Z4502 u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1236,(R (R Z5431 u87 87) u91 91),Z1236,Z1236⟩,⟨Z2348,(R Z6230 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3254 127),(R Z7021 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z579,(R (R Z4829 u91 91) u102 102),Z579,Z579⟩,⟨Z1435,Z5694,Z1435,Z1435⟩,⟨(R u113 Z2533 113),(R Z6451 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3536,(R (R Z7195 u82 82) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z747 79),(R Z5025 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,(R Z5964 u82 82),Z1809,Z1809⟩,⟨(R (R u118 Z2801 118) u120 120),Z6588,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩,⟨Z3765,(R Z7584 u94 94),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R Z7645 u104 104),(R u1 Z12 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z5073 u87 87),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1893,Z6014,Z1893,Z1893⟩,⟨(R u49 Z2921 49),(R Z6640 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4194 u87 87),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1046,(R Z5255 u120 120),Z1046,Z1046⟩,⟨(R u42 Z2144 42),Z6138,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u108 Z3117 108),Z6893,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u1 Z414 1),Z4680,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1297,(R (R Z5500 u87 87) u120 120),Z1297,Z1297⟩,⟨Z2368,Z6272,Z2368,Z2368⟩,⟨(R u127 Z3293 127),Z7106,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4894,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R (R Z5811 u102 102) u120 120),Z1499,Z1499⟩,⟨Z2594,(R Z6500 u94 94),Z2594,Z2594⟩,⟨Z3620,(R (R Z7250 u82 82) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3980,(R (R Z7690 u94 94) u104 104),Z35⟩,⟨Z887,Z5103,Z887,Z887⟩,⟨Z1935,Z6042,Z1935,Z1935⟩,⟨Z2978,Z6698,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4320 u87 87) u91 91),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1087 24),(R (R Z5324 u87 87) u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2241,(R Z6170 u82 82),Z2241,Z2241⟩,⟨Z3175,(R Z6960 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u42 Z478 42),Z4743,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1330,(R Z5555 u102 102),Z1330,Z1330⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6318,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3378,(R Z7130 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z694,(R Z4924 u91 91),Z694,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5854 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,Z6536,Z2645,Z2645⟩,⟨Z3682,(R Z7336 u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4056,Z7747,(R u65 Z70 65)⟩,⟨Z973,(R Z5164 u102 102),Z973,Z973⟩,⟨Z2029,Z6078,Z2029,Z2029⟩,⟨(R Z3017 u106 106),(R Z6748 u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z290,(R Z4366 u87 87),Z290,Z290⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5394 u120 120),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2319,(R Z6203 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3235 63),(R Z6988 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4801 u87 87),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u32 Z1401 32),(R (R Z5623 u91 91) u102 102),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2516 49),Z6414,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3488,Z7162,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z728 15),(R Z4964 u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u42 Z1730 42),Z5923,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u49 Z2717 49),Z6567,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3735,(R Z7435 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z139,Z4122,(R Z7802 u104 104),Z139⟩,⟨(R u24 Z989 24),(R Z5208 u87 87),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u42 Z2084 42),Z6108,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z3096 u44 44),(R Z6829 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z353,(R Z4600 u102 102),Z353,Z353⟩,⟨Z1268,(R (R Z5441 u87 87) u91 91),Z1268,Z1268⟩,⟨Z2352,Z6236,Z2352,Z2352⟩,⟨(R u127 Z3258 127),(R Z7041 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4840 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5706 u120 120),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u113 Z2537 113),Z6456,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3557,(R (R Z7220 u82 82) u104 104),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z751 79),Z5032,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1848 100),Z5978,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R u118 (R Z2805 u102 102) 118) u120 120),Z6599,(R (R u118 (R Z2805 u102 102) 118) u120 120),(R (R u118 (R Z2805 u102 102) 118) u120 120)⟩,⟨Z3793,Z7604,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,Z7651,(R u65 Z21 65)⟩,⟨(R u79 Z789 79),Z5084,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1912,Z6019,Z1912,Z1912⟩,⟨(R u113 Z2943 113),Z6658,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z194,(R Z4202 u91 91),Z194,Z194⟩,⟨(R Z1070 u87 87),(R (R Z5282 u102 102) u120 120),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u42 Z2154 42),(R Z6144 u104 104),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3139 63),(R Z6902 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4708,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1301,(R (R Z5506 u87 87) u120 120),Z1301,Z1301⟩,⟨Z2390,Z6282,Z2390,Z2390⟩,⟨Z3318,Z7110,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z648 79),(R Z4901 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1504 32),(R (R Z5815 u102 102) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2606 49),(R Z6510 u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3639,(R (R Z7265 u82 82) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3992 u87 87),(R (R Z7705 u94 94) u104 104),(R u1 Z39 1)⟩,⟨Z922,Z5114,Z922,Z922⟩,⟨Z1977,(R Z6058 u94 94),Z1977,Z1977⟩,⟨Z2987,Z6707,Z2987,Z2987⟩⟩,⟨⟨Z261,(R (R Z4336 u87 87) u102 102),Z261,Z261⟩,⟨(R u118 Z1112 118),Z5339,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6184 u82 82),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z3199 u54 54),Z6973,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z491,Z4754,Z491,Z491⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5563 u120 120),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2454,Z6335,Z2454,Z2454⟩,⟨Z3433,Z7136,Z3433,Z3433⟩⟩,⟨⟨Z704,Z4935,Z704,Z704⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5858,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2670 u36 36),(R Z6542 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3690,(R (R Z7346 u94 94) u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4072 u91 91),Z7755,(R u1 Z91 1)⟩,⟨(R u24 Z977 24),Z5178,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2038,Z6087,Z2038,Z2038⟩,⟨(R u63 Z3037 63),(R Z6760 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4436 u91 91) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5414,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2330,(R Z6210 u82 82),Z2330,Z2330⟩,⟨(R u63 Z3242 63),Z6995,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4809 u87 87),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1407 32),(R (R Z5640 u91 91) u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u113 Z2525 113),Z6434,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3495,(R (R Z7177 u82 82) u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z735 15),(R Z4976 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1786 u36 36),Z5954,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6572,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3756,(R Z7441 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4140 u91 91),(R Z7819 u104 104),(R Z163 u36 36)⟩,⟨Z1006,(R (R Z5219 u87 87) u120 120),Z1006,Z1006⟩,⟨Z2121,Z6120,Z2121,Z2121⟩,⟨Z3101,Z6842,Z3101,Z3101⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4610 u102 102) u120 120),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1283 u91 91),(R (R Z5473 u87 87) u102 102),(R Z1283 u91 91),(R Z1283 u91 91)⟩,⟨Z2356,Z6248,Z2356,Z2356⟩,⟨(R u127 Z3263 127),(R Z7047 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4871 u102 102),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1452,(R (R Z5793 u102 102) u120 120),Z1452,Z1452⟩,⟨(R u49 Z2543 49),(R Z6468 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3575,(R Z7228 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z755 79),Z5045,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5990,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u63 Z2820 63),Z6607,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3809,Z7622,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R Z7669 u104 104),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5088 u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1922 u102 102),Z6030,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2953 113),Z6663,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z218,Z4240,Z218,Z218⟩,⟨(R Z1075 u87 87),Z5303,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2189,Z6155,Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R Z6909 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4720,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1305,(R Z5517 u91 91),Z1305,Z1305⟩,⟨(R Z2398 u102 102),Z6292,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3325,Z7117,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z659 79),(R Z4906 u87 87),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1511 32),Z5826,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u113 Z2622 113),(R Z6519 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3645,(R (R Z7277 u82 82) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4020,(R (R Z7715 u94 94) u104 104),(R u1 Z43 1)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z5135 u120 120),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2001,Z6064,Z2001,Z2001⟩,⟨Z3002,Z6719,Z3002,Z3002⟩⟩,⟨⟨Z270,(R Z4350 u87 87),Z270,Z270⟩,⟨(R u24 Z1135 24),Z5359,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z6192 u82 82) u94 94),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u118 Z3208 118),Z6978,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z502,Z4768,Z502,Z502⟩,⟨(R Z1364 u31 31),Z5577,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2478,Z6347,Z2478,Z2478⟩,⟨Z3452,Z7146,Z3452,Z3452⟩⟩,⟨⟨Z715,Z4948,Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5863 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2682,Z6548,Z2682,Z2682⟩,⟨Z3703,Z7361,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4092,Z7767,(R u65 Z116 65)⟩,⟨(R u24 Z981 24),Z5186,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2045,Z6092,Z2045,Z2045⟩,⟨(R u127 Z3056 127),(R Z6772 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4464 u91 91),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1201 24),(R Z5419 u87 87),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2343,(R Z6219 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3250 127),Z7010,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4813 u91 91),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1412 32),(R Z5678 u102 102),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2529 113),Z6446,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3501,(R Z7190 u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z743 79),(R Z4989 u91 91),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1796 100),Z5959,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2745 113),Z6579,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3761,(R Z7567 u94 94),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4160,Z7839,(R Z167 u36 36)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5227,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2130 u106 106),(R Z6126 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3108,(R Z6865 u104 104),Z3108,Z3108⟩⟩,⟨⟨Z390,Z4628,Z390,Z390⟩,⟨Z1288,(R (R (R Z5478 u87 87) u102 102) u120 120),Z1288,Z1288⟩,⟨(R u42 Z2360 42),Z6255,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7057 u94 94),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4877,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1464,(R Z5803 u102 102),Z1464,Z1464⟩,⟨(R u49 Z2550 49),Z6480,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3591,(R (R Z7238 u82 82) u94 94),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z760 15),(R Z5054 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5996,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6618,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3830,(R Z7634 u94 94),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R Z7640 u94 94),(R u1 Z4 1)⟩,⟨(R u15 Z765 15),Z5069,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1885,Z6006,Z1885,Z1885⟩,⟨(R Z2880 u54 54),(R Z6630 u104 104),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4180 u120 120),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1043,(R (R Z5238 u91 91) u102 102),Z1043,Z1043⟩,⟨(R u42 Z2141 42),Z6134,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u108 Z3114 108),Z6889,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4648,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1294,(R (R Z5485 u87 87) u120 120),Z1294,Z1294⟩,⟨(R u42 Z2365 42),Z6264,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7096 u94 94),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z618,Z4890,Z618,Z618⟩,⟨(R Z1495 u94 94),(R (R Z5808 u102 102) u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6495 u94 94),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3616,(R (R Z7245 u82 82) u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,Z7684,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5099 u87 87) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1929,(R Z6036 u82 82),Z1929,Z1929⟩,⟨Z2965,Z6690,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z232 65),(R Z4314 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1081,(R Z5315 u87 87),Z1081,Z1081⟩,⟨(R u108 Z2219 108),Z6166,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3164 127),(R Z6935 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z471,Z4737,Z471,Z471⟩,⟨Z1317,Z5531,Z1317,Z1317⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6311,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3359,(R Z7122 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z690,Z4921,Z690,Z690⟩,⟨(R u32 Z1516 32),Z5834,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2634 113),(R Z6532 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3663,(R Z7321 u94 94),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4038 u120 120),Z7740,(R u65 Z65 65)⟩,⟨Z970,(R Z5160 u102 102),Z970,Z970⟩,⟨(R Z2025 u104 104),Z6071,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3014 u106 106),Z6738,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z284,(R (R Z4360 u87 87) u120 120),Z284,Z284⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z5386 u102 102),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2312,(R Z6199 u82 82),Z2312,Z2312⟩,⟨(R u118 Z3220 118),(R Z6984 u94 94),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4796 u120 120),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1398,(R Z5584 u120 120),Z1398,Z1398⟩,⟨(R u49 Z2509 49),Z6410,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3463,(R Z7157 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R Z722 u94 94),(R Z4954 u87 87),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5883,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2693 100),Z6559,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3722,(R Z7412 u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4110 u120 120),Z7793,(R u65 Z128 65)⟩,⟨Z986,(R Z5193 u87 87),Z986,Z986⟩,⟨(R Z2053 u36 36),(R Z6103 u82 82),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z3092 u44 44),(R Z6818 u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4504 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1259,(R (R (R Z5434 u87 87) u91 91) u102 102),Z1259,Z1259⟩,⟨(R u42 Z2349 42),(R Z6231 u82 82),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3255 127),Z7023,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4832 u91 91),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1436,(R Z5699 u120 120),Z1436,Z1436⟩,⟨(R u113 Z2534 113),(R Z6452 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3547,(R Z7198 u82 82),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5026 u102 102) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,Z5966,Z1817,Z1817⟩,⟨(R (R u118 (R Z2802 u102 102) 118) u120 120),Z6590,(R (R u118 (R Z2802 u102 102) 118) u120 120),(R (R u118 (R Z2802 u102 102) 118) u120 120)⟩,⟨Z3767,(R Z7587 u94 94),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,Z7646,(R u1 Z18 1)⟩,⟨(R u79 Z785 79),Z5074,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1894,Z6015,Z1894,Z1894⟩,⟨(R u49 Z2929 49),(R Z6642 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4196 u87 87),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1048,Z5257,Z1048,Z1048⟩,⟨(R u42 Z2145 42),Z6139,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3119,(R Z6894 u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z415 1),(R Z4684 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1298,(R (R Z5503 u87 87) u120 120),Z1298,Z1298⟩,⟨Z2377,Z6278,Z2377,Z2377⟩,⟨(R u127 Z3296 127),(R Z7107 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4895 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 Z1501 32),(R Z5812 u102 102),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u49 Z2596 49),(R Z6502 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3632,(R Z7251 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3982,(R Z7693 u94 94),(R u1 Z36 1)⟩,⟨Z888,(R Z5106 u102 102),Z888,Z888⟩,⟨Z1937,Z6050,Z1937,Z1937⟩,⟨(R u42 Z2979 42),Z6699,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4322 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1088 24),(R Z5325 u87 87),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6172 u82 82),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3177,Z6970,Z3177,Z3177⟩⟩,⟨⟨Z480,(R Z4748 u120 120),Z480,Z480⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5556 u102 102) u120 120),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6326,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3380,Z7131,Z3380,Z3380⟩⟩,⟨⟨Z695,(R Z4928 u102 102),Z695,Z695⟩,⟨(R u32 (R u24 Z1617 24) 32),Z5855,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2647,Z6538,Z2647,Z2647⟩,⟨Z3684,Z7340,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4062 u87 87),(R Z7748 u104 104),(R Z87 u82 82)⟩,⟨Z974,Z5166,Z974,Z974⟩,⟨Z2032,Z6079,Z2032,Z2032⟩,⟨Z3018,(R Z6752 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z295 u102 102),Z4374,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1194 24),Z5404,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2326,(R Z6204 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3237 63),(R Z6989 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4804 u87 87) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,(R Z5628 u91 91),Z1404,Z1404⟩,⟨(R u49 Z2517 49),Z6416,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3489,Z7169,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z730 15),(R Z4966 u91 91),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1735 u36 36),Z5931,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2719 49),Z6568,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3737,(R Z7436 u94 94),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z141,Z4124,Z7804,Z141⟩,⟨Z990,(R Z5210 u87 87),Z990,Z990⟩,⟨(R u42 Z2086 42),Z6110,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R Z3097 u44 44),(R Z6831 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4604 u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1271,(R (R Z5445 u87 87) u102 102),Z1271,Z1271⟩,⟨(R u42 Z2353 42),Z6242,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3259 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4846 u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1444 u91 91),(R Z5790 u102 102),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u113 Z2538 113),Z6458,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3559,(R Z7223 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z752 79),(R Z5033 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5982,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2806,Z6600,Z2806,Z2806⟩,⟨Z3794,Z7611,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R Z7660 u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z791 79),(R Z5085 u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1918 u102 102),Z6026,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2946 113),Z6659,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4224,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1071 u87 87),(R Z5284 u102 102),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R u42 Z2155 42),Z6146,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u63 Z3140 63),(R Z6905 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4710 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1302,(R (R Z5507 u87 87) u120 120),Z1302,Z1302⟩,⟨(R (R Z2395 u102 102) u106 106),Z6284,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3319,(R Z7111 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z656 79),(R Z4902 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1506,(R Z5816 u102 102),Z1506,Z1506⟩,⟨(R u49 Z2608 49),(R Z6511 u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3641,(R (R Z7272 u82 82) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3996,(R Z7708 u94 94),(R u1 Z40 1)⟩,⟨Z934,(R Z5125 u91 91),Z934,Z934⟩,⟨Z1978,(R Z6060 u94 94),Z1978,Z1978⟩,⟨Z2992,Z6708,Z2992,Z2992⟩⟩,⟨⟨Z262,(R Z4340 u87 87),Z262,Z262⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R Z5349 u91 91) u120 120),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6186 u82 82),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3200,Z6974,Z3200,Z3200⟩⟩,⟨⟨Z496,(R Z4759 u102 102),Z496,Z496⟩,⟨(R (R Z1340 u82 82) u94 94),Z5572,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2475 u44 44),Z6338,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3434,Z7139,Z3434,Z3434⟩⟩,⟨⟨Z706,(R Z4937 u87 87),Z706,Z706⟩,⟨Z1659,Z5859,Z1659,Z1659⟩,⟨(R Z2671 u36 36),(R Z6544 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3691,(R Z7350 u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4076,Z7756,(R u1 Z92 1)⟩,⟨Z978,Z5179,Z978,Z978⟩,⟨Z2039,Z6088,Z2039,Z2039⟩,⟨(R u127 Z3045 127),(R Z6761 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4440 u91 91),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 Z1198 24),(R Z5415 u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2338,(R Z6211 u82 82),Z2338,Z2338⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6997,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4810 u87 87) u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1408,(R Z5643 u91 91),Z1408,Z1408⟩,⟨(R u113 Z2526 113),Z6435,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3496,(R (R Z7181 u82 82) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z737 15),Z4977,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1787 u36 36),Z5955,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6574 u104 104),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3758,(R Z7443 u94 94),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4142,(R Z7822 u104 104),(R Z164 u36 36)⟩,⟨Z1016,(R Z5222 u91 91),Z1016,Z1016⟩,⟨Z2122,Z6122,Z2122,Z2122⟩,⟨(R u108 Z3105 108),Z6844,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4612 u102 102) u120 120),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1285 u91 91),(R (R Z5475 u87 87) u102 102),(R Z1285 u91 91),(R Z1285 u91 91)⟩,⟨Z2357,(R Z6250 u94 94),Z2357,Z2357⟩,⟨Z3264,(R Z7049 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z602,(R Z4872 u102 102),Z602,Z602⟩,⟨Z1453,(R Z5794 u102 102),Z1453,Z1453⟩,⟨(R u49 Z2544 49),Z6470,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3578,(R (R Z7231 u82 82) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z757 79),Z5046,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5991,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u63 Z2826 63),Z6608,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3823,Z7629,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R Z7670 u104 104),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5090 u87 87),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,Z6031,Z1923,Z1923⟩,⟨(R u113 Z2955 113),Z6664,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4244 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1076,(R Z5307 u120 120),Z1076,Z1076⟩,⟨(R Z2212 u44 44),Z6156,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3153 127),(R (R Z6910 u82 82) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4724 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1306,(R (R Z5518 u91 91) u120 120),Z1306,Z1306⟩,⟨(R (R Z2399 u102 102) u106 106),Z6298,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3351,(R Z7118 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z660 79),(R Z4908 u91 91),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1512 32),Z5827,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u113 Z2623 113),(R Z6520 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3647,(R Z7279 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4028,(R (R Z7717 u94 94) u104 104),(R u1 Z44 1)⟩,⟨(R (R Z965 u87 87) u91 91),Z5136,(R (R Z965 u87 87) u91 91),(R (R Z965 u87 87) u91 91)⟩,⟨Z2015,Z6066,Z2015,Z2015⟩,⟨Z3004,(R Z6720 u94 94),Z3004,Z3004⟩⟩,⟨⟨Z272,(R Z4352 u87 87),Z272,Z272⟩,⟨(R Z1155 u31 31),Z5361,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6194 u82 82),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u118 Z3211 118),Z6979,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z506,(R Z4769 u87 87),Z506,Z506⟩,⟨(R Z1366 u31 31),(R Z5578 u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2479 u44 44),Z6402,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3454,Z7148,Z3454,Z3454⟩⟩,⟨⟨(R Z718 u94 94),(R Z4949 u120 120),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5864,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2683 100),Z6554,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3713,(R Z7377 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4098,(R Z7778 u104 104),(R u65 Z117 65)⟩,⟨(R u24 Z982 24),(R Z5187 u120 120),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2046,Z6098,Z2046,Z2046⟩,⟨(R u127 Z3061 127),Z6775,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4480 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R (R Z5422 u87 87) u102 102),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2344,(R Z6220 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3251 127),Z7012,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4817 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 Z1413 32),(R Z5679 u102 102),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2530 113),Z6447,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3505,(R (R Z7191 u82 82) u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z744 79),(R Z4999 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1798 100),Z5960,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u118 Z2788 118),Z6580,(R u118 Z2788 118),(R u118 Z2788 118)⟩,⟨Z3762,(R Z7571 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4168,Z7841,(R u100 Z174 100)⟩,⟨(R Z1020 u82 82),Z5229,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R Z2131 u106 106),(R Z6128 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u108 Z3109 108),Z6870,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z400 u88 88),Z4632,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1289,(R (R Z5479 u87 87) u102 102),Z1289,Z1289⟩,⟨(R u42 Z2361 42),Z6256,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3269 63),Z7058,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4878,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1470 u31 31),(R (R Z5804 u102 102) u120 120),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2551 49),Z6482,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3602,(R (R Z7239 u82 82) u94 94),Z3602,Z3602⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5058 u87 87),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨(R u24 Z2866 24),Z6619,(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3847,(R Z7635 u94 94),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R Z7642 u94 94),(R u1 Z5 1)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z5070 u120 120),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1887,Z6007,Z1887,Z1887⟩,⟨Z2912,(R Z6632 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u100 Z183 100),Z4188,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1044,(R Z5243 u91 91),Z1044,Z1044⟩,⟨(R u42 Z2142 42),Z6135,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3115,(R Z6890 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4676,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1295,(R (R Z5496 u87 87) u120 120),Z1295,Z1295⟩,⟨(R u42 Z2366 42),(R Z6266 u104 104),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7100 u104 104),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4891 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1496 u94 94),(R Z5809 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6496 u94 94),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3618,(R (R Z7247 u82 82) u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3954,(R Z7688 u94 94),(R u65 Z32 65)⟩,⟨Z885,(R Z5101 u87 87),Z885,Z885⟩,⟨Z1931,Z6038,Z1931,Z1931⟩,⟨(R u42 Z2968 42),Z6691,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4316 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1082,(R (R Z5318 u87 87) u102 102),Z1082,Z1082⟩,⟨(R u108 Z2223 108),Z6167,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3165 127),(R Z6939 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4738 u91 91),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1318,(R Z5551 u102 102),Z1318,Z1318⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6314,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3370,(R Z7124 u94 94),Z3370,Z3370⟩⟩,⟨⟨Z692,(R Z4922 u87 87),Z692,Z692⟩,⟨Z1519,(R Z5835 u120 120),Z1519,Z1519⟩,⟨(R u113 Z2635 113),Z6534,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3665,Z7331,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4040 u120 120),(R Z7741 u104 104),(R u65 Z66 65)⟩,⟨(R u24 Z971 24),(R Z5161 u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z2027 u104 104),Z6072,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3015 u106 106),Z6742,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z285,(R Z4362 u87 87),Z285,Z285⟩,⟨(R u32 (R u24 Z1191 24) 32),(R (R Z5387 u102 102) u120 120),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2317,(R Z6200 u82 82),Z2317,Z2317⟩,⟨(R Z3226 u94 94),(R (R Z6985 u94 94) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4799 u87 87),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u32 Z1399 32),(R (R Z5621 u91 91) u102 102),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u49 Z2514 49),Z6411,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3465,Z7159,Z3465,Z3465⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4957 u87 87) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1712,(R Z5911 u94 94),Z1712,Z1712⟩,⟨(R Z2695 u120 120),Z6560,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3724,(R Z7423 u94 94),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4112 u120 120),(R Z7797 u104 104),(R u65 Z129 65)⟩,⟨(R u24 Z987 24),(R Z5195 u91 91),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z2055 u36 36),(R Z6104 u82 82),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z3094 u44 44),(R Z6822 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),Z4512,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1260,(R (R Z5435 u87 87) u91 91),Z1260,Z1260⟩,⟨Z2350,(R Z6232 u82 82),Z2350,Z2350⟩,⟨(R u127 Z3256 127),Z7026,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4835 u91 91) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5700,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u113 Z2535 113),Z6454,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3553,(R Z7215 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z749 79),(R Z5027 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5968,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R (R u118 (R Z2803 u102 102) 118) u120 120),Z6591,(R (R u118 (R Z2803 u102 102) 118) u120 120),(R (R u118 (R Z2803 u102 102) 118) u120 120)⟩,⟨Z3769,(R Z7590 u104 104),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,Z7648,(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R Z5075 u91 91),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1897,Z6016,Z1897,Z1897⟩,⟨(R u49 Z2932 49),(R Z6650 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u100 Z187 100),Z4198,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1057,(R Z5277 u102 102),Z1057,Z1057⟩,⟨(R u42 Z2146 42),Z6140,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3127 63),Z6895,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4696,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1299,(R Z5504 u87 87),Z1299,Z1299⟩,⟨Z2378,Z6279,Z2378,Z2378⟩,⟨(R (R Z3316 u96 96) u120 120),Z7108,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4898 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1502 32),(R Z5813 u102 102),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2597 49),(R Z6503 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3633,(R Z7253 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3986,(R Z7696 u94 94),(R u1 Z37 1)⟩,⟨Z889,Z5111,Z889,Z889⟩,⟨Z1939,Z6054,Z1939,Z1939⟩,⟨(R u42 Z2981 42),Z6700,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨Z247,(R Z4324 u87 87),Z247,Z247⟩,⟨(R u24 Z1090 24),Z5328,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u108 Z2274 108),(R Z6174 u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3184,(R Z6971 u94 94),Z3184,Z3184⟩⟩,⟨⟨Z486,Z4749,Z486,Z486⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5558 u102 102),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6327,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3418,Z7133,Z3418,Z3418⟩⟩,⟨⟨Z697,Z4933,Z697,Z697⟩,⟨(R u32 (R u24 Z1620 24) 32),Z5856,(R u32 (R u24 Z1620 24) 32),(R u32 (R u24 Z1620 24) 32)⟩,⟨Z2652,Z6539,Z2652,Z2652⟩,⟨Z3686,(R Z7343 u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z88,(R Z4064 u87 87),(R Z7750 u104 104),Z88⟩,⟨(R u24 Z975 24),Z5168,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2033,Z6080,Z2033,Z2033⟩,⟨(R u63 Z3024 63),(R (R Z6753 u82 82) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z296 u102 102),Z4408,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u24 Z1195 24),(R Z5405 u120 120),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2327,(R (R Z6206 u82 82) u104 104),Z2327,Z2327⟩,⟨(R u63 Z3239 63),Z6993,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4807 u87 87),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1405 32),(R Z5638 u91 91),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u49 Z2518 49),Z6418,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3491,Z7171,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z731 15),(R Z4970 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5943,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2724 u54 54),Z6570,(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3738,(R (R Z7437 u94 94) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z158,Z4126,Z7807,Z158⟩,⟨Z1004,(R (R Z5213 u87 87) u102 102),Z1004,Z1004⟩,⟨Z2095,Z6112,Z2095,Z2095⟩,⟨Z3099,(R (R Z6832 u94 94) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u24 Z365 24),(R Z4606 u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1280,(R Z5446 u87 87),Z1280,Z1280⟩,⟨(R u42 Z2354 42),Z6244,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3260 127),(R Z7043 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z593,(R Z4868 u102 102),Z593,Z593⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5791 u102 102),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u113 Z2540 113),Z6460,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3566,(R Z7226 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z753 79),Z5042,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5984,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u63 Z2814 63),(R Z6602 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3799,(R Z7614 u104 104),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,Z7663,(R u65 Z23 65)⟩,⟨(R u79 Z793 79),Z5086,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1919 u102 102),Z6027,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2947 113),Z6660,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4232,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1072 u87 87),Z5288,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u42 Z2156 42),Z6147,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3149,(R (R Z6906 u82 82) u94 94),Z3149,Z3149⟩⟩,⟨⟨(R u65 Z441 65),(R Z4712 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1303,(R Z5509 u91 91),Z1303,Z1303⟩,⟨(R (R Z2396 u102 102) u106 106),Z6290,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3320,Z7112,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z657 79),Z4904,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1509,Z5823,Z1509,Z1509⟩,⟨(R u49 Z2610 49),(R Z6512 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3642,(R (R Z7274 u82 82) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4000 u91 91),(R Z7711 u94 94),(R u1 Z41 1)⟩,⟨Z940,(R Z5129 u102 102),Z940,Z940⟩,⟨Z1980,Z6062,Z1980,Z1980⟩,⟨Z2995,Z6713,Z2995,Z2995⟩⟩,⟨⟨Z263,(R Z4346 u87 87),Z263,Z263⟩,⟨(R u24 Z1130 24),(R Z5350 u91 91),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 Z2278 108),(R Z6188 u82 82),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3201 u54 54),(R Z6975 u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z497,Z4763,Z497,Z497⟩,⟨Z1343,Z5573,Z1343,Z1343⟩,⟨(R Z2476 u44 44),Z6339,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3437,Z7144,Z3437,Z3437⟩⟩,⟨⟨Z708,Z4938,Z708,Z708⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5860 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2673 u36 36),Z6546,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3694,(R Z7352 u94 94),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4086 u102 102),Z7758,(R u1 Z104 1)⟩,⟨Z979,Z5181,Z979,Z979⟩,⟨Z2040,Z6090,Z2040,Z2040⟩,⟨(R u127 Z3049 127),Z6767,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z300,(R Z4456 u91 91),Z300,Z300⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5417,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2339,(R Z6212 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3248 127),Z7000,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4811 u87 87),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1410,(R (R Z5650 u91 91) u120 120),Z1410,Z1410⟩,⟨(R u113 Z2527 113),Z6436,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3498,(R Z7184 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z4982 u91 91) u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1788 u36 36),Z5956,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6576 u104 104),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3759,(R Z7446 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4154 u102 102),(R Z7827 u104 104),(R Z165 u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5223,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2125,Z6123,Z2125,Z2125⟩,⟨Z3106,Z6847,Z3106,Z3106⟩⟩,⟨⟨(R u24 Z373 24),(R Z4614 u102 102),(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1286,(R (R Z5476 u87 87) u102 102),Z1286,Z1286⟩,⟨Z2358,(R Z6252 u94 94),Z2358,Z2358⟩,⟨(R u63 Z3265 63),(R Z7052 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4873 u102 102) u120 120),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1455,(R Z5795 u102 102),Z1455,Z1455⟩,⟨(R u49 Z2545 49),Z6472,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3579,(R Z7235 u82 82),Z3579,Z3579⟩⟩,⟨⟨Z758,Z5047,Z758,Z758⟩,⟨(R u100 Z1860 100),Z5992,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2846 127),Z6615,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3828,Z7631,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R Z7672 u104 104),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5093 u87 87) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1925,Z6032,Z1925,Z1925⟩,⟨(R u113 Z2956 113),Z6670,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4262 u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1077 24),Z5309,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2214 u44 44),Z6158,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3154 127),(R Z6913 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,Z4733,Z455,Z455⟩,⟨Z1307,(R Z5519 u91 91),Z1307,Z1307⟩,⟨(R (R Z2400 u102 102) u106 106),Z6302,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3352,(R Z7119 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z671,Z4917,Z671,Z671⟩,⟨(R u32 Z1513 32),Z5828,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u113 Z2624 113),(R Z6522 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3649,(R Z7282 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4032,(R Z7719 u94 94),(R u1 Z45 1)⟩,⟨(R Z966 u87 87),Z5137,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2016,Z6067,Z2016,Z2016⟩,⟨Z3006,(R Z6731 u82 82),Z3006,Z3006⟩⟩,⟨⟨Z275,(R Z4354 u87 87),Z275,Z275⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5382 u102 102),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z6195 u82 82),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u118 Z3214 118),Z6981,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R Z507 u106 106),Z4770,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1394,Z5580,Z1394,Z1394⟩,⟨(R u108 Z2492 108),Z6404,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3456,Z7151,Z3456,Z3456⟩⟩,⟨⟨Z719,Z4950,Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5869 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2687 100),Z6555,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3716,(R Z7379 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R Z7781 u104 104),(R u65 Z118 65)⟩,⟨(R u24 Z983 24),Z5189,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2050,Z6099,Z2050,Z2050⟩,⟨(R Z3068 u91 91),Z6776,(R Z3068 u91 91),(R Z3068 u91 91)⟩⟩,⟨⟨(R u79 Z328 79),Z4484,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1205 24),(R (R Z5428 u87 87) u120 120),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2345,(R Z6222 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3252 127),(R Z7016 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z562 u91 91),Z4822,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1414,Z5683,Z1414,Z1414⟩,⟨(R u113 Z2531 113),Z6448,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3517,(R Z7192 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z745 79),(R Z5021 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1800 100),(R Z5962 u82 82),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u118 Z2797 118),Z6586,(R u118 Z2797 118),(R u118 Z2797 118)⟩,⟨Z3763,Z7577,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z175,Z4172,Z175,Z175⟩,⟨(R Z1021 u88 88),Z5231,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2133 u106 106),Z6130,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u108 Z3111 108),Z6873,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z401 u104 104),Z4634,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1290,(R (R Z5480 u87 87) u102 102),Z1290,Z1290⟩,⟨Z2362,Z6258,Z2362,Z2362⟩,⟨(R u63 Z3270 63),Z7062,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4879,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1471 u31 31),(R Z5805 u102 102),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6490,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3613,(R (R Z7240 u82 82) u94 94),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z762 15),Z5059,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1873,Z5999,Z1873,Z1873⟩,⟨(R u24 Z2869 24),Z6620,(R u24 Z2869 24),(R u24 Z2869 24)⟩,⟨Z3854,(R (R Z7636 u94 94) u104 104),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3863,Z7644,(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z5072,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1892,Z6008,Z1892,Z1892⟩,⟨(R u49 Z2920 49),(R Z6638 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z184,Z4190,Z184,Z184⟩,⟨Z1045,(R Z5245 u91 91),Z1045,Z1045⟩,⟨(R u42 Z2143 42),Z6136,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u108 Z3116 108),Z6891,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z406,Z4678,Z406,Z406⟩,⟨Z1296,(R Z5499 u87 87),Z1296,Z1296⟩,⟨(R u42 Z2367 42),Z6270,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3291 127),Z7101,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4892,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1497 u94 94),(R Z5810 u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2575 113),(R Z6498 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3619,(R Z7249 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3976,(R Z7689 u94 94),(R u65 Z34 65)⟩,⟨Z886,(R Z5102 u91 91),Z886,Z886⟩,⟨Z1933,Z6040,Z1933,Z1933⟩,⟨(R u42 Z2977 42),Z6692,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4318 u87 87) u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1084,(R Z5323 u87 87),Z1084,Z1084⟩,⟨(R u108 Z2225 108),Z6168,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3166 127),Z6942,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4742 u102 102),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1324,(R Z5554 u102 102),Z1324,Z1324⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6316,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3375,(R Z7127 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z693,Z4923,Z693,Z693⟩,⟨Z1525,Z5853,Z1525,Z1525⟩,⟨(R u113 Z2636 113),Z6535,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3680,(R Z7332 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4052,Z7744,(R u65 Z68 65)⟩,⟨Z972,(R (R Z5162 u102 102) u120 120),Z972,Z972⟩,⟨(R Z2028 u104 104),(R Z6076 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3016 u106 106),Z6747,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z287,(R Z4364 u87 87),Z287,Z287⟩,⟨(R u24 Z1192 24),Z5393,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2318,(R Z6202 u82 82),Z2318,Z2318⟩,⟨(R u63 Z3233 63),(R Z6986 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z512,(R (R Z4800 u87 87) u91 91),Z512,Z512⟩,⟨(R u32 Z1400 32),(R (R (R Z5622 u91 91) u102 102) u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u49 Z2515 49),Z6412,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3467,Z7160,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4963 u87 87) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u42 Z1729 42),Z5915,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2700,Z6566,Z2700,Z2700⟩,⟨Z3733,(R Z7434 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4116,(R Z7799 u104 104),(R u65 Z130 65)⟩,⟨(R u24 Z988 24),(R Z5205 u120 120),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2083,Z6106,Z2083,Z2083⟩,⟨(R Z3095 u44 44),Z6826,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4592 u102 102),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1267,(R (R (R Z5440 u87 87) u91 91) u120 120),Z1267,Z1267⟩,⟨Z2351,Z6234,Z2351,Z2351⟩,⟨(R u127 Z3257 127),(R Z7040 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4836 u91 91),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1442 u91 91) u96 96),Z5704,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u113 Z2536 113),Z6455,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3555,(R (R Z7216 u82 82) u94 94),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z750 79),Z5030,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1847 100),Z5970,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6598,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩,⟨Z3774,Z7596,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3869,Z7649,(R u65 Z20 65)⟩,⟨(R u79 Z788 79),Z5076,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1911,Z6018,Z1911,Z1911⟩,⟨(R u113 Z2940 113),(R Z6652 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z188,Z4200,Z188,Z188⟩,⟨Z1058,(R Z5281 u102 102),Z1058,Z1058⟩,⟨(R u42 Z2153 42),(R Z6142 u104 104),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u63 Z3128 63),Z6900,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4700 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1300,(R Z5505 u87 87),Z1300,Z1300⟩,⟨Z2384,Z6280,Z2384,Z2384⟩,⟨Z3317,Z7109,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z647 79),Z4899,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1503 32),(R (R Z5814 u102 102) u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2598 49),(R Z6504 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3635,(R Z7256 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3990 u87 87),(R (R Z7698 u94 94) u104 104),(R u1 Z38 1)⟩,⟨Z917,(R Z5112 u120 120),Z917,Z917⟩,⟨Z1942,Z6056,Z1942,Z1942⟩,⟨(R u42 Z2984 42),Z6706,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z251,(R (R Z4334 u87 87) u102 102),Z251,Z251⟩,⟨Z1093,(R Z5337 u120 120),Z1093,Z1093⟩,⟨(R u108 Z2275 108),(R Z6182 u82 82),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3198 u54 54),Z6972,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z488,(R Z4753 u87 87),Z488,Z488⟩,⟨(R Z1338 u82 82),Z5562,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6334,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3432,Z7134,Z3432,Z3432⟩⟩,⟨⟨Z702,(R Z4934 u120 120),Z702,Z702⟩,⟨(R u32 (R u24 Z1621 24) 32),(R Z5857 u120 120),(R u32 (R u24 Z1621 24) 32),(R u32 (R u24 Z1621 24) 32)⟩,⟨Z2658,Z6540,Z2658,Z2658⟩,⟨Z3689,(R Z7345 u94 94),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4066,(R Z7753 u104 104),(R u1 Z90 1)⟩,⟨(R u24 Z976 24),(R Z5169 u120 120),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2034,Z6086,Z2034,Z2034⟩,⟨(R u63 Z3025 63),(R (R Z6757 u82 82) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4434 u91 91) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5412 u120 120),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2329,(R (R Z6208 u82 82) u104 104),Z2329,Z2329⟩,⟨(R u63 Z3241 63),(R Z6994 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4808 u87 87),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u32 Z1406 32),(R Z5639 u91 91),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u49 Z2524 49),Z6426,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3493,(R Z7176 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z734 15),Z4971,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1765,Z5951,Z1765,Z1765⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6571,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3739,(R Z7440 u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z162,(R Z4130 u87 87),Z7814,Z162⟩,⟨Z1005,(R Z5218 u87 87),Z1005,Z1005⟩,⟨Z2109,Z6118,Z2109,Z2109⟩,⟨(R u108 Z3100 108),(R Z6836 u94 94),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z366,(R Z4608 u102 102),Z366,Z366⟩,⟨(R Z1282 u91 91),(R (R Z5451 u87 87) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u42 Z2355 42),Z6246,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3261 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4870 u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1446 u96 96),(R Z5792 u102 102),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2541,(R Z6466 u104 104),Z2541,Z2541⟩,⟨Z3572,(R (R Z7227 u82 82) u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z754 79),Z5043,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1854 100),(R Z5986 u94 94),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2815 63),(R Z6604 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3800,(R Z7617 u104 104),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R Z7667 u104 104),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5087,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1920 u102 102),Z6028,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2952 113),Z6662,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4236,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1074,(R Z5289 u120 120),Z1074,Z1074⟩,⟨(R (R u42 Z2157 42) u44 44),Z6148,(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨(R u127 Z3151 127),(R Z6907 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4716,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1304,(R (R Z5512 u91 91) u102 102),Z1304,Z1304⟩,⟨(R Z2397 u106 106),Z6291,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3324,Z7115,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z658 79),Z4905,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,Z5824,Z1510,Z1510⟩,⟨(R u113 Z2621 113),(R Z6518 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3644,(R (R Z7275 u82 82) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4016 u102 102),(R (R Z7714 u94 94) u104 104),(R u1 Z42 1)⟩,⟨Z941,Z5134,Z941,Z941⟩,⟨Z1989,Z6063,Z1989,Z1989⟩,⟨Z2998,(R Z6714 u82 82),Z2998,Z2998⟩⟩,⟨⟨Z268,(R Z4348 u87 87),Z268,Z268⟩,⟨(R u24 Z1132 24),(R Z5351 u91 91),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z6190 u82 82) u94 94),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R Z3203 u54 54),Z6976,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z499,(R Z4765 u120 120),Z499,Z499⟩,⟨Z1355,(R Z5574 u120 120),Z1355,Z1355⟩,⟨(R Z2477 u44 44),Z6346,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3451,(R Z7145 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z710,(R Z4939 u91 91),Z710,Z710⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5862,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2681 100),Z6547,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3696,Z7356,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4088 u102 102),Z7765,(R u65 Z115 65)⟩,⟨Z980,Z5183,Z980,Z980⟩,⟨Z2044,Z6091,Z2044,Z2044⟩,⟨(R u127 Z3050 127),(R Z6768 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4460 u91 91) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R (R Z5418 u87 87) u91 91),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2342,(R Z6218 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3249 127),(R Z7009 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4812 u87 87),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u32 Z1411 32),(R (R Z5677 u102 102) u120 120),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2528 113),Z6438,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3500,(R Z7185 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4988 u91 91) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1789 u36 36),Z5958,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2739 113),Z6578,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3760,(R Z7473 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4156 u102 102),(R Z7829 u104 104),(R Z166 u36 36)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5226 u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2128,Z6124,Z2128,Z2128⟩,⟨(R u108 Z3107 108),(R Z6863 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z380,(R Z4620 u102 102),Z380,Z380⟩,⟨(R Z1287 u91 91),(R (R Z5477 u87 87) u102 102),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨(R u42 Z2359 42),Z6254,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u63 Z3267 63),Z7056,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z605,(R Z4874 u102 102),Z605,Z605⟩,⟨Z1456,(R Z5802 u102 102),Z1456,Z1456⟩,⟨(R u49 Z2549 49),Z6478,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3589,(R Z7237 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z759 15),(R Z5051 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5994,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u127 Z2849 127),Z6616,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3829,(R Z7633 u94 94),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,Z7674,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5094 u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1926,(R Z6034 u82 82),Z1926,Z1926⟩,⟨(R u113 Z2958 113),Z6671,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4266,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1078 24),(R Z5313 u87 87),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u108 Z2217 108),Z6159,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3162 127),(R Z6921 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,Z4734,Z459,Z459⟩,⟨Z1308,Z5528,Z1308,Z1308⟩,⟨Z2401,(R Z6306 u94 94),Z2401,Z2401⟩,⟨Z3353,(R Z7120 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z688,(R Z4918 u120 120),Z688,Z688⟩,⟨(R u32 Z1514 32),(R Z5832 u120 120),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2632 113),(R Z6530 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3651,(R Z7289 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4034,(R Z7722 u94 94),(R u65 Z62 65)⟩,⟨(R Z967 u91 91),(R Z5157 u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2022,Z6068,Z2022,Z2022⟩,⟨(R Z3012 u106 106),Z6736,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z276,(R Z4356 u87 87),Z276,Z276⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z5384 u102 102),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2295,(R Z6196 u82 82),Z2295,Z2295⟩,⟨Z3215,(R Z6982 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R Z508 u106 106),(R Z4781 u120 120),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u32 Z1395 32),(R Z5581 u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u108 Z2493 108),(R Z6406 u94 94),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3458,(R Z7152 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R Z720 u94 94),Z4951,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5870 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2688,Z6556,Z2688,Z2688⟩,⟨Z3718,(R Z7382 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4104,Z7783,(R u65 Z126 65)⟩,⟨Z984,(R Z5190 u120 120),Z984,Z984⟩,⟨(R Z2051 u36 36),Z6100,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z3071,(R Z6782 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z331 79),Z4500,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1235,(R Z5429 u87 87),Z1235,Z1235⟩,⟨Z2347,(R Z6223 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R Z7018 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z565,(R Z4823 u120 120),Z565,Z565⟩,⟨Z1434,Z5693,Z1434,Z1434⟩,⟨(R u113 Z2532 113),(R Z6450 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3521,(R Z7194 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z746 79),(R Z5023 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,(R Z5963 u82 82),Z1808,Z1808⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),Z6587,(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩,⟨Z3764,(R (R Z7581 u94 94) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4176,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5232 u120 120),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2134 u106 106),Z6131,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3112,Z6880,Z3112,Z3112⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4636,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1292,(R Z5482 u87 87),Z1292,Z1292⟩,⟨Z2363,Z6260,Z2363,Z2363⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7067,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4880 u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1490,(R Z5806 u102 102),Z1490,Z1490⟩,⟨(R u113 Z2569 113),Z6492,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3614,(R (R (R Z7241 u82 82) u94 94) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z763 15),Z5061,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1874,Z6000,Z1874,Z1874⟩,⟨(R u24 Z2878 24),Z6627,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3858,(R Z7637 u94 94),Z3858,Z3858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27099 ok27099)
